;;; regex-simd.cl --- AVX-512 / AVX2 / SWAR / scalar SAP search kernels
;; Copyright (C) 2026  Arthur Miller

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;; Zero-copy SIMD/SWAR search kernels operating directly on raw
;; `sb-sys:system-area-pointer' ranges (from mmap or pinned UB8-VECTORs).
;; All compiled tiers (:AVX512, :AVX2, :SWAR, :SCALAR) are emitted at compile
;; time and selected at run time via CPUID.  Set CONS_RE_NO_SIMD=1 (selects
;; :SWAR), CONS_RE_SIMD=avx512|avx2|swar|scalar, or `*regex-simd-backend*' to
;; override.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun compiled-avx512-p ()
    (not (null (member :cons-re-avx512bw *features*))))
  (defun compiled-avx2-p ()
    (not (null (find-package "SB-SIMD-AVX2"))))
  (defun compiled-swar-p ()
    (eq sb-c:*backend-byte-order* :little-endian))

  (defun tier-width (tier)
    (ecase tier
      (:avx512 64)
      (:avx2   32)
      (:swar    8)
      (:scalar  0)))

  (defun tier-mask-bits (tier)
    (ecase tier
      (:avx512 64)
      (:avx2   32)
      (:swar   64)
      (:scalar  0)))

  (defun tier-lane-shift (tier)
    (if (eq tier :swar) 3 0))

  (defun tier-all-lanes-mask (tier)
    (ecase tier
      (:avx512 #xFFFFFFFFFFFFFFFF)
      (:avx2   #xFFFFFFFF)
      (:swar   #x8080808080808080)))

  (defun tier-shuffle-p (tier)
    (or (eq tier :avx512) (eq tier :avx2)))

  (defun compiled-tiers (&key shuffle-only)
    (append (when (compiled-avx512-p) '(:avx512))
            (when (compiled-avx2-p)   '(:avx2))
            (when (and (not shuffle-only) (compiled-swar-p)) '(:swar))
            '(:scalar)))

  (defun %tier-fn-name (base tier)
    (intern (format nil "~A/~A" (symbol-name base) (symbol-name tier))
            (symbol-package base)))

  (defun %lambda-list-call-args (lambda-list)
    (loop for item in lambda-list
          unless (member item lambda-list-keywords)
            collect (if (consp item) (first item) item))))

(defvar *regex-simd-backend* nil
  "Optional Lisp override for the SIMD tier (:AVX512, :AVX2, :SWAR, :SCALAR, or NIL).")

(defvar *simd-tier* nil
  "Cached runtime SIMD tier: :AVX512, :AVX2, :SWAR, or :SCALAR.")

(defun %reset-simd-tier ()
  (setf *simd-tier* nil))

(pushnew '%reset-simd-tier sb-ext:*save-hooks*)
(pushnew '%reset-simd-tier sb-ext:*init-hooks*)

(defun %cpu-has-p (set)
  ;; The SIMD packages may not exist, so the functions are found by name
  ;; at run time, which is a full call the compiler cannot see through.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (and (find-package "SB-SIMD-INTERNALS")
       (funcall (intern "INSTRUCTION-SET-AVAILABLE-P" "SB-SIMD-INTERNALS")
                (funcall (intern "FIND-INSTRUCTION-SET" "SB-SIMD-INTERNALS")
                         set))))

(defun detect-simd-tier ()
  (let ((off (sb-ext:posix-getenv "CONS_RE_NO_SIMD"))
        (req (sb-ext:posix-getenv "CONS_RE_SIMD")))
    (cond
      ((and off (plusp (length off)))
       (if (compiled-swar-p) :swar :scalar))
      ((and req (plusp (length req)))
       (cond
         ((or (string-equal req "scalar") (string-equal req "none")) :scalar)
         ((string-equal req "swar")   (if (compiled-swar-p) :swar :scalar))
         ((string-equal req "avx2")   (if (and (compiled-avx2-p) (%cpu-has-p :avx2)) :avx2 :scalar))
         ((string-equal req "avx512") (if (and (compiled-avx512-p) (%cpu-has-p :avx512bw)) :avx512 :scalar))
         (t (error "Unknown CONS_RE_SIMD value: ~A" req))))
      ((and (compiled-avx512-p) (%cpu-has-p :avx512bw)) :avx512)
      ((and (compiled-avx2-p)   (%cpu-has-p :avx2))     :avx2)
      ((compiled-swar-p) :swar)
      (t :scalar))))

(declaim (inline simd-tier regex-simd-width))
(defun simd-tier ()
  (or *regex-simd-backend*
      *simd-tier*
      (setf *simd-tier* (detect-simd-tier))))

(defun regex-simd-width (element-bytes)
  "Return how many ELEMENT-BYTES elements fit in one active tier word, or 0 for scalar."
  (declare (type (integer 1 64) element-bytes))
  (the (integer 0 64) (floor (tier-width (simd-tier)) element-bytes)))

(defmacro define-tiered-dispatch (name lambda-list &key shuffle-only declarations doc)
  (let ((tiers (compiled-tiers :shuffle-only shuffle-only))
        (args (%lambda-list-call-args lambda-list)))
    `(defun ,name ,lambda-list
       ,@(when doc (list doc))
       ,@declarations
       (case (simd-tier)
         ,@(loop for tier in tiers
                 unless (eq tier :scalar)
                   collect `(,tier (,(%tier-fn-name name tier) ,@args)))
         (t (,(%tier-fn-name name :scalar) ,@args))))))

;;; Per-tier backend primitives

(defmacro %load-8/tier (tier sap index)
  (ecase tier
    (:avx512 #+cons-re-avx512bw `(avx512bw:u8.64-sap-ref ,sap ,index)
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-sap-ref ,sap ,index)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   `(sb-sys:sap-ref-64 ,sap ,index))))

(defmacro %broadcast-8/tier (tier byte)
  (ecase tier
    (:avx512 #+cons-re-avx512bw `(avx512bw:u8.64-broadcast ,byte)
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-broadcast ,byte)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   (if (typep byte '(unsigned-byte 8))
                 (ldb (byte 64 0) (* byte #x0101010101010101))
                 `(ldb (byte 64 0)
                       (* (the (unsigned-byte 8) ,byte) #x0101010101010101))))))

(defmacro %mask-8=/tier (tier a b)
  (ecase tier
    (:avx512 #+cons-re-avx512bw `(avx512bw:m8.64-value (avx512bw:u8.64-mask= ,a ,b))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-movemask (avx2:u8.32= ,a ,b))
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   (let ((x (gensym "X")) (sub (gensym "SUB")))
               `(let* ((,x (logxor ,a ,b))
                       (,sub (ldb (byte 64 0)
                                  (- (logior ,x #x8080808080808080)
                                     #x0101010101010101))))
                  (declare (type (unsigned-byte 64) ,x ,sub))
                  (logandc2 #x8080808080808080 (logior ,sub ,x)))))))

(defmacro %mask-range-8/tier (tier v lo-v span-v zero-v)
  "Lane mask for ASCII range [LO, LO + SPAN] (on :SWAR requires LO + SPAN <= 127)."
  (declare (ignorable zero-v))
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:m8.64-value
               (avx512bw:u8.64-mask<= (avx512bw:u8.64- ,v ,lo-v) ,span-v))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-movemask
               (avx2:u8.32= (avx2:u8.32-sat- (avx2:u8.32- ,v ,lo-v) ,span-v) ,zero-v))
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   (let ((val (gensym "V"))
                   (x (gensym "X"))
                   (hi1 (gensym "HI1"))
                   (sub-lo (gensym "SUB-LO"))
                   (sub-hi (gensym "SUB-HI")))
               `(let* ((,val ,v)
                       (,x (logior ,val #x8080808080808080))
                       (,hi1 (ldb (byte 64 0)
                                  (+ (ldb (byte 64 0) (+ ,lo-v ,span-v))
                                     #x0101010101010101)))
                       (,sub-lo (ldb (byte 64 0) (- ,x ,lo-v)))
                       (,sub-hi (ldb (byte 64 0) (- ,x ,hi1))))
                  (declare (type (unsigned-byte 64) ,val ,x ,hi1 ,sub-lo ,sub-hi))
                  (logand #x8080808080808080
                          (logandc2 ,sub-lo (logior ,sub-hi ,val))))))))

(defmacro %and-8/tier (tier a b)
  (ecase tier
    (:avx512 #+cons-re-avx512bw `(avx512bw:u8.64-and ,a ,b)
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-and ,a ,b)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   `(logand ,a ,b))))

(defmacro %or-8/tier (tier a b)
  (ecase tier
    (:avx512 #+cons-re-avx512bw `(avx512bw:u8.64-or ,a ,b)
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-or ,a ,b)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   `(logior ,a ,b))))

(defmacro %nonascii-mask-8/tier (tier v)
  "Bitmask of lanes in V whose byte >= 128."
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:m8.64-value
               (avx512bw:u8.64-mask>= ,v (avx512bw:u8.64-broadcast 128)))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-movemask ,v)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))
    (:swar   `(logand ,v #x8080808080808080))))

(defmacro %lut-nibble-and/tier (tier vector low high nibble)
  "Per-lane bitwise AND of LOW[v & 0xF] and HIGH[(v >> 4) & 0xF]."
  (let ((v (gensym "VEC")))
    (ecase tier
      (:avx512 #+cons-re-avx512bw
               `(let ((,v ,vector))
                  (avx512bw:u8.64-and
                   (avx512bw:u8.64-shuffle
                    ,low (avx512bw:u8.64-and ,v ,nibble))
                   (avx512bw:u8.64-shuffle
                    ,high (avx512bw:u8.64-and
                           (avx512bw:u8.64!
                            (avx512bw:u16.32-shiftr (avx512bw:u16.32! ,v) 4))
                           ,nibble))))
               #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
      (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
               `(let ((,v ,vector))
                  (avx2:u8.32-and
                   (avx2:u8.32-shuffle ,low (avx2:u8.32-and ,v ,nibble))
                   (avx2:u8.32-shuffle
                    ,high (avx2:u8.32-and
                           (avx2:u8.32!
                            (avx2:u32.8-shiftr (avx2:u32.8! ,v) 4))
                           ,nibble))))
               #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
               (error "AVX2 not available: ~A" tier)))))

(defmacro %nonzero-mask-8/tier (tier vec)
  "Bitmask of lanes in byte vector VEC that are non-zero."
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:m8.64-value
               (avx512bw:u8.64-mask/= ,vec (avx512bw:u8.64-broadcast 0)))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(logandc1
               (avx2:u8.32-movemask (avx2:u8.32= ,vec (avx2:u8.32-broadcast 0)))
               #xffffffff)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))))

(defmacro %nonzero-mask-8*/tier (tier vec zero-v)
  "Bitmask of lanes in byte vector VEC that are non-zero, using pre-broadcast ZERO-V."
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:m8.64-value
               (avx512bw:u8.64-mask/= ,vec ,zero-v))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(logandc1
               (avx2:u8.32-movemask (avx2:u8.32= ,vec ,zero-v))
               #xffffffff)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))))

(defmacro %lut-mask/tier (tier vector low high nibble)
  "Bitmask of lanes in VECTOR matching the nibble LUT (LOW, HIGH)."
  `(%nonzero-mask-8/tier ,tier (%lut-nibble-and/tier ,tier ,vector ,low ,high ,nibble)))

(defmacro %lut-mask*/tier (tier vector low high nibble zero-v)
  "Bitmask of lanes in VECTOR matching nibble LUT (LOW, HIGH) with hoisted ZERO-V."
  `(%nonzero-mask-8*/tier ,tier (%lut-nibble-and/tier ,tier ,vector ,low ,high ,nibble) ,zero-v))

(defmacro %swar-msb-to-full-mask (msb)
  "Expand each #x80 lane in MSB to #xFF and each #x00 lane to #x00 (zero multiplies)."
  (let ((m (gensym "MSB")))
    `(let ((,m ,msb))
       (declare (type (unsigned-byte 64) ,m))
       (logior ,m (ldb (byte 64 0) (- ,m (ash ,m -7)))))))

(defmacro %swar-add-u8 (a b)
  "Lane-wise (A + B) mod 256 across 8 byte lanes without inter-lane carry."
  (let ((va (gensym "A")) (vb (gensym "B")))
    `(let ((,va ,a) (,vb ,b))
       (declare (type (unsigned-byte 64) ,va ,vb))
       (logxor (ldb (byte 64 0)
                    (+ (logand ,va #x7F7F7F7F7F7F7F7F)
                       (logand ,vb #x7F7F7F7F7F7F7F7F)))
               (logand (logxor ,va ,vb) #x8080808080808080)))))

(defmacro %swar-utf8-syntax-ascii-mask (mode v delim-v)
  "Return #x80-per-lane mask for pure-ASCII 8-byte word V matching UTF-8 syntax
MODE (:WORD, :NOT-WORD, :SPACE, :NOT-SPACE), excluding DELIM-V."
  (let ((val (gensym "V"))
        (dm (gensym "DM")))
    (ecase mode
      ((:word :not-word)
       (let ((folded (gensym "FOLD"))
             (wm (gensym "WM")))
         `(let* ((,val ,v)
                 (,folded (logior ,val #x2020202020202020))
                 (,wm (logior (%mask-range-8/tier :swar ,folded
                                                  #x6161616161616161
                                                  #x1919191919191919 0)
                              (%mask-range-8/tier :swar ,val
                                                  #x3030303030303030
                                                  #x0909090909090909 0)
                              (%mask-8=/tier :swar ,val #x5F5F5F5F5F5F5F5F)))
                 (,dm (%mask-8=/tier :swar ,val ,delim-v)))
            (declare (type (unsigned-byte 64) ,val ,folded ,wm ,dm))
            ,(if (eq mode :word)
                 `(logandc2 ,wm ,dm)
                 `(logandc2 (logxor ,wm #x8080808080808080) ,dm)))))
      ((:space :not-space)
       (let ((sm (gensym "SM")))
         `(let* ((,val ,v)
                 (,sm (logior (%mask-range-8/tier :swar ,val
                                                  #x0909090909090909
                                                  #x0404040404040404 0)
                              (%mask-8=/tier :swar ,val #x2020202020202020)))
                 (,dm (%mask-8=/tier :swar ,val ,delim-v)))
            (declare (type (unsigned-byte 64) ,val ,sm ,dm))
            ,(if (eq mode :space)
                 `(logandc2 ,sm ,dm)
                 `(logandc2 (logxor ,sm #x8080808080808080) ,dm))))))))

(defmacro %cr-match-mask/tier (tier kind v lo0-v span0-v lo1-v span1-v t0 t1 delim-v
                               low high nibble zero-v)
  "Return the tier lane mask of bytes in vector/word V belonging to CHARSET-RUN KIND."
  (let ((wmask (tier-all-lanes-mask tier)))
    (ecase kind
      (:range
       `(%mask-range-8/tier ,tier ,v ,lo0-v ,span0-v ,zero-v))
      (:range2
       `(logior (%mask-range-8/tier ,tier ,v ,lo0-v ,span0-v ,zero-v)
                (%mask-range-8/tier ,tier ,v ,lo1-v ,span1-v ,zero-v)))
      (:pos-lut
       `(%lut-mask/tier ,tier ,v ,low ,high ,nibble))
      (:neg-bytes2
       `(logxor (logior (%mask-8=/tier ,tier ,v ,t0) (%mask-8=/tier ,tier ,v ,t1)) ,wmask))
      (:neg-range
       `(logxor (logior (%mask-range-8/tier ,tier ,v ,lo0-v ,span0-v ,zero-v)
                        (%mask-8=/tier ,tier ,v ,delim-v))
                ,wmask))
      (:neg-lut
       `(logxor (%lut-mask/tier ,tier ,v ,low ,high ,nibble) ,wmask)))))

;;; Compatibility wrappers delegating to the active tier at macro-expansion time

(defmacro %load-8 (sap index)
  `(%load-8/tier ,(simd-tier) ,sap ,index))

(defmacro %broadcast-8 (byte)
  `(%broadcast-8/tier ,(simd-tier) ,byte))

(defmacro %mask-8= (a b)
  `(%mask-8=/tier ,(simd-tier) ,a ,b))

(defmacro %mask-range-8 (v lo-v span-v zero-v)
  `(%mask-range-8/tier ,(simd-tier) ,v ,lo-v ,span-v ,zero-v))

(defmacro %and-8 (a b)
  `(%and-8/tier ,(simd-tier) ,a ,b))

(defmacro %or-8 (a b)
  `(%or-8/tier ,(simd-tier) ,a ,b))

(defmacro %nonascii-mask-8 (v)
  `(%nonascii-mask-8/tier ,(simd-tier) ,v))

(defmacro %lut-nibble-and (vector low high nibble)
  `(%lut-nibble-and/tier ,(simd-tier) ,vector ,low ,high ,nibble))

(defmacro %nonzero-mask-8 (vec)
  `(%nonzero-mask-8/tier ,(simd-tier) ,vec))

(defmacro %lut-mask (vector low high nibble)
  `(%lut-mask/tier ,(simd-tier) ,vector ,low ,high ,nibble))

(defmacro %cr-match-mask (kind v lo0-v span0-v lo1-v span1-v t0 t1 delim-v
                          low high nibble zero-v)
  `(%cr-match-mask/tier ,(simd-tier) ,kind ,v ,lo0-v ,span0-v ,lo1-v ,span1-v
                        ,t0 ,t1 ,delim-v ,low ,high ,nibble ,zero-v))

;;; Zero-copy SAP search kernels
;;
;; DEFINE-SAP-KERNEL writes two functions that look for a place in a range of
;; memory, one that goes forward and one that goes backward.  The code is made
;; when the kernel is compiled, by the functions below, each of which returns
;; the code for one part.  They read the options of the kernel from SPEC, which
;; is the list of the options and :WIDTH, the bytes of a vector.
;;
;; A vector is checked for the places that may hold what is looked for.  The
;; mask has a bit for each of them.  Going forward the lowest bit is the first
;; place, and going backward the highest.  If the kernel is :EXACT every bit is
;; a place, and else each one is tested.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %kernel-first-hit (spec base)
    "The code that returns the first place of MASK, counted from the place BASE,
that is a hit.  Else it goes on."
    (let ((test (getf spec :test))
          (shift (or (getf spec :shift) 0)))
      (if (getf spec :exact)
          `(when (plusp mask)
             (return-from kernel (+ ,base (ash (the (mod 64) (ftzcnt mask))
                                               ,(- shift)))))
          `(loop while (plusp mask)
                 do (let* ((bit (the (mod 64) (ftzcnt mask)))
                           (index (+ ,base (ash bit ,(- shift)))))
                      (declare (type (mod 64) bit)
                               (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask (logand mask (1- mask))))))))

  (defun %kernel-last-hit (spec base)
    "The code that returns the last place of MASK, counted from the place BASE,
that is a hit.  Else it goes on."
    (let ((test (getf spec :test))
          (shift (or (getf spec :shift) 0)))
      (if (getf spec :exact)
          `(when (plusp mask)
             (return-from kernel
               (+ ,base (ash (the (mod 64) (1- (integer-length mask)))
                             ,(- shift)))))
          `(loop while (plusp mask)
                 do (let* ((bit (the (mod 64) (1- (integer-length mask))))
                           (index (+ ,base (ash bit ,(- shift)))))
                      (declare (type (mod 64) bit)
                               (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask (logandc2 mask
                                           (ldb (byte 64 0) (ash 1 bit)))))))))

  (defun %kernel-short-first-hit (spec)
    "The code for MASK of a range shorter than a vector, going forward."
    (let ((test (getf spec :test))
          (shift (or (getf spec :shift) 0)))
      (if (getf spec :exact)
          (%kernel-first-hit spec 'i)
          `(loop while (plusp mask)
                 do (let ((index (+ i (ash (the (mod 64) (ftzcnt mask))
                                           ,(- shift)))))
                      (declare (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask
                            (logand mask (1- mask))))))))

  (defun %kernel-short-last-hit (spec)
    "The code for MASK of a range shorter than a vector, going backward."
    (let ((test (getf spec :test))
          (shift (or (getf spec :shift) 0)))
      `(loop while (plusp mask)
             do (let* ((bit (the (mod 64) (1- (integer-length mask))))
                       (index (+ i (ash bit ,(- shift)))))
                  (declare (type (mod 64) bit)
                           (type fixnum index))
                  ,(if (getf spec :exact)
                       `(return-from kernel index)
                       `(progn
                          (when ,test
                            (return-from kernel index))
                          (setf mask
                                (logandc2
                                 mask
                                 (ldb (byte 64 0)
                                      (ash 1 bit))))))))))

  (defun %kernel-one-page (spec place)
    "A test that a vector read at PLACE stays in the page of the place.  A range
shorter than a vector is still read as one, where that stays in the page, and
the places outside it are dropped."
    (let ((width (getf spec :width))
          (reach (or (getf spec :reach) 0)))
      (declare (type (integer 0 64) width))
      `(<= (+ (logand (sb-sys:sap-int (sb-sys:sap+ sap ,place)) 4095)
              ,reach)
           ,(- 4096 width))))

  (defun %kernel-forward-vectors (spec)
    "The code that reads the range in vectors, going forward.  The last one
overlaps the one before it, if the range is not a whole number of vectors."
    (let* ((mask (getf spec :mask))
           (width (getf spec :width))
           (shift (or (getf spec :shift) 0))
           (raw-unroll (or (getf spec :unroll) 1))
           (unroll (if (and (= raw-unroll 2) (eq (getf spec :tier) :avx512))
                       1
                       raw-unroll)))
      `(progn
         ,@(when (= unroll 2)
             (let ((m0 (gensym "M0"))
                   (m1 (gensym "M1")))
               `((loop while (<= (+ i ,(* 2 width)) end)
                       do (let ((,m0 ,mask)
                                (,m1 (let ((i (+ i ,width)))
                                       (declare (type fixnum i))
                                       ,mask)))
                            (declare (type (unsigned-byte 64) ,m0 ,m1))
                            (when (plusp (logior ,m0 ,m1))
                              (let ((mask ,m0))
                                (declare (type (unsigned-byte 64) mask))
                                ,(%kernel-first-hit spec 'i))
                              (let ((mask ,m1))
                                (declare (type (unsigned-byte 64) mask))
                                ,(%kernel-first-hit spec `(+ i ,width)))))
                          (incf i ,(* 2 width))))))
         (loop while (<= (+ i ,width) end)
               do (let ((mask ,mask))
                    (declare (type (unsigned-byte 64) mask))
                    ,(%kernel-first-hit spec 'i))
                  (incf i ,width))
         ;; The last vector ends at END and overlaps the one before it, so that
         ;; nothing is read past END.
         (when (< i end)
           (let* ((base-i i)
                  (tail-i (- end ,width))
                  (skip (- base-i tail-i))
                  (rshift ,(if (zerop shift)
                               `(the (integer -63 0) (- (the (mod 64) skip)))
                               `(the (integer -56 0) (- (ash (the (mod 8) skip) ,shift)))))
                  (mask (let ((i tail-i))
                          (declare (type fixnum i))
                          (ash (the (unsigned-byte 64) ,mask) rshift))))
             (declare (type fixnum base-i tail-i skip)
                      (type (unsigned-byte 64) mask))
             ,(%kernel-first-hit spec 'base-i))
           (return-from kernel -1)))))

  (defun %kernel-forward-short (spec)
    "The code that reads a range shorter than a vector as one, going forward."
    (let ((shift (or (getf spec :shift) 0)))
      `(when (and (< start end) ,(%kernel-one-page spec 'start))
         (let ((mask (logand (the (unsigned-byte 64) ,(getf spec :mask))
                             (1- (ash 1 (the (mod 64)
                                             (ash (- end start) ,shift)))))))
           (declare (type (unsigned-byte 64) mask))
           ,(%kernel-short-first-hit spec)
           (return-from kernel -1)))))

  (defun %kernel-backward-vectors (spec)
    "The code that reads the range in vectors, going backward.  The last one
may be a part of a vector."
    (let ((mask (getf spec :mask))
          (width (getf spec :width))
          (shift (or (getf spec :shift) 0)))
      (declare (type (integer 0 64) width))
      `(progn
         (loop while (>= (- limit ,width) start)
               do (let* ((i (- limit ,width))
                         (mask ,mask))
                    (declare (type fixnum i)
                             (type (unsigned-byte 64) mask))
                    ,(%kernel-last-hit spec 'i)
                    (setf limit i)))
         (when (> limit start)
           (let* ((keep (- limit start))
                  (valid (1- (the (unsigned-byte 64)
                                  (ash 1 (ash keep ,shift)))))
                  (mask (let ((i start))
                          (declare (type fixnum i))
                          (logand (the (unsigned-byte 64) ,mask) valid))))
             (declare (type (integer 1 ,(max 2 (1- width))) keep)
                      (type (unsigned-byte 64) valid mask))
             ,(%kernel-last-hit spec 'start))
           (return-from kernel -1)))))

  (defun %kernel-backward-short (spec)
    "The code that reads a range shorter than a vector as one, going backward."
    (let ((width (getf spec :width))
          (shift (or (getf spec :shift) 0)))
      `(when (and (< start end)
                  ,(%kernel-one-page spec `(- end ,width)))
         (let* ((i (- end ,width))
                (mask (logandc2
                       (the (unsigned-byte 64) ,(getf spec :mask))
                       (1- (ash 1 (the (mod 64)
                                       (ash (- start i) ,shift)))))))
           (declare (type fixnum i)
                    (type (unsigned-byte 64) mask))
           ,(%kernel-short-last-hit spec)
           (return-from kernel -1)))))

  (defun %kernel-vectors (spec loop-form short-form)
    "The code for the vectors: LOOP-FORM if the range is as long as one, else
SHORT-FORM.  Both are in the code that makes the vectors that SPEC says.  There
is none if the kernel is scalar."
    (let ((width (getf spec :width))
          (tier (getf spec :tier)))
      (declare (type (integer 0 64) width))
      (flet ((prepared (form)
               (let ((inner `(let* (,@(getf spec :prepare)) ,form))
                     (pinned (getf spec :pinned)))
                 `(macrolet ((k-load-8 (s idx) `(%load-8/tier ,',tier ,s ,idx))
                             (k-broadcast-8 (b) `(%broadcast-8/tier ,',tier ,b))
                             (k-mask-8= (a b) `(%mask-8=/tier ,',tier ,a ,b))
                             (k-or-8 (a b) `(%or-8/tier ,',tier ,a ,b))
                             (k-nonascii-mask-8 (v) `(%nonascii-mask-8/tier ,',tier ,v))
                             (k-lut-mask (v lo hi nib) `(%lut-mask/tier ,',tier ,v ,lo ,hi ,nib))
                             (k-lut-mask* (v lo hi nib z) `(%lut-mask*/tier ,',tier ,v ,lo ,hi ,nib ,z)))
                    ,(if pinned
                         `(sb-sys:with-pinned-objects ,pinned ,inner)
                         inner)))))
        (if (zerop width)
            '()
            `((if (>= (- end start) ,width)
                  ,(prepared loop-form)
                  ,(prepared short-form)))))))

  (defun %kernel-forward-body (spec)
    "The body of the forward function."
    `((let ((i start))
        (declare (type fixnum i))
        ,@(%kernel-vectors spec
                           (%kernel-forward-vectors spec)
                           (%kernel-forward-short spec))
        (loop while (< i end)
              do (let ((index i))
                   (when ,(getf spec :test) (return-from kernel index)))
                 (incf i)))))

  (defun %kernel-backward-body (spec)
    "The body of the backward function."
    `((let ((limit end))
        (declare (type fixnum limit))
        ,@(%kernel-vectors spec
                           (%kernel-backward-vectors spec)
                           (%kernel-backward-short spec))
        (loop while (> limit start)
              do (decf limit)
                 (let ((index limit))
                   (when ,(getf spec :test) (return-from kernel index)))))))

  (defun %kernel-definition (function-name parameters spec body)
    "The definition of FUNCTION-NAME, which takes (SAP START END . PARAMETERS)."
    `(progn
       (declaim (ftype (function * (values fixnum &optional))
                       ,function-name))
       (defun ,function-name (sap start end ,@parameters)
         (declare (type sb-sys:system-area-pointer sap)
                  (type fixnum start end)
                  ,@(getf spec :declarations)
                  (optimize (speed 3) (safety 0) (debug 0)))
         (the fixnum
              (block kernel
                ,@body
                -1))))))

(defmacro define-sap-kernel (name parameters &rest options)
  "Define NAME-forward and NAME-backward over (SAP START END . PARAMETERS)
for all compiled tiers, plus runtime dispatchers.

The option :reach is how far past a place the mask reads, less one vector.
The option :shuffle-only restricts vector tiers to those with byte shuffle."
  (declare (type symbol name))
  (let* ((shuffle-only (getf options :shuffle-only))
         (tiers (compiled-tiers :shuffle-only shuffle-only))
         (fwd-name (intern (concatenate 'string (string name) "-FORWARD")))
         (bwd-name (intern (concatenate 'string (string name) "-BACKWARD"))))
    `(progn
       ,@(loop for tier in tiers
               for spec = (list* :tier tier
                                 :width (tier-width tier)
                                 :shift (tier-lane-shift tier)
                                 options)
               collect (%kernel-definition
                        (%tier-fn-name fwd-name tier)
                        parameters spec (%kernel-forward-body spec))
               collect (%kernel-definition
                        (%tier-fn-name bwd-name tier)
                        parameters spec (%kernel-backward-body spec)))
       (define-tiered-dispatch ,fwd-name (sap start end ,@parameters)
         :shuffle-only ,shuffle-only
         :declarations ((declare (type sb-sys:system-area-pointer sap)
                                 (type fixnum start end)
                                 ,@(getf options :declarations))))
       (define-tiered-dispatch ,bwd-name (sap start end ,@parameters)
         :shuffle-only ,shuffle-only
         :declarations ((declare (type sb-sys:system-area-pointer sap)
                                 (type fixnum start end)
                                 ,@(getf options :declarations)))))))

(define-sap-kernel simd-find-u8-sap (byte)
  :exact t
  :declarations ((type (unsigned-byte 8) byte))
  :prepare ((target (k-broadcast-8 byte)))
  :mask (k-mask-8= (k-load-8 sap i) target)
  :test (= (sb-sys:sap-ref-8 sap index) byte))

(define-sap-kernel simd-find-bytes2-u8-sap (b0 b1)
  :exact t
  :declarations ((type (unsigned-byte 8) b0 b1))
  :prepare ((t0 (k-broadcast-8 b0))
            (t1 (k-broadcast-8 b1)))
  :mask (let ((v (k-load-8 sap i)))
          (logior (k-mask-8= v t0) (k-mask-8= v t1)))
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (or (= c b0) (= c b1))))

(define-sap-kernel simd-find-bytes4-u8-sap (b0 b1 b2 b3)
  :exact t
  :declarations ((type (unsigned-byte 8) b0 b1 b2 b3))
  :prepare ((t0 (k-broadcast-8 b0))
            (t1 (k-broadcast-8 b1))
            (t2 (k-broadcast-8 b2))
            (t3 (k-broadcast-8 b3)))
  :mask (let ((v (k-load-8 sap i)))
          (logior (k-mask-8= v t0) (k-mask-8= v t1) (k-mask-8= v t2) (k-mask-8= v t3)))
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (or (= c b0) (= c b1) (= c b2) (= c b3))))

;;; Shared SWAR helpers for ascii-lut and Teddy

(defparameter *ascii-lut-u8-table-cache*
  (make-hash-table :test 'eq :weakness :key :synchronized t))

(declaim (ftype (function ((simple-array (unsigned-byte 8) (128)) &optional boolean)
                          (simple-array (unsigned-byte 8) (256)))
                %ascii-lut-u8-table))
(defun %ascii-lut-u8-table (wide &optional or-nonascii)
  "Collapse a 128-byte (64B lo + 64B hi) nibble LUT into a 256-byte lookup
table (#xFF on match, 0 on miss), cached by (WIDE . OR-NONASCII)."
  (declare (type (simple-array (unsigned-byte 8) (128)) wide)
           (type boolean or-nonascii)
           (optimize (speed 3) (safety 0)))
  (let ((cached (gethash wide *ascii-lut-u8-table-cache*)))
    (when cached
      (let ((hit (if or-nonascii (cdr cached) (car cached))))
        (when hit
          (return-from %ascii-lut-u8-table hit)))))
  (let ((tbl (make-array 256 :element-type '(unsigned-byte 8) :initial-element 0)))
    (dotimes (b 128)
      (when (plusp (logand (aref wide (logand b #x0f))
                           (aref wide (+ 64 (ash b -4)))))
        (setf (aref tbl b) #xff)))
    (loop for b from 128 below 256
          when (or or-nonascii
                   (plusp (logand (aref wide (logand b #x0f))
                                  (aref wide (+ 64 (ash b -4))))))
            do (setf (aref tbl b) #xff))
    (let ((cell (or (gethash wide *ascii-lut-u8-table-cache*)
                    (setf (gethash wide *ascii-lut-u8-table-cache*) (cons nil nil)))))
      (if or-nonascii
          (setf (cdr cell) tbl)
          (setf (car cell) tbl)))
    tbl))

(defparameter *teddy-u8-table-cache*
  (make-hash-table :test 'eq :weakness :key :synchronized t))

(declaim (ftype (function ((simple-array (unsigned-byte 8) (128)))
                          (simple-array (unsigned-byte 8) (256)))
                %teddy-u8-table))
(defun %teddy-u8-table (wide)
  "Collapse a 128-byte (64B lo + 64B hi) Teddy nibble table into a 256-byte
bucket lookup table, cached by WIDE identity."
  (declare (type (simple-array (unsigned-byte 8) (128)) wide)
           (optimize (speed 3) (safety 0)))
  (let ((cached (gethash wide *teddy-u8-table-cache*)))
    (when cached
      (return-from %teddy-u8-table cached)))
  (let ((tbl (make-array 256 :element-type '(unsigned-byte 8))))
    (dotimes (b 256)
      (setf (aref tbl b)
            (logand (aref wide (logand b #x0f))
                    (aref wide (+ 64 (ash b -4))))))
    (setf (gethash wide *teddy-u8-table-cache*) tbl)
    tbl))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %ascii-lut-swar-forward-body (or-nonascii)
    `((let ((tbl (%ascii-lut-u8-table wide ,or-nonascii))
            (i start))
        (declare (type (simple-array (unsigned-byte 8) (256)) tbl)
                 (type fixnum i))
        (loop while (<= (+ i 8) end)
              do (let ((mask ,(%swar-pack-teddy-word 'tbl 'i)))
                   (declare (type (unsigned-byte 64) mask))
                   (when (plusp mask)
                     (return-from kernel
                       (the fixnum (+ i (ash (the (mod 64) (ftzcnt mask)) -3))))))
                 (incf i 8))
        (loop while (< i end)
              do (when (plusp (aref tbl (sb-sys:sap-ref-8 sap i)))
                   (return-from kernel i))
                 (incf i)))))

  (defun %ascii-lut-swar-backward-body (or-nonascii)
    `((let ((tbl (%ascii-lut-u8-table wide ,or-nonascii))
            (limit end))
        (declare (type (simple-array (unsigned-byte 8) (256)) tbl)
                 (type fixnum limit))
        (loop while (<= (+ start 8) limit)
              do (let* ((pos (- limit 8))
                        (mask ,(%swar-pack-teddy-word 'tbl 'pos)))
                   (declare (type fixnum pos)
                            (type (unsigned-byte 64) mask))
                   (when (plusp mask)
                     (return-from kernel
                       (the fixnum (+ pos (ash (the (integer 0 63)
                                                    (1- (the (integer 1 64)
                                                             (integer-length mask))))
                                               -3))))))
                 (decf limit 8))
        (loop while (> limit start)
              do (decf limit)
                 (when (plusp (aref tbl (sb-sys:sap-ref-8 sap limit)))
                   (return-from kernel limit))))))

  (defun %swar-pack-teddy-word (tbl base-expr)
    `(logior (the (unsigned-byte 64) (aref ,tbl (sb-sys:sap-ref-8 sap ,base-expr)))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 1)))) 8))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 2)))) 16))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 3)))) 24))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 4)))) 32))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 5)))) 40))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 6)))) 48))
             (the (unsigned-byte 64) (ash (the (unsigned-byte 8) (aref ,tbl (sb-sys:sap-ref-8 sap (+ ,base-expr 7)))) 56))))

  (defun %teddy-forward-swar-body (fn-name)
    `(let* ((m0 (%teddy-u8-table wide0))
            (m1 (when (and wide1 (>= min-len 2)) (%teddy-u8-table wide1)))
            (m2 (when (and wide2 m1 (>= min-len 3)) (%teddy-u8-table wide2))))
       (declare (type (simple-array (unsigned-byte 8) (256)) m0)
                (type (or null (simple-array (unsigned-byte 8) (256))) m1 m2))
       (cond
         (m2
          (let ((vec-limit (min limit (- stop 2))))
            (declare (type fixnum vec-limit))
            (loop while (<= (+ i 8) vec-limit)
                  do (let* ((w0 ,(%swar-pack-teddy-word 'm0 'i))
                            (w1 ,(%swar-pack-teddy-word 'm1 '(1+ i)))
                            (w2 ,(%swar-pack-teddy-word 'm2 '(+ i 2)))
                            (mask (logand w0 w1 w2)))
                       (declare (type (unsigned-byte 64) w0 w1 w2 mask))
                       (loop while (plusp mask)
                             do (let* ((bit (the (mod 64) (ftzcnt mask)))
                                       (lane (ash bit -3))
                                       (cand (the fixnum (+ i lane))))
                                  (declare (type (mod 64) bit)
                                           (type (integer 0 7) lane)
                                           (type fixnum cand))
                                  (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                    (return-from ,fn-name cand))
                                  (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                                (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                     (incf i 8))))
         (m1
          (let ((vec-limit (min limit (- stop 1))))
            (declare (type fixnum vec-limit))
            (loop while (<= (+ i 8) vec-limit)
                  do (let* ((w0 ,(%swar-pack-teddy-word 'm0 'i))
                            (w1 ,(%swar-pack-teddy-word 'm1 '(1+ i)))
                            (mask (logand w0 w1)))
                       (declare (type (unsigned-byte 64) w0 w1 mask))
                       (loop while (plusp mask)
                             do (let* ((bit (the (mod 64) (ftzcnt mask)))
                                       (lane (ash bit -3))
                                       (cand (the fixnum (+ i lane))))
                                  (declare (type (mod 64) bit)
                                           (type (integer 0 7) lane)
                                           (type fixnum cand))
                                  (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                    (return-from ,fn-name cand))
                                  (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                                (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                     (incf i 8))))
         (t
          (loop while (<= (+ i 8) limit)
                do (let ((mask ,(%swar-pack-teddy-word 'm0 'i)))
                     (declare (type (unsigned-byte 64) mask))
                     (loop while (plusp mask)
                           do (let* ((bit (the (mod 64) (ftzcnt mask)))
                                     (lane (ash bit -3))
                                     (cand (the fixnum (+ i lane))))
                                (declare (type (mod 64) bit)
                                         (type (integer 0 7) lane)
                                         (type fixnum cand))
                                (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                  (return-from ,fn-name cand))
                                (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                              (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                   (incf i 8))))))

  (defun %teddy-backward-swar-body (fn-name)
    `(let* ((m0 (%teddy-u8-table wide0))
            (m1 (when (and wide1 (>= ml 2)) (%teddy-u8-table wide1)))
            (m2 (when (and wide2 m1 (>= ml 3)) (%teddy-u8-table wide2))))
       (declare (type (simple-array (unsigned-byte 8) (256)) m0)
                (type (or null (simple-array (unsigned-byte 8) (256))) m1 m2))
       (cond
         (m2
          (let ((pos (min (the fixnum (- (1+ rem-limit) 8))
                          (the fixnum (- stop 10)))))
            (declare (type fixnum pos))
            (loop while (>= pos low)
                  do (let* ((w0 ,(%swar-pack-teddy-word 'm0 'pos))
                            (w1 ,(%swar-pack-teddy-word 'm1 '(1+ pos)))
                            (w2 ,(%swar-pack-teddy-word 'm2 '(+ pos 2)))
                            (mask (logand w0 w1 w2)))
                       (declare (type (unsigned-byte 64) w0 w1 w2 mask))
                       (loop while (plusp mask)
                             do (let* ((bit (the (integer 0 63)
                                                 (1- (the (integer 1 64) (integer-length mask)))))
                                       (lane (ash bit -3))
                                       (cand (the fixnum (+ pos lane))))
                                  (declare (type (integer 0 63) bit)
                                           (type (integer 0 7) lane)
                                           (type fixnum cand))
                                  (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                    (return-from ,fn-name cand))
                                  (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                                (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                     (setf rem-limit (1- pos))
                     (decf pos 8))))
         (m1
          (let ((pos (min (the fixnum (- (1+ rem-limit) 8))
                          (the fixnum (- stop 9)))))
            (declare (type fixnum pos))
            (loop while (>= pos low)
                  do (let* ((w0 ,(%swar-pack-teddy-word 'm0 'pos))
                            (w1 ,(%swar-pack-teddy-word 'm1 '(1+ pos)))
                            (mask (logand w0 w1)))
                       (declare (type (unsigned-byte 64) w0 w1 mask))
                       (loop while (plusp mask)
                             do (let* ((bit (the (integer 0 63)
                                                 (1- (the (integer 1 64) (integer-length mask)))))
                                       (lane (ash bit -3))
                                       (cand (the fixnum (+ pos lane))))
                                  (declare (type (integer 0 63) bit)
                                           (type (integer 0 7) lane)
                                           (type fixnum cand))
                                  (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                    (return-from ,fn-name cand))
                                  (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                                (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                     (setf rem-limit (1- pos))
                     (decf pos 8))))
         (t
          (let ((pos (min (the fixnum (- (1+ rem-limit) 8))
                          (the fixnum (- stop 8)))))
            (declare (type fixnum pos))
            (loop while (>= pos low)
                  do (let ((mask ,(%swar-pack-teddy-word 'm0 'pos)))
                       (declare (type (unsigned-byte 64) mask))
                       (loop while (plusp mask)
                             do (let* ((bit (the (integer 0 63)
                                                 (1- (the (integer 1 64) (integer-length mask)))))
                                       (lane (ash bit -3))
                                       (cand (the fixnum (+ pos lane))))
                                  (declare (type (integer 0 63) bit)
                                           (type (integer 0 7) lane)
                                           (type fixnum cand))
                                  (when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                                    (return-from ,fn-name cand))
                                  (setf mask (logandc2 mask (the (unsigned-byte 64)
                                                                (ash #xff (the (integer 0 56) (ash lane 3)))))))))
                     (setf rem-limit (1- pos))
                     (decf pos 8))))))))

(defmacro %define-ascii-lut-kernel (name &key or-nonascii)
  (let* ((tiers (compiled-tiers))
         (fwd-name (intern (concatenate 'string (string name) "-FORWARD")))
         (bwd-name (intern (concatenate 'string (string name) "-BACKWARD")))
         (mask-form (if or-nonascii
                        '(let ((v (k-load-8 sap i)))
                           (logior (k-lut-mask* v low high nibble zero)
                                   (k-nonascii-mask-8 v)))
                        '(k-lut-mask* (k-load-8 sap i) low high nibble zero)))
         (test-form (if or-nonascii
                        '(let ((c (sb-sys:sap-ref-8 sap index)))
                           (or (>= c 128)
                               (logtest (aref wide (logand c 15))
                                        (aref wide (+ 64 (logand (ash c -4) 15))))))
                        '(let ((c (sb-sys:sap-ref-8 sap index)))
                           (logtest (aref wide (logand c 15))
                                    (aref wide (+ 64 (logand (ash c -4) 15)))))))
         (base-options `(:exact t
                         :declarations ((type (simple-array (unsigned-byte 8) (128)) wide))
                         :pinned (wide)
                         :prepare ((tables (sb-sys:vector-sap wide))
                                   (low (k-load-8 tables 0))
                                   (high (k-load-8 tables 64))
                                   (nibble (k-broadcast-8 15))
                                   (zero (k-broadcast-8 0)))
                         :mask ,mask-form
                         :test ,test-form)))
    `(progn
       ,@(loop for tier in tiers
               for spec = (list* :tier tier
                                 :width (tier-width tier)
                                 :shift (tier-lane-shift tier)
                                 base-options)
               collect (%kernel-definition
                        (%tier-fn-name fwd-name tier)
                        '(wide) spec
                        (if (eq tier :swar)
                            (%ascii-lut-swar-forward-body or-nonascii)
                            (%kernel-forward-body spec)))
               collect (%kernel-definition
                        (%tier-fn-name bwd-name tier)
                        '(wide) spec
                        (if (eq tier :swar)
                            (%ascii-lut-swar-backward-body or-nonascii)
                            (%kernel-backward-body spec))))
       (define-tiered-dispatch ,fwd-name (sap start end wide)
         :declarations ((declare (type sb-sys:system-area-pointer sap)
                                 (type fixnum start end)
                                 (type (simple-array (unsigned-byte 8) (128)) wide))))
       (define-tiered-dispatch ,bwd-name (sap start end wide)
         :declarations ((declare (type sb-sys:system-area-pointer sap)
                                 (type fixnum start end)
                                 (type (simple-array (unsigned-byte 8) (128)) wide)))))))

(%define-ascii-lut-kernel simd-find-ascii-lut-sap)
(%define-ascii-lut-kernel simd-find-ascii-lut-or-nonascii-sap :or-nonascii t)

(declaim (inline literal-at-sap))
(defun literal-at-sap (sap index literal case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type ub8-vector literal)
           (type fixnum index)
           (optimize (speed 3) (safety 0)))
  (let ((len (length literal)))
    (declare (type fixnum len))
    (cond
      (case-fold
       (loop for k of-type fixnum below len
             for c of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap (+ index k))
             for folded of-type (unsigned-byte 8) = (if (<= 65 c 90) (+ c 32) c)
             always (= folded (aref literal k))))
      ((< len 4)
       (loop for k of-type fixnum below len
             always (= (sb-sys:sap-ref-8 sap (+ index k)) (aref literal k))))
      (t
       (sb-sys:with-pinned-objects (literal)
         (let ((lsap (sb-sys:vector-sap literal))
               (k 0))
           (declare (type fixnum k))
           (loop while (<= (+ k 8) len)
                 do (unless (= (sb-sys:sap-ref-64 sap (+ index k))
                               (sb-sys:sap-ref-64 lsap k))
                      (return-from literal-at-sap nil))
                    (incf k 8))
           (when (<= (+ k 4) len)
             (unless (= (sb-sys:sap-ref-32 sap (+ index k))
                        (sb-sys:sap-ref-32 lsap k))
               (return-from literal-at-sap nil))
             (incf k 4))
           (loop while (< k len)
                 do (unless (= (sb-sys:sap-ref-8 sap (+ index k))
                               (sb-sys:sap-ref-8 lsap k))
                      (return-from literal-at-sap nil))
                    (incf k))
           t))))))

;; Caller passes END = (+ (- chunk-end (length literal)) 1).
;; Because rare-a, rare-b <= (1- (length literal)), (+ i rare-b width) <= chunk-end,
;; preventing over-read past the end of an mmap'd page.
(define-sap-kernel %simd-find-literal-exact-sap (literal rare-a rare-b)
  :unroll 2
  :reach (max rare-a rare-b)
  :declarations ((type ub8-vector literal)
                 (type fixnum rare-a rare-b))
  :prepare ((byte-a (aref literal rare-a))
            (byte-b (aref literal rare-b))
            (target-a (k-broadcast-8 byte-a))
            (target-b (k-broadcast-8 byte-b)))
  :mask (logand (k-mask-8= (k-load-8 sap (+ i rare-a)) target-a)
                (k-mask-8= (k-load-8 sap (+ i rare-b)) target-b))
  :test (literal-at-sap sap index literal nil))

(define-sap-kernel %simd-find-literal-fold-sap (literal rare-a rare-b)
  :unroll 2
  :reach (max rare-a rare-b)
  :declarations ((type ub8-vector literal)
                 (type fixnum rare-a rare-b))
  :prepare ((byte-a (aref literal rare-a))
            (byte-b (aref literal rare-b))
            (target-a (k-broadcast-8 byte-a))
            (target-b (k-broadcast-8 byte-b))
            (case-a (k-broadcast-8 (if (<= 97 byte-a 122) 32 0)))
            (case-b (k-broadcast-8 (if (<= 97 byte-b 122) 32 0))))
  :mask (logand (k-mask-8= (k-or-8 (k-load-8 sap (+ i rare-a)) case-a) target-a)
                (k-mask-8= (k-or-8 (k-load-8 sap (+ i rare-b)) case-b) target-b))
  :test (literal-at-sap sap index literal t))

(declaim (inline simd-find-literal-sap-forward simd-find-literal-sap-backward))
(declaim (ftype (function * (values fixnum &optional))
                simd-find-literal-sap-forward simd-find-literal-sap-backward))
(defun simd-find-literal-sap-forward (sap start end literal rare-a rare-b case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end rare-a rare-b)
           (type ub8-vector literal)
           (optimize (speed 3) (safety 0)))
  (if case-fold
      (%simd-find-literal-fold-sap-forward sap start end literal rare-a rare-b)
      (%simd-find-literal-exact-sap-forward sap start end literal rare-a rare-b)))

(defun simd-find-literal-sap-backward (sap start end literal rare-a rare-b case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end rare-a rare-b)
           (type ub8-vector literal)
           (optimize (speed 3) (safety 0)))
  (if case-fold
      (%simd-find-literal-fold-sap-backward sap start end literal rare-a rare-b)
      (%simd-find-literal-exact-sap-backward sap start end literal rare-a rare-b)))

;;; Teddy multi-literal SAP scanner for :alt prefilter

(declaim (inline teddy-match-at-sap))
(defun teddy-match-at-sap (sap index literals stop case-fold &optional by-first)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum index stop)
           (type simple-vector literals)
           (type (or null simple-vector) by-first)
           (optimize (speed 3) (safety 0)))
  (let ((cands (if by-first
                   (the simple-vector
                        (svref by-first (sb-sys:sap-ref-8 sap index)))
                   literals))
        (avail (- stop index)))
    (declare (type simple-vector cands)
             (type fixnum avail))
    (loop for k of-type fixnum below (length cands)
          for lit of-type ub8-vector = (svref cands k)
          for n of-type fixnum = (length lit)
          thereis (and (<= n avail)
                       (literal-at-sap sap index lit case-fold)))))

(declaim (inline teddy-first-byte-p))
(defun teddy-first-byte-p (wide0 byte)
  "True if some literal of the nibble tables WIDE0 may begin with BYTE."
  (declare (type (simple-array (unsigned-byte 8) (128)) wide0)
           (type (unsigned-byte 8) byte))
  (/= 0 (logand (aref wide0 (logand byte 15))
                (aref wide0 (+ 64 (ash byte -4))))))

;; The vector part of the forward search is written by the functions below,
;; when the search is compiled, for each shuffle-capable tier.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %teddy-hits (fn-name base mask-var)
    "The code that tries each place of MASK-VAR, from the lowest, and returns
the first one where a literal is."
    `(loop while (plusp ,mask-var)
           do (let* ((bit (the (mod 64) (ftzcnt ,mask-var)))
                     (idx (+ ,base bit)))
                (declare (type (mod 64) bit)
                         (type fixnum idx))
                (when (teddy-match-at-sap sap idx literals stop case-fold by-first)
                  (return-from ,fn-name idx))
                (setf ,mask-var (logand ,mask-var (1- ,mask-var))))))

  (defun %teddy-triple-mask (tier at)
    `(let* ((m0 (%lut-nibble-and/tier ,tier (%load-8/tier ,tier sap ,at) lo0 hi0 nibble))
            (m1 (%lut-nibble-and/tier ,tier (%load-8/tier ,tier sap (+ ,at 1)) lo1 hi1 nibble))
            (m2 (%lut-nibble-and/tier ,tier (%load-8/tier ,tier sap (+ ,at 2)) lo2 hi2 nibble)))
       (%nonzero-mask-8*/tier ,tier (%and-8/tier ,tier (%and-8/tier ,tier m0 m1) m2) zero-v)))

  (defun %teddy-pair-mask (tier at)
    `(let* ((m0 (%lut-nibble-and/tier ,tier (%load-8/tier ,tier sap ,at) lo0 hi0 nibble))
            (m1 (%lut-nibble-and/tier ,tier (%load-8/tier ,tier sap (+ ,at 1)) lo1 hi1 nibble)))
       (%nonzero-mask-8*/tier ,tier (%and-8/tier ,tier m0 m1) zero-v)))

  (defun %teddy-unrolled-loops (fn-name width limit-var mask-fn)
    (let ((m0 (gensym "M0"))
          (m1 (gensym "M1")))
      `((loop while (<= (+ i ,(* 2 width)) ,limit-var)
              do (let ((,m0 ,(funcall mask-fn 'i))
                       (,m1 ,(funcall mask-fn `(+ i ,width))))
                   (declare (type (unsigned-byte 64) ,m0 ,m1))
                   (when (plusp (logior ,m0 ,m1))
                     ,(%teddy-hits fn-name 'i m0)
                     ,(%teddy-hits fn-name `(+ i ,width) m1)))
                 (incf i ,(* 2 width)))
        (loop while (<= (+ i ,width) ,limit-var)
              do (let ((mask ,(funcall mask-fn 'i)))
                   (declare (type (unsigned-byte 64) mask))
                   ,(%teddy-hits fn-name 'i 'mask))
                 (incf i ,width))
        (when (and (< i ,limit-var) (>= (- ,limit-var start) ,width))
          (let* ((tail-i (- ,limit-var ,width))
                 (skip (- i tail-i))
                 (mask (ash (the (unsigned-byte 64) ,(funcall mask-fn 'tail-i))
                            (- skip))))
            (declare (type fixnum tail-i skip)
                     (type (unsigned-byte 64) mask))
            ,(%teddy-hits fn-name 'i 'mask)
            (setf i ,limit-var))))))

  (defun %teddy-triple-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0 wide1 wide2)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (t1 (sb-sys:vector-sap wide1))
              (lo1 (%load-8/tier ,tier t1 0))
              (hi1 (%load-8/tier ,tier t1 64))
              (t2 (sb-sys:vector-sap wide2))
              (lo2 (%load-8/tier ,tier t2 0))
              (hi2 (%load-8/tier ,tier t2 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0))
              (vec-limit (min limit (- stop 2))))
         (declare (type fixnum vec-limit))
         ,@(%teddy-unrolled-loops
            fn-name width 'vec-limit
            (lambda (at) (%teddy-triple-mask tier at))))))

  (defun %teddy-pair-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0 wide1)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (t1 (sb-sys:vector-sap wide1))
              (lo1 (%load-8/tier ,tier t1 0))
              (hi1 (%load-8/tier ,tier t1 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0))
              (vec-limit (min limit (- stop 1))))
         (declare (type fixnum vec-limit))
         ,@(%teddy-unrolled-loops
            fn-name width 'vec-limit
            (lambda (at) (%teddy-pair-mask tier at))))))

  (defun %teddy-single-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0)))
         ,@(%teddy-unrolled-loops
            fn-name width 'limit
            (lambda (at)
              `(%lut-mask*/tier ,tier (%load-8/tier ,tier sap ,at)
                                lo0 hi0 nibble zero-v)))))))

(defmacro %define-teddy-forward-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for width = (tier-width tier)
             for fn-name = (%tier-fn-name 'simd-find-teddy-sap-forward tier)
             collect
             `(defun ,fn-name (sap start stop literals wide0 wide1 min-len case-fold
                               &optional wide2 by-first)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start stop min-len)
                         (type simple-vector literals)
                         (type (simple-array (unsigned-byte 8) (128)) wide0)
                         (type (or null (simple-array (unsigned-byte 8) (128))) wide1 wide2)
                         (type (or null simple-vector) by-first)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let ((limit (- (+ stop 1) min-len))
                      (i start))
                  (declare (type fixnum limit i))
                  (when (>= start limit)
                    (return-from ,fn-name -1))
                  ,@(cond
                      ((eq tier :swar)
                       (list (%teddy-forward-swar-body fn-name)))
                      ((plusp width)
                       `((cond
                           ((and wide2 wide1 (>= min-len 3))
                            ,(%teddy-triple-search tier fn-name width)
                            ,@(when (and (eq tier :avx512)
                                         (member :avx2 (compiled-tiers :shuffle-only t)))
                                `((when (>= (the fixnum (- (min limit (- stop 2)) i)) 32)
                                    ,(%teddy-triple-search :avx2 fn-name 32)))))
                           ((and wide1 (>= min-len 2))
                            ,(%teddy-pair-search tier fn-name width)
                            ,@(when (and (eq tier :avx512)
                                         (member :avx2 (compiled-tiers :shuffle-only t)))
                                `((when (>= (the fixnum (- (min limit (- stop 1)) i)) 32)
                                    ,(%teddy-pair-search :avx2 fn-name 32)))))
                           (t
                            ,(%teddy-single-search tier fn-name width)
                            ,@(when (and (eq tier :avx512)
                                         (member :avx2 (compiled-tiers :shuffle-only t)))
                                `((when (>= (the fixnum (- limit i)) 32)
                                    ,(%teddy-single-search :avx2 fn-name 32)))))))))
                  (loop while (< i limit)
                        do (when (and (teddy-first-byte-p wide0 (sb-sys:sap-ref-8 sap i))
                                      (teddy-match-at-sap sap i literals stop case-fold by-first))
                             (return-from ,fn-name i))
                           (incf i))
                  -1)))))

(%define-teddy-forward-tiers)

(defmacro %define-teddy-forward-dispatch ()
  `(progn
     (declaim (ftype (function * (values fixnum &optional)) simd-find-teddy-sap-forward))
     (defun simd-find-teddy-sap-forward (sap start stop literals wide0 wide1 min-len case-fold
                                         &optional wide2 by-first)
       "Return the first place in [START, STOP) where one of LITERALS is, or -1.
WIDE0, WIDE1, and optional WIDE2 are the nibble tables of the first three bytes,
MIN-LEN is the length of the shortest literal, and optional BY-FIRST maps first
bytes to candidate literal vectors."
       (declare (type sb-sys:system-area-pointer sap)
                (type fixnum start stop min-len)
                (type simple-vector literals)
                (type (simple-array (unsigned-byte 8) (128)) wide0)
                (type (or null (simple-array (unsigned-byte 8) (128))) wide1 wide2)
                (type (or null simple-vector) by-first))
       (case (simd-tier)
         ,@(loop for tier in (compiled-tiers)
                 unless (eq tier :scalar)
                   collect `(,tier (,(%tier-fn-name 'simd-find-teddy-sap-forward tier)
                                    sap start stop literals wide0 wide1 min-len case-fold
                                    wide2 by-first)))
         (t (,(%tier-fn-name 'simd-find-teddy-sap-forward :scalar)
             sap start stop literals wide0 wide1 min-len case-fold
             wide2 by-first))))))

(%define-teddy-forward-dispatch)

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %teddy-backward-hits (fn-name base mask-var)
    "Try each set bit of MASK-VAR from highest to lowest, returning the first
(rightmost) position where a literal matches."
    `(loop while (plusp ,mask-var)
           do (let* ((bit (the (integer 0 63)
                               (1- (the (integer 1 64) (integer-length ,mask-var)))))
                     (idx (+ ,base bit)))
                (declare (type (integer 0 63) bit)
                         (type fixnum idx))
                (when (teddy-match-at-sap sap idx literals stop case-fold by-first)
                  (return-from ,fn-name idx))
                (setf ,mask-var
                      (logxor ,mask-var (the (unsigned-byte 64) (ash 1 bit)))))))

  (defun %teddy-backward-loops (fn-name width extra mask-fn)
    "Scan [low, limit] right-to-left in WIDTH-byte chunks while keeping
load positions <= stop - (width + extra), leaving unchecked [low, rem-limit]
for the scalar tail."
    `(let ((pos (min (the fixnum (- (1+ rem-limit) ,width))
                     (the fixnum (- stop ,(+ width extra))))))
       (declare (type fixnum pos))
       (loop while (>= pos low)
             do (let ((mask (the (unsigned-byte 64) ,(funcall mask-fn 'pos))))
                  (declare (type (unsigned-byte 64) mask))
                  ,(%teddy-backward-hits fn-name 'pos 'mask))
                (setf rem-limit (1- pos))
                (decf pos ,width))
       (when (and (>= rem-limit low)
                  (<= (the fixnum (+ low ,(+ width extra))) stop)
                  (<= (the fixnum (+ low ,(1- width))) limit))
         (let* ((rem-len (the (integer 1 ,(1- width)) (1+ (- rem-limit low))))
                (keep (1- (the (unsigned-byte 64) (ash 1 rem-len))))
                (mask (logand (the (unsigned-byte 64) ,(funcall mask-fn 'low))
                              keep)))
           (declare (type (integer 1 ,(1- width)) rem-len)
                    (type (unsigned-byte 64) keep mask))
           ,(%teddy-backward-hits fn-name 'low 'mask)
           (setf rem-limit (1- low))))))

  (defun %teddy-backward-triple-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0 wide1 wide2)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (t1 (sb-sys:vector-sap wide1))
              (lo1 (%load-8/tier ,tier t1 0))
              (hi1 (%load-8/tier ,tier t1 64))
              (t2 (sb-sys:vector-sap wide2))
              (lo2 (%load-8/tier ,tier t2 0))
              (hi2 (%load-8/tier ,tier t2 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0)))
         ,(%teddy-backward-loops
           fn-name width 2
           (lambda (at) (%teddy-triple-mask tier at))))))

  (defun %teddy-backward-pair-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0 wide1)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (t1 (sb-sys:vector-sap wide1))
              (lo1 (%load-8/tier ,tier t1 0))
              (hi1 (%load-8/tier ,tier t1 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0)))
         ,(%teddy-backward-loops
           fn-name width 1
           (lambda (at) (%teddy-pair-mask tier at))))))

  (defun %teddy-backward-single-search (tier fn-name width)
    `(sb-sys:with-pinned-objects (wide0)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8/tier ,tier t0 0))
              (hi0 (%load-8/tier ,tier t0 64))
              (nibble (%broadcast-8/tier ,tier 15))
              (zero-v (%broadcast-8/tier ,tier 0)))
         ,(%teddy-backward-loops
           fn-name width 0
           (lambda (at)
             `(%lut-mask*/tier ,tier (%load-8/tier ,tier sap ,at)
                               lo0 hi0 nibble zero-v)))))))

(defmacro %define-teddy-backward-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for width = (tier-width tier)
             for fn-name = (%tier-fn-name 'simd-find-teddy-sap-backward tier)
             collect
             `(defun ,fn-name (sap low high literals stop case-fold
                               &optional by-first wide0 wide1 min-len wide2)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum low high stop)
                         (type simple-vector literals)
                         (type (or null simple-vector) by-first)
                         (type (or null (simple-array (unsigned-byte 8) (128)))
                               wide0 wide1 wide2)
                         (type (or null fixnum) min-len)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let* ((ml (or min-len 1))
                       (limit (min (the fixnum (1- high))
                                   (the fixnum (- stop ml))))
                       (rem-limit limit))
                  (declare (type fixnum ml limit rem-limit))
                  (when (< limit low)
                    (return-from ,fn-name -1))
                  ,@(cond
                      ((eq tier :swar)
                       `((when (and wide0 (>= (the fixnum (- (1+ rem-limit) low)) 8))
                           ,(%teddy-backward-swar-body fn-name))))
                      ((plusp width)
                       `((when (and wide0 (>= (the fixnum (- (1+ rem-limit) low)) ,width))
                           (cond
                             ((and wide2 wide1 (>= ml 3))
                              ,(%teddy-backward-triple-search tier fn-name width))
                             ((and wide1 (>= ml 2))
                              ,(%teddy-backward-pair-search tier fn-name width))
                             (t
                              ,(%teddy-backward-single-search tier fn-name width))))
                         ,@(when (and (eq tier :avx512)
                                      (member :avx2 (compiled-tiers :shuffle-only t)))
                             `((when (and wide0 (>= (the fixnum (- (1+ rem-limit) low)) 32))
                                 (cond
                                   ((and wide2 wide1 (>= ml 3))
                                    ,(%teddy-backward-triple-search :avx2 fn-name 32))
                                   ((and wide1 (>= ml 2))
                                    ,(%teddy-backward-pair-search :avx2 fn-name 32))
                                   (t
                                    ,(%teddy-backward-single-search :avx2 fn-name 32)))))))))
                  (if wide0
                      (loop for cand of-type fixnum from rem-limit downto low
                            when (and (teddy-first-byte-p wide0 (sb-sys:sap-ref-8 sap cand))
                                      (teddy-match-at-sap sap cand literals stop case-fold by-first))
                              do (return-from ,fn-name cand))
                      (loop for cand of-type fixnum from rem-limit downto low
                            when (teddy-match-at-sap sap cand literals stop case-fold by-first)
                              do (return-from ,fn-name cand)))
                  -1)))))

(%define-teddy-backward-tiers)

(defmacro %define-teddy-backward-dispatch ()
  `(progn
     (declaim (ftype (function * (values fixnum &optional)) simd-find-teddy-sap-backward))
     (defun simd-find-teddy-sap-backward (sap low high literals stop case-fold
                                          &optional by-first wide0 wide1 min-len wide2)
       "Return the rightmost place in [LOW, HIGH) where one of LITERALS matches
with end <= STOP, or -1.  Optional WIDE0, WIDE1, WIDE2 are the 128-byte nibble
tables for the first three bytes and MIN-LEN is the shortest literal length."
       (declare (type sb-sys:system-area-pointer sap)
                (type fixnum low high stop)
                (type simple-vector literals)
                (type (or null simple-vector) by-first)
                (type (or null (simple-array (unsigned-byte 8) (128)))
                      wide0 wide1 wide2)
                (type (or null fixnum) min-len))
       (case (simd-tier)
         ,@(loop for tier in (compiled-tiers)
                 unless (eq tier :scalar)
                   collect `(,tier (,(%tier-fn-name 'simd-find-teddy-sap-backward tier)
                                    sap low high literals stop case-fold
                                    by-first wide0 wide1 min-len wide2)))
         (t (,(%tier-fn-name 'simd-find-teddy-sap-backward :scalar)
             sap low high literals stop case-fold
             by-first wide0 wide1 min-len wide2))))))

(%define-teddy-backward-dispatch)

;;; 8-way unrolled byte counting over SAP & branchless 1->1 byte transform

;; The vector part of the count is written by the functions below, when the
;; count is compiled.  Each lane of a vector is counted with its own sum, four
;; sums in turn, so that the adds do not wait for each other.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %count-tally-loops (width)
    "The code of two loops that call TALLY for the vectors of WIDTH bytes.  The
first reads eight vectors at a time, and adds them to the sums A, B, C and D in
turn.  The second reads one at a time."
    (declare (type (integer 1 64) width))
    `((loop while (<= (+ i ,(* 8 width)) end)
            do ,@(loop for k below 8
                       collect `(tally ,(nth (mod k 4) '(a b c d))
                                       ,(* k width)))
               (incf i ,(* 8 width)))
      (loop while (<= (+ i ,width) end)
            do (tally a 0)
               (incf i ,width))))

  (defun %count-tail (tier width mask-bits counter)
    "The code that counts the last vector, which overlaps the one before, in
COUNTER."
    (let ((shift (tier-lane-shift tier)))
      `(when (and (< i end) (>= (- end start) ,width))
         (let* ((tail-i (- end ,width))
                (skip (- i tail-i))
                (mask (ash (the (unsigned-byte ,mask-bits)
                                (%mask-8=/tier ,tier (%load-8/tier ,tier sap tail-i)
                                               target))
                           (- (ash skip ,shift)))))
           (declare (type fixnum tail-i skip)
                    (type (unsigned-byte 64) mask))
           (incf ,counter (fpopcount mask))
           (setf i end)))))

  (defun %count-u8-avx512 ()
    "The code that counts with vectors of 64 bytes."
    `(let ((target (%broadcast-8/tier :avx512 byte))
           (a 0) (b 0) (c 0) (d 0))
       (declare (type (unsigned-byte 58) a b c d))
       (macrolet ((tally (sum lane-offset)
                    `(incf ,sum
                           (fpopcount
                            (the (unsigned-byte 64)
                                 (%mask-8=/tier :avx512
                                                (%load-8/tier :avx512 sap (+ i ,lane-offset))
                                                target))))))
         ,@(%count-tally-loops 64))
       ,(%count-tail :avx512 64 64 'a)
       (incf n (+ a b c d))))

  (defun %count-u8-avx2 ()
    "The code that counts with vectors of 32 bytes."
    #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
    `(let ((target (avx2:u8.32-broadcast byte))
           (ones (avx2:u8.32-broadcast 1))
           (zeros (avx2:u8.32-broadcast 0))
           (a (avx2:u64.4 0)) (b (avx2:u64.4 0))
           (c (avx2:u64.4 0)) (d (avx2:u64.4 0)))
       (macrolet ((tally (acc lane-offset)
                    `(setf ,acc
                           (avx2:u64.4+
                            ,acc
                            (avx2:u8.32-sad
                             (avx2:u8.32-and
                              (avx2:u8.32=
                               (avx2:u8.32-sap-ref sap (+ i ,lane-offset))
                               target)
                              ones)
                             zeros)))))
         ,@(%count-tally-loops 32))
       (let ((sum (avx2:u64.4+ (avx2:u64.4+ a b) (avx2:u64.4+ c d))))
         (multiple-value-bind (l0 l1 l2 l3) (avx2:u64.4-values sum)
           (incf n (+ (the fixnum l0) (the fixnum l1)
                      (the fixnum l2) (the fixnum l3)))))
       ,(%count-tail :avx2 32 32 'n))
    #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
    nil)

  (defun %count-u8-swar ()
    "The code that counts with 64-bit SWAR words of 8 bytes."
    `(let ((target (%broadcast-8/tier :swar byte))
           (a 0) (b 0) (c 0) (d 0))
       (declare (type (unsigned-byte 58) a b c d))
       (macrolet ((tally (sum lane-offset)
                    `(incf ,sum
                           (fpopcount
                            (the (unsigned-byte 64)
                                 (%mask-8=/tier :swar
                                                (%load-8/tier :swar sap (+ i ,lane-offset))
                                                target))))))
         ,@(%count-tally-loops 8))
       ,(%count-tail :swar 8 64 'a)
       (incf n (+ a b c d)))))

(defmacro %define-count-u8-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-count-u8-sap tier)
             collect
             `(defun ,fn-name (sap start end byte)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end)
                         (type (unsigned-byte 8) byte)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let ((i start)
                      (n 0))
                  (declare (type fixnum i n))
                  ,(ecase tier
                     (:avx512 (%count-u8-avx512))
                     (:avx2   (%count-u8-avx2))
                     (:swar   (%count-u8-swar))
                     (:scalar nil))
                  (loop while (< i end)
                        do (when (= (sb-sys:sap-ref-8 sap i) byte)
                             (incf n))
                           (incf i))
                  n)))))

(%define-count-u8-tiers)

(define-tiered-dispatch simd-count-u8-sap (sap start end byte)
  :doc "Count occurrences of BYTE in SAP[START..END) using 8-way unrolled SIMD/SWAR."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end)
                          (type (unsigned-byte 8) byte))))

;; The vector part of the count is written by the functions below, when the
;; count is compiled.  The mask of a vector has a bit for each BYTE in it.  A
;; BYTE ends an empty line if the place before it is a BYTE too, so the mask
;; is shifted by one lane and ANDed with itself.  PREV (or PREV-BYTE on :SWAR)
;; is the last lane of the vector before, which is shifted in.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %empty-tally (tier width offset)
    "The code that counts the vector of WIDTH bytes at I plus OFFSET."
    (declare (type (integer 1 64) width))
    (if (eq tier :swar)
        `(let ((mask (the (unsigned-byte 64)
                          (%mask-8=/tier :swar (%load-8/tier :swar sap (+ i ,offset))
                                         target))))
           (incf all (fpopcount mask))
           (incf empty
                 (fpopcount
                  (logand mask
                          (logior (ldb (byte 64 0) (ash mask 8))
                                  prev-byte))))
           (setf prev-byte (ash mask -56)))
        `(let ((mask (the (unsigned-byte ,width)
                          (%mask-8=/tier ,tier (%load-8/tier ,tier sap (+ i ,offset))
                                         target))))
           (incf all (fpopcount mask))
           (incf empty
                 (fpopcount
                  (logand mask
                          (logior (ldb (byte ,width 0)
                                       (ash mask 1))
                                  prev))))
           (setf prev (ash mask ,(- 1 width))))))

  (defun %count-empty-vectors-form (tier)
    (let ((width (tier-width tier)))
      (when (plusp width)
        `(let ((target (%broadcast-8/tier ,tier byte))
               ,@(when (eq tier :swar) '((prev-byte #x80))))
           ,@(when (eq tier :swar) '((declare (type (unsigned-byte 8) prev-byte))))
           (loop while (<= (+ i ,(* 4 width)) end)
                 do ,@(loop for k below 4
                            collect (%empty-tally tier width (* k width)))
                    (incf i ,(* 4 width)))
           (loop while (<= (+ i ,width) end)
                 do ,(%empty-tally tier width 0)
                    (incf i ,width))
           ,@(when (eq tier :swar) '((setf prev (ash prev-byte -7)))))))))

(defmacro %define-count-empty-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-count-empty-lines-sap tier)
             collect
             `(defun ,fn-name (sap start end byte)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end)
                         (type (unsigned-byte 8) byte)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let ((i start)
                      (empty 0)
                      (all 0)
                      ;; the last place was a byte that ends a line
                      (prev 1))
                  (declare (type fixnum i empty all)
                           (type bit prev))
                  ,(%count-empty-vectors-form tier)
                  (loop while (< i end)
                        do (cond ((/= (sb-sys:sap-ref-8 sap i) byte)
                                  (setf prev 0))
                                 (t (incf all)
                                    (incf empty prev)
                                    (setf prev 1)))
                           (incf i))
                  (values empty all))))))

(%define-count-empty-tiers)

(define-tiered-dispatch simd-count-empty-lines-sap (sap start end byte)
  :doc "Count the occurrences of BYTE in SAP[START..END), and those that end an
empty line.  START begins a line.  Return the empty ones and all."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end)
                          (type (unsigned-byte 8) byte))))

;; The vector part of the search is written by the functions below, when the
;; search is compiled.  The mask of a vector has a bit for each BYTE in it.
;; Four vectors are counted at a time, and while the count is below what is
;; left to find, the whole block is skipped.  Where it is not, the bits of the
;; vector that has it are dropped one at a time, until the one is the last.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %nth-pick-bit (fn-name shift base mask rest)
    "The code that returns the place after the REST-th bit of MASK.  BASE is the
place of the vector."
    `(let ((m ,mask)
           (r ,rest))
       (declare (type (unsigned-byte 64) m)
                (type fixnum r))
       (loop repeat (1- r)
             do (setf m (logand m (1- m))))
       (return-from ,fn-name
         (values (+ ,base (ash (the (mod 64) (ftzcnt m)) ,(- shift)) 1) 0))))

  (defun %nth-block-hit (fn-name shift width)
    "The code that finds the place in the block of four vectors, which has the
bit that is next to find."
    (declare (type (integer 1 64) width))
    `(cond
       ((< tot rem)
        (decf rem tot)
        (incf i stride))
       ((>= c0 rem)
        ,(%nth-pick-bit fn-name shift 'i 'm0 'rem))
       ((>= (+ c0 c1) rem)
        (let ((r (- rem c0)))
          ,(%nth-pick-bit fn-name shift `(+ i ,width) 'm1 'r)))
       ((>= (+ c0 c1 c2) rem)
        (let ((r (- rem c0 c1)))
          ,(%nth-pick-bit fn-name shift `(+ i ,(* 2 width)) 'm2 'r)))
       (t
        (let ((r (- rem c0 c1 c2)))
          ,(%nth-pick-bit fn-name shift `(+ i ,(* 3 width)) 'm3 'r)))))

  (defun %nth-block-loop (tier fn-name shift width)
    "The code that reads four vectors at a time."
    (declare (type (integer 1 64) width))
    `(loop while (<= (+ i stride) end)
           do (let* ((m0 (the (unsigned-byte 64)
                              (%mask-8=/tier ,tier (%load-8/tier ,tier sap i) target)))
                     (m1 (the (unsigned-byte 64)
                              (%mask-8=/tier ,tier (%load-8/tier ,tier sap (+ i ,width)) target)))
                     (m2 (the (unsigned-byte 64)
                              (%mask-8=/tier ,tier (%load-8/tier ,tier sap (+ i ,(* 2 width)))
                                             target)))
                     (m3 (the (unsigned-byte 64)
                              (%mask-8=/tier ,tier (%load-8/tier ,tier sap (+ i ,(* 3 width)))
                                             target)))
                     (c0 (fpopcount m0))
                     (c1 (fpopcount m1))
                     (c2 (fpopcount m2))
                     (c3 (fpopcount m3))
                     (tot (+ c0 c1 c2 c3)))
                (declare (type (unsigned-byte 64) m0 m1 m2 m3)
                         (type fixnum c0 c1 c2 c3 tot))
                ,(%nth-block-hit fn-name shift width))))

  (defun %nth-single-loop (tier fn-name shift width)
    "The code that reads one vector at a time, for what the blocks leave."
    (declare (type (integer 1 64) width))
    `(loop while (<= (+ i ,width) end)
           do (let* ((m (the (unsigned-byte 64)
                             (%mask-8=/tier ,tier (%load-8/tier ,tier sap i) target)))
                     (c (fpopcount m)))
                (declare (type (unsigned-byte 64) m)
                         (type fixnum c))
                (when (>= c rem)
                  ,(%nth-pick-bit fn-name shift 'i 'm 'rem))
                (decf rem c)
                (incf i ,width))))

  (defun %find-nth-vectors-form (tier fn-name)
    (let ((width (tier-width tier))
          (shift (tier-lane-shift tier)))
      (when (plusp width)
        `(let ((target (%broadcast-8/tier ,tier byte))
               (stride ,(* 4 width)))
           (declare (type fixnum stride))
           ,(%nth-block-loop tier fn-name shift width)
           ,(%nth-single-loop tier fn-name shift width))))))

(defmacro %define-find-nth-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-find-nth-u8-sap-forward tier)
             collect
             `(defun ,fn-name (sap start end byte target-count)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end target-count)
                         (type (unsigned-byte 8) byte)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (when (or (<= target-count 0) (>= start end))
                  (return-from ,fn-name
                    (values start (max 0 target-count))))
                (let ((i start)
                      (rem target-count))
                  (declare (type fixnum i rem))
                  ,(%find-nth-vectors-form tier fn-name)
                  (loop while (< i end)
                        do (when (= (sb-sys:sap-ref-8 sap i) byte)
                             (decf rem)
                             (when (zerop rem)
                               (return-from ,fn-name (values (1+ i) 0))))
                           (incf i))
                  (values end rem))))))

(%define-find-nth-tiers)

(define-tiered-dispatch simd-find-nth-u8-sap-forward (sap start end byte target-count)
  :doc "Return the offset after the TARGET-COUNT-th BYTE in SAP[START..END), and
0, with 4-way unrolled SIMD/SWAR popcount scanning.  If there are fewer, return END
and how many are left to find."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end target-count)
                          (type (unsigned-byte 8) byte))))

;; The vector part of the copy is written by the functions below, when the
;; copy is compiled.  PACKAGE-NAME is the package of the vectors, which is
;; there only if the build has them.  A vector of the bytes is compared with
;; FROM-BYTE, and those that are equal are taken from TO-V.  A tail that is
;; shorter than a vector is done by the last vector, which overlaps the one
;; before.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %replace-pass (package width fold)
    "The code that copies the vectors of WIDTH bytes of PACKAGE, and the last
one.  If FOLD, a letter of the other case is replaced too."
    (declare (type (integer 1 64) width))
    (flet ((operation (suffix)
             (find-symbol (format nil "U8.~D~A" width suffix) package)))
      (let ((sap-ref (operation "-SAP-REF"))
            (same (operation "="))
            (bit-or (operation "-OR"))
            (select (operation "-IF")))
        (flet ((match (v)
                 (if fold
                     `(,same (,bit-or ,v case-v) from-v)
                     `(,same ,v from-v))))
          `((loop while (<= (+ off ,width) len)
                  do (let* ((v (,sap-ref src (+ start off)))
                            (m ,(match 'v)))
                       (setf (,sap-ref dst (+ dst-start off))
                             (,select m to-v v)))
                     (incf off ,width))
            (when (< off len)
              (let* ((tail (- len ,width))
                     (v (,sap-ref src (+ start tail)))
                     (m ,(match 'v)))
                (declare (type fixnum tail))
                (setf (,sap-ref dst (+ dst-start tail))
                      (,select m to-v v)
                      off len))))))))

  (defun %replace-vectors (package-name width)
    "The code that copies in vectors of WIDTH bytes of the package, or nil if
there is no such package."
    (declare (type string package-name)
             (type (integer 1 64) width))
    (let ((package (find-package package-name)))
      (when package
        (let ((broadcast (find-symbol (format nil "U8.~D-BROADCAST" width)
                                      package)))
          `(when (>= len ,width)
             (let ((from-v (,broadcast from-byte))
                   (to-v (,broadcast to-byte)))
               (if (and fold-ascii (<= 97 from-byte 122))
                   (let ((case-v (,broadcast 32)))
                     ,@(%replace-pass package width t))
                   (progn
                     ,@(%replace-pass package width nil)))))))))

  (defun %replace-swar ()
    "The code that copies 8-byte SWAR words, replacing FROM-BYTE with TO-BYTE."
    `(when (>= len 8)
       (let ((from-v (%broadcast-8/tier :swar from-byte))
             (to-v (%broadcast-8/tier :swar to-byte))
             (case-v (if (and fold-ascii (<= 97 from-byte 122))
                         #x2020202020202020
                         0)))
         (declare (type (unsigned-byte 64) from-v to-v case-v))
         (loop while (<= (+ off 8) len)
               do (let* ((v (sb-sys:sap-ref-64 src (+ start off)))
                         (msb (%mask-8=/tier :swar (logior v case-v) from-v))
                         (full-m (%swar-msb-to-full-mask msb)))
                    (declare (type (unsigned-byte 64) v msb full-m))
                    (setf (sb-sys:sap-ref-64 dst (+ dst-start off))
                          (logior (logandc2 v full-m) (logand to-v full-m))))
                  (incf off 8))
         (when (< off len)
           (let* ((tail (- len 8))
                  (v (sb-sys:sap-ref-64 src (+ start tail)))
                  (msb (%mask-8=/tier :swar (logior v case-v) from-v))
                  (full-m (%swar-msb-to-full-mask msb)))
             (declare (type fixnum tail)
                      (type (unsigned-byte 64) v msb full-m))
             (setf (sb-sys:sap-ref-64 dst (+ dst-start tail))
                   (logior (logandc2 v full-m) (logand to-v full-m))
                   off len)))))))

(defmacro %define-replace-u8-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-replace-u8-sap tier)
             collect
             `(defun ,fn-name (src start end dst dst-start from-byte to-byte
                               &optional fold-ascii)
                (declare (type sb-sys:system-area-pointer src dst)
                         (type fixnum start end dst-start)
                         (type (unsigned-byte 8) from-byte to-byte)
                         (type boolean fold-ascii)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let* ((len (- end start))
                       (off 0)
                       (hi-byte (if (and fold-ascii (<= 97 from-byte 122))
                                    (- from-byte 32)
                                    from-byte)))
                  (declare (type fixnum len off)
                           (type (unsigned-byte 8) hi-byte))
                  (when (<= len 0)
                    (return-from ,fn-name nil))
                  ,(ecase tier
                     (:avx512 (%replace-vectors "SB-SIMD-AVX512BW" 64))
                     (:avx2   (%replace-vectors "SB-SIMD-AVX2" 32))
                     (:swar   (%replace-swar))
                     (:scalar nil))
                  (loop while (< off len)
                        for b of-type (unsigned-byte 8)
                          = (sb-sys:sap-ref-8 src (+ start off))
                        do (setf (sb-sys:sap-ref-8 dst (+ dst-start off))
                                 (if (or (= b from-byte) (= b hi-byte)) to-byte b))
                           (incf off))
                  nil)))))

(%define-replace-u8-tiers)

(define-tiered-dispatch simd-replace-u8-sap
    (src start end dst dst-start from-byte to-byte &optional fold-ascii)
  :doc "Branchlessly copy SRC[START..END) to DST[DST-START..), replacing FROM-BYTE
with TO-BYTE (and uppercase ASCII counterpart when FOLD-ASCII is true).
Safe when SRC and DST point to the same memory with START = DST-START."
  :declarations ((declare (type sb-sys:system-area-pointer src dst)
                          (type fixnum start end dst-start)
                          (type (unsigned-byte 8) from-byte to-byte)
                          (type boolean fold-ascii))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %swap-swar-loop ()
    "In-place 8-byte SWAR swap of BYTE-A and BYTE-B from I up to END."
    `(when (<= (+ i 8) end)
       (let ((a-v (%broadcast-8/tier :swar byte-a))
             (b-v (%broadcast-8/tier :swar byte-b))
             (xor-v (%broadcast-8/tier :swar (logxor byte-a byte-b))))
         (declare (type (unsigned-byte 64) a-v b-v xor-v))
         (loop while (<= (+ i 8) end)
               do (let* ((v (sb-sys:sap-ref-64 sap i))
                         (m (logior (%mask-8=/tier :swar v a-v)
                                    (%mask-8=/tier :swar v b-v)))
                         (full-m (%swar-msb-to-full-mask m)))
                    (declare (type (unsigned-byte 64) v m full-m))
                    (setf (sb-sys:sap-ref-64 sap i)
                          (logxor v (logand xor-v full-m))))
                  (incf i 8)))))

  (defun %swap-vectors (package-name width)
    "In-place vector swap of BYTE-A and BYTE-B in non-overlapping WIDTH-byte
blocks from I up to END."
    (declare (type string package-name)
             (type (integer 1 64) width))
    (let ((package (find-package package-name)))
      (when package
        (flet ((operation (suffix)
                 (find-symbol (format nil "U8.~D~A" width suffix) package)))
          (let ((broadcast (operation "-BROADCAST"))
                (sap-ref (operation "-SAP-REF"))
                (same (operation "="))
                (select (operation "-IF")))
            `(when (<= (+ i ,width) end)
               (let ((a-v (,broadcast byte-a))
                     (b-v (,broadcast byte-b)))
                 (loop while (<= (+ i ,width) end)
                       do (let* ((v (,sap-ref sap i))
                                 (ma (,same v a-v))
                                 (mb (,same v b-v))
                                 (r (,select ma b-v v)))
                            (setf (,sap-ref sap i) (,select mb a-v r)))
                          (incf i ,width))))))))))

(defmacro %define-swap-u8-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-swap-u8-sap tier)
             collect
             `(defun ,fn-name (sap start end byte-a byte-b)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end)
                         (type (unsigned-byte 8) byte-a byte-b)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (when (or (>= start end) (= byte-a byte-b))
                  (return-from ,fn-name nil))
                (let ((i start))
                  (declare (type fixnum i))
                  ,(ecase tier
                     (:avx512 `(progn ,(%swap-vectors "SB-SIMD-AVX512BW" 64)
                                      ,@(when (compiled-swar-p)
                                          (list (%swap-swar-loop)))))
                     (:avx2   `(progn ,(%swap-vectors "SB-SIMD-AVX2" 32)
                                      ,@(when (compiled-swar-p)
                                          (list (%swap-swar-loop)))))
                     (:swar   (%swap-swar-loop))
                     (:scalar nil))
                  (loop while (< i end)
                        for b of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap i)
                        do (cond ((= b byte-a) (setf (sb-sys:sap-ref-8 sap i) byte-b))
                                 ((= b byte-b) (setf (sb-sys:sap-ref-8 sap i) byte-a)))
                           (incf i))
                  nil)))))

(%define-swap-u8-tiers)

(define-tiered-dispatch simd-swap-u8-sap (sap start end byte-a byte-b)
  :doc "Swap every occurrence of BYTE-A and BYTE-B in-place in SAP[START..END)."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end)
                          (type (unsigned-byte 8) byte-a byte-b))))

;;; UB8-VECTOR convenience wrappers

(declaim (inline simd-find-u8-ub8-forward simd-count-u8-ub8))
(defun simd-find-u8-ub8-forward (vec start end byte)
  ;; The SAP is boxed to be passed to the kernel, which is a full call.
  (declare (type ub8-vector vec)
           (type fixnum start end)
           (type (unsigned-byte 8) byte)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (sb-sys:with-pinned-objects (vec)
    (simd-find-u8-sap-forward (sb-sys:vector-sap vec) start end byte)))

(defun simd-count-u8-ub8 (vec start end byte)
  ;; The SAP is boxed to be passed to the kernel, which is a full call.
  (declare (type ub8-vector vec)
           (type fixnum start end)
           (type (unsigned-byte 8) byte)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (sb-sys:with-pinned-objects (vec)
    (simd-count-u8-sap (sb-sys:vector-sap vec) start end byte)))

;;; Prefilter dispatch directly on SAP

(declaim (inline run-sap-byte-prefilter))
(defun run-sap-byte-prefilter (kind data sap from to forward)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum from to)
           (optimize (speed 3) (safety 0)))
  (when (>= from to)
    (return-from run-sap-byte-prefilter -1))
  (ecase kind
    (:byte
     (let ((b0 (aref (the ub8-vector data) 0)))
       (if forward
           (simd-find-u8-sap-forward sap from to b0)
           (simd-find-u8-sap-backward sap from to b0))))
    (:bytes2
     (let* ((v (the ub8-vector data))
            (b0 (aref v 0))
            (b1 (aref v 1)))
       (if forward
           (simd-find-bytes2-u8-sap-forward sap from to b0 b1)
           (simd-find-bytes2-u8-sap-backward sap from to b0 b1))))
    (:bytes4
     (let* ((v (the ub8-vector data))
            (b0 (aref v 0))
            (b1 (aref v 1))
            (b2 (aref v 2))
            (b3 (aref v (1- (length v)))))
       (if forward
           (simd-find-bytes4-u8-sap-forward sap from to b0 b1 b2 b3)
           (simd-find-bytes4-u8-sap-backward sap from to b0 b1 b2 b3))))
    (:ascii-lut
     (if forward
         (simd-find-ascii-lut-sap-forward sap from to data)
         (simd-find-ascii-lut-sap-backward sap from to data)))))

(declaim (inline simd-find-pf-literal-sap-forward))
(defun simd-find-pf-literal-sap-forward
    (sap start end literal rare-a rare-b case-fold)
  "Position of the first LITERAL in SAP[START..END), or -1.  A literal of
one byte is searched with a single load."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end rare-a rare-b)
           (type ub8-vector literal))
  (if (= (length literal) 1)
      (let ((b0 (aref literal 0)))
        (declare (type (unsigned-byte 8) b0))
        (if (and case-fold (<= 97 (logior b0 32) 122))
            (simd-find-bytes2-u8-sap-forward
             sap start end (logior b0 32) (logandc2 b0 32))
            (simd-find-u8-sap-forward sap start end b0)))
      (simd-find-literal-sap-forward
       sap start end literal rare-a rare-b case-fold)))

;; PREFILTER-CANDIDATE-SAP looks at the kind of the prefilter and calls one of
;; the functions below.  They are inline, so that it is one function in the
;; end.  A search goes forward if FROM is not after LIMIT, and else backward.
;; LOW and HIGH are the places in order.

(declaim (inline %candidate-bol %candidate-literal %lead-in-set-p
                 %lead-run-start %lead-literal-forward
                 %lead-literal-backward %candidate-lead-forward
                 %candidate-lead-backward %candidate-teddy))

(defun %candidate-bol (regexp sap from limit beg end forward)
  "The next place that begins a line, or -1, for a prefilter that is ^."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from limit beg end)
           (optimize (speed 3) (safety 0)))
  (let ((delim (re-line-delim regexp)))
    (declare (type (unsigned-byte 8) delim))
    (cond
      ((or (= from beg) (= (sb-sys:sap-ref-8 sap (1- from)) delim)) from)
      (forward
       (let ((found (simd-find-u8-sap-forward sap from (min limit end) delim)))
         (if (< found 0) -1 (1+ found))))
      (t
       (let ((found (simd-find-u8-sap-backward
                     sap (max beg (1- limit)) (1- from) delim)))
         (cond ((>= found 0) (1+ found))
               ((<= limit beg) beg)
               (t -1)))))))

(defun %candidate-literal (pf sap low high stop forward)
  "The next place of a string, or -1, for a prefilter that is a string."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (optimize (speed 3) (safety 0)))
  (let* ((literal (the ub8-vector (pf-lit pf)))
         (offset (pf-offset pf))
         (lit-from (+ low offset))
         (lit-to (min (+ high offset 1) (- (+ stop 1) (length literal)))))
    (declare (type fixnum offset lit-from lit-to))
    (if (>= lit-from lit-to)
        -1
        (let ((found (if forward
                         (simd-find-literal-sap-forward
                          sap lit-from lit-to literal
                          (pf-rare-a pf) (pf-rare-b pf) (pf-case-fold pf))
                         (simd-find-literal-sap-backward
                          sap lit-from lit-to literal
                          (pf-rare-a pf) (pf-rare-b pf) (pf-case-fold pf)))))
          (if (< found 0) -1 (the fixnum (- found offset)))))))

(defun %lead-in-set-p (pf byte)
  "True if BYTE is in the set of ASCII bytes that PF has before its string."
  (declare (type re-prefilter pf)
           (type (unsigned-byte 8) byte))
  (cond ((< byte 64) (logbitp byte (pf-lead-lo pf)))
        ((< byte 128) (logbitp (- byte 64) (pf-lead-hi pf)))
        (t nil)))

(defun %lead-run-start (pf sap pos floor)
  "Where the run of bytes of the set before POS begins.  It is not before
FLOOR."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum pos floor))
  (loop while (and (> pos floor)
                   (%lead-in-set-p pf (sb-sys:sap-ref-8 sap (1- pos))))
        do (decf pos))
  pos)

(defun %lead-literal-forward (pf sap from to)
  "The place of the string of PF in SAP[FROM..TO), or -1."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from to))
  (let* ((literal (the ub8-vector (pf-lit pf)))
         (b0 (aref literal 0)))
    (cond ((/= (length literal) 1)
           (simd-find-literal-sap-forward
            sap from to literal (pf-rare-a pf) (pf-rare-b pf)
            (pf-case-fold pf)))
          ((and (pf-case-fold pf) (<= 97 b0 122))
           (simd-find-bytes2-u8-sap-forward sap from to b0 (- b0 32)))
          (t
           (simd-find-u8-sap-forward sap from to b0)))))

(defun %lead-literal-backward (pf sap from to)
  "The last place of the string of PF in SAP[FROM..TO), or -1."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from to))
  (let* ((literal (the ub8-vector (pf-lit pf)))
         (b0 (aref literal 0)))
    (cond ((/= (length literal) 1)
           (simd-find-literal-sap-backward
            sap from to literal (pf-rare-a pf) (pf-rare-b pf)
            (pf-case-fold pf)))
          ((and (pf-case-fold pf) (<= 97 b0 122))
           (simd-find-bytes2-u8-sap-backward sap from to b0 (- b0 32)))
          (t
           (simd-find-u8-sap-backward sap from to b0)))))

(declaim (inline %swar-verify-cs-tbl))
(defun %swar-verify-cs-tbl (sap lo hi cs-tbl)
  "Return -1 iff every byte in SAP[LO..HI) has #xFF in 256-byte CS-TBL,
else return the highest failing offset in [LO, HI)."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum lo hi)
           (type (simple-array (unsigned-byte 8) (256)) cs-tbl)
           (optimize (speed 3) (safety 0)))
  (let ((p hi))
    (declare (type fixnum p))
    (loop while (>= (the fixnum (- p 8)) lo)
          do (decf p 8)
             (unless (= #xff (logand (aref cs-tbl (sb-sys:sap-ref-8 sap p))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 1)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 2)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 3)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 4)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 5)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 6)))
                                     (aref cs-tbl (sb-sys:sap-ref-8 sap (+ p 7)))))
               (loop for q of-type fixnum from (+ p 7) downto p
                     when (zerop (aref cs-tbl (sb-sys:sap-ref-8 sap q)))
                       do (return-from %swar-verify-cs-tbl q))))
    (loop while (> p lo)
          do (decf p)
             (when (zerop (aref cs-tbl (sb-sys:sap-ref-8 sap p)))
               (return-from %swar-verify-cs-tbl p)))
    -1))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %wrap-pos-lut-pin (kind body)
    (if (eq kind :pos-lut)
        `(let ((wide (the (simple-array (unsigned-byte 8) (128)) (cr-lut-wide cr))))
           (sb-sys:with-pinned-objects (wide)
             ,body))
        body))

  (defun %lead-cs-bindings (tier kind)
    "Vector bindings for bit-parallel leading-charset classification."
    `((target (%broadcast-8/tier ,tier byte))
      (fold-v (%broadcast-8/tier ,tier fold-bit))
      ,@(when (member kind '(:range :range2))
          `((lo0-v (%broadcast-8/tier ,tier (cr-lo0 cr)))
            (span0-v (%broadcast-8/tier ,tier (cr-span0 cr)))
            (zero-v (%broadcast-8/tier ,tier 0))))
      ,@(when (eq kind :range2)
          `((lo1-v (%broadcast-8/tier ,tier (cr-lo1 cr)))
            (span1-v (%broadcast-8/tier ,tier (cr-span1 cr)))))
      ,@(when (eq kind :pos-lut)
          `((tables (sb-sys:vector-sap wide))
            (low (%load-8/tier ,tier tables 0))
            (high (%load-8/tier ,tier tables 64))
            (nibble (%broadcast-8/tier ,tier 15))
            (zero-v (%broadcast-8/tier ,tier 0))))
      ,@(when (member kind '(:word :space))
          `((delim-v (%broadcast-8/tier :swar (cr-delim cr)))))))

  (defun %lead-cs-mask-expr (tier kind)
    "Lane mask of bytes in vector/word V belonging to leading charset KIND."
    (ecase kind
      (:range
       `(%mask-range-8/tier ,tier v lo0-v span0-v zero-v))
      (:range2
       `(logior (%mask-range-8/tier ,tier v lo0-v span0-v zero-v)
                (%mask-range-8/tier ,tier v lo1-v span1-v zero-v)))
      (:pos-lut
       `(%lut-mask*/tier ,tier v low high nibble zero-v))
      (:word
       `(%swar-utf8-syntax-ascii-mask :word v delim-v))
      (:space
       `(%swar-utf8-syntax-ascii-mask :space v delim-v))))

  (defun %emit-lead-avx512-loop (fn-name kind p rem-zero-p)
    "Emit a straight-line 64-bit prev-carry doubling loop for :AVX512,
specialized on P = floor(log2(LEAD-MIN)) and REM-ZERO-P."
    (let ((need-p (or (plusp p) (not rem-zero-p))))
      `(loop while (<= (+ i 64) end)
             do (let* ((v (%load-8/tier :avx512 sap i))
                       (cs (the (unsigned-byte 64) ,(%lead-cs-mask-expr :avx512 kind)))
                       (r (logior (ldb (byte 64 0) (ash cs 1)) (ash prev -63)))
                       ,@(when need-p
                           `((p (ldb (byte 64 0) (ash prev 1))))))
                  (declare (type (unsigned-byte 64) cs r ,@(when need-p '(p))))
                  (setf prev cs)
                  ,@(loop for m from 0 below p
                          for step = (ash 1 m)
                          for update-p = (or (< m (1- p)) (not rem-zero-p))
                          collect (if update-p
                                      `(setf r (logand r (logior (ldb (byte 64 0) (ash r ,step))
                                                                 (ash p ,(- step 64))))
                                             p (logand p (ldb (byte 64 0) (ash p ,step))))
                                      `(setf r (logand r (logior (ldb (byte 64 0) (ash r ,step))
                                                                 (ash p ,(- step 64)))))))
                  ,@(unless rem-zero-p
                      `((setf r (logand r (logior (ldb (byte 64 0)
                                                       (ash r (the (integer 1 31) lm-rem)))
                                                  (ash p (the (integer -63 -33)
                                                              (- lm-rem 64))))))))
                  (when (plusp r)
                    (let* ((x-mask (the (unsigned-byte 64)
                                        (%mask-8=/tier :avx512
                                                       (%or-8/tier :avx512 v fold-v)
                                                       target)))
                           (cands (logand x-mask r)))
                      (declare (type (unsigned-byte 64) x-mask cands))
                      (when (plusp cands)
                        (return-from ,fn-name (the fixnum (+ i (the (mod 64) (ftzcnt cands)))))))))
                (incf i 64))))

  (defun %emit-lead-avx2-loop (fn-name kind p rem-zero-p)
    "Emit a straight-line single-u64 prev-carry doubling loop for :AVX2,
specialized on P = floor(log2(LEAD-MIN)) and REM-ZERO-P."
    `(loop while (<= (+ i 32) end)
           do (let* ((v (%load-8/tier :avx2 sap i))
                     (cs (the (unsigned-byte 32) ,(%lead-cs-mask-expr :avx2 kind)))
                     (r (logior (ldb (byte 64 0) (ash cs 32)) prev)))
                (declare (type (unsigned-byte 32) cs)
                         (type (unsigned-byte 64) r))
                (setf prev cs)
                ,@(loop for m from 0 below p
                        for step = (ash 1 m)
                        collect `(setf r (logand r (ldb (byte 64 0) (ash r ,step)))))
                ,@(unless rem-zero-p
                    `((setf r (logand r (ldb (byte 64 0) (ash r (the (integer 1 15) lm-rem)))))))
                (let ((r32 (ldb (byte 32 31) r)))
                  (declare (type (unsigned-byte 32) r32))
                  (when (plusp r32)
                    (let* ((x-mask (the (unsigned-byte 32)
                                        (%mask-8=/tier :avx2
                                                       (%or-8/tier :avx2 v fold-v)
                                                       target)))
                           (cands (logand x-mask r32)))
                      (declare (type (unsigned-byte 32) x-mask cands))
                      (when (plusp cands)
                        (return-from ,fn-name (the fixnum (+ i (the (mod 32) (ftzcnt cands))))))))))
              (incf i 32)))

  (defun %emit-lead-swar-loop (fn-name kind p rem-zero-p)
    "Emit a straight-line 32-byte batched single-u64 prev-carry doubling loop
for :SWAR, specialized on P = floor(log2(LEAD-MIN)) and REM-ZERO-P."
    `(loop while (<= (+ i 32) end)
           do (let ((cs 0))
                (declare (type (unsigned-byte 32) cs))
                (let ((v (sb-sys:sap-ref-64 sap i)))
                  (declare (type (unsigned-byte 64) v))
                  (setf cs (pack8 ,(%lead-cs-mask-expr :swar kind))))
                (let ((v (sb-sys:sap-ref-64 sap (+ i 8))))
                  (declare (type (unsigned-byte 64) v))
                  (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 8))))
                (let ((v (sb-sys:sap-ref-64 sap (+ i 16))))
                  (declare (type (unsigned-byte 64) v))
                  (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 16))))
                (let ((v (sb-sys:sap-ref-64 sap (+ i 24))))
                  (declare (type (unsigned-byte 64) v))
                  (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 24))))
                (let ((r (logior (ldb (byte 64 0) (ash cs 32)) prev)))
                  (declare (type (unsigned-byte 64) r))
                  (setf prev cs)
                  ,@(loop for m from 0 below p
                          for step = (ash 1 m)
                          collect `(setf r (logand r (ldb (byte 64 0) (ash r ,step)))))
                  ,@(unless rem-zero-p
                      `((setf r (logand r (ldb (byte 64 0) (ash r (the (integer 1 15) lm-rem)))))))
                  (let ((r32 (ldb (byte 32 31) r)))
                    (declare (type (unsigned-byte 32) r32))
                    (when (plusp r32)
                      (let ((x32 0))
                        (declare (type (unsigned-byte 32) x32))
                        (setf x32 (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap i) fold-v) target)))
                        (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 8)) fold-v) target)) 8)))
                        (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 16)) fold-v) target)) 16)))
                        (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 24)) fold-v) target)) 24)))
                        (let ((cands (logand x32 r32)))
                          (declare (type (unsigned-byte 32) cands))
                          (when (plusp cands)
                            (return-from ,fn-name (the fixnum (+ i (the (mod 32) (ftzcnt cands))))))))))))
              (incf i 32)))

  (defun %lead-bitpar-avx512 (fn-name kind)
    (%wrap-pos-lut-pin
     kind
     `(let* (,@(%lead-cs-bindings :avx512 kind))
        (declare ,@(when (member kind '(:range :range2)) '((ignorable zero-v))))
        (if (< lead-min 64)
            ;; Exact branchless prev-carry doubling for 1 <= lead-min <= 63 (zero false positives)
            (let* ((lm-p (the (integer 0 5) (1- (integer-length lead-min))))
                   (lm-rem (the (integer 0 31) (- lead-min (the fixnum (ash 1 lm-p)))))
                   (prev 0))
              (declare (type (integer 0 5) lm-p)
                       (type (integer 0 31) lm-rem)
                       (type (unsigned-byte 64) prev))
              (loop for d of-type fixnum from 1 to lead-min
                    when (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                      do (setf prev (logior prev
                                            (the (unsigned-byte 64)
                                                 (ash 1 (the (mod 64) (- 64 d)))))))
              (ecase lm-p
                (0 ,(%emit-lead-avx512-loop fn-name kind 0 t))
                ,@(loop for p from 1 to 5
                        collect `(,p (if (zerop lm-rem)
                                         ,(%emit-lead-avx512-loop fn-name kind p t)
                                         ,(%emit-lead-avx512-loop fn-name kind p nil))))))
            ;; Long-run path (lead-min >= 64): zero doubling, skip target check unless run hits lead-min
            (progn
              (setf run-len 0)
              (loop for d of-type fixnum from 1 to lead-min
                    while (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                    do (incf run-len))
              (loop while (<= (+ i 64) end)
                    do (let* ((v (%load-8/tier :avx512 sap i))
                              (cs (the (unsigned-byte 64) ,(%lead-cs-mask-expr :avx512 kind)))
                              (inv (logxor cs #xffffffffffffffff)))
                         (declare (type (unsigned-byte 64) cs inv))
                         (when (plusp run-len)
                           (let* ((lead-run (if (zerop inv) 64 (the (mod 64) (ftzcnt inv))))
                                  (lo-j (the fixnum (- lead-min run-len))))
                             (declare (type fixnum lead-run lo-j))
                             (when (and (<= lo-j 63) (<= lo-j lead-run))
                               (let* ((hi-j (the fixnum (min 63 lead-run)))
                                      (hi-mask (if (= hi-j 63)
                                                   #xffffffffffffffff
                                                   (1- (the (unsigned-byte 64)
                                                            (ash 1 (the (integer 1 64) (1+ hi-j)))))))
                                      (lo-mask (if (<= lo-j 0)
                                                   0
                                                   (1- (the (unsigned-byte 64)
                                                            (ash 1 (the (mod 64) lo-j))))))
                                      (cross-r (logandc2 hi-mask lo-mask))
                                      (x-mask (the (unsigned-byte 64)
                                                   (%mask-8=/tier :avx512
                                                                  (%or-8/tier :avx512 v fold-v)
                                                                  target)))
                                      (cands (logand x-mask cross-r)))
                                 (declare (type fixnum hi-j)
                                          (type (unsigned-byte 64) hi-mask lo-mask cross-r x-mask cands))
                                 (when (plusp cands)
                                   (return-from ,fn-name (the fixnum (+ i (the (mod 64) (ftzcnt cands))))))))))
                         (setf run-len (if (zerop inv)
                                           (the fixnum (+ run-len 64))
                                           (the fixnum (- 64 (integer-length inv))))))
                       (incf i 64)))))))

  (defun %lead-bitpar-avx2 (fn-name kind)
    (%wrap-pos-lut-pin
     kind
     `(let* (,@(%lead-cs-bindings :avx2 kind))
        (declare ,@(when (member kind '(:range :range2)) '((ignorable zero-v))))
        (if (<= lead-min 32)
            ;; Exact branchless single-u64 prev-carry doubling for 1 <= lead-min <= 32
            (let* ((lm-p (the (integer 0 5) (1- (integer-length lead-min))))
                   (lm-rem (the (integer 0 15) (- lead-min (the fixnum (ash 1 lm-p)))))
                   (prev 0))
              (declare (type (integer 0 5) lm-p)
                       (type (integer 0 15) lm-rem)
                       (type (unsigned-byte 32) prev))
              (loop for d of-type fixnum from 1 to lead-min
                    when (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                      do (setf prev (logior prev
                                            (the (unsigned-byte 32)
                                                 (ash 1 (the (mod 32) (- 32 d)))))))
              (ecase lm-p
                (0 ,(%emit-lead-avx2-loop fn-name kind 0 t))
                ,@(loop for p from 1 to 4
                        collect `(,p (if (zerop lm-rem)
                                         ,(%emit-lead-avx2-loop fn-name kind p t)
                                         ,(%emit-lead-avx2-loop fn-name kind p nil))))
                (5 ,(%emit-lead-avx2-loop fn-name kind 5 t))))
            (progn
              (setf run-len 0)
              (loop for d of-type fixnum from 1 to lead-min
                    while (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                    do (incf run-len))
              (loop while (<= (+ i 32) end)
                    do (let* ((v (%load-8/tier :avx2 sap i))
                              (cs (the (unsigned-byte 32) ,(%lead-cs-mask-expr :avx2 kind)))
                              (inv (logxor cs #xffffffff)))
                         (declare (type (unsigned-byte 32) cs inv))
                         (when (plusp run-len)
                           (let* ((lead-run (if (zerop inv) 32 (the (mod 32) (ftzcnt inv))))
                                  (lo-j (the fixnum (- lead-min run-len))))
                             (declare (type fixnum lead-run lo-j))
                             (when (and (<= lo-j 31) (<= lo-j lead-run))
                               (let* ((hi-j (the fixnum (min 31 lead-run)))
                                      (hi-mask (if (= hi-j 31)
                                                   #xffffffff
                                                   (1- (the (unsigned-byte 32)
                                                            (ash 1 (the (integer 1 32) (1+ hi-j)))))))
                                      (lo-mask (if (<= lo-j 0)
                                                   0
                                                   (1- (the (unsigned-byte 32)
                                                            (ash 1 (the (mod 32) lo-j))))))
                                      (cross-r (logandc2 hi-mask lo-mask))
                                      (x-mask (the (unsigned-byte 32)
                                                   (%mask-8=/tier :avx2
                                                                  (%or-8/tier :avx2 v fold-v)
                                                                  target)))
                                      (cands (logand x-mask cross-r)))
                                 (declare (type fixnum hi-j)
                                          (type (unsigned-byte 32) hi-mask lo-mask cross-r x-mask cands))
                                 (when (plusp cands)
                                   (return-from ,fn-name (the fixnum (+ i (the (mod 32) (ftzcnt cands))))))))))
                         (setf run-len (if (zerop inv)
                                           (the fixnum (+ run-len 32))
                                           (the fixnum (- 32 (integer-length inv))))))
                       (incf i 32)))))))

  (defun %lead-bitpar-swar (fn-name kind)
    "32-byte (4-word) batched SWAR bit-parallel leading-charset filter:
single-u64 prev-carry for 1 <= LEAD-MIN <= 32, run-len/lead-run for > 32."
    `(let* (,@(%lead-cs-bindings :swar kind))
       (declare ,@(when (member kind '(:range :range2)) '((ignorable zero-v))))
       (flet ((pack8 (m)
                (declare (type (unsigned-byte 64) m))
                (ash (ldb (byte 64 0) (* m #x0002040810204081)) -56)))
         (declare (inline pack8))
         (if (<= lead-min 32)
             (let* ((lm-p (the (integer 0 5) (1- (integer-length lead-min))))
                    (lm-rem (the (integer 0 15) (- lead-min (the fixnum (ash 1 lm-p)))))
                    (prev 0))
               (declare (type (integer 0 5) lm-p)
                        (type (integer 0 15) lm-rem)
                        (type (unsigned-byte 32) prev))
               (loop for d of-type fixnum from 1 to lead-min
                     when (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                       do (setf prev (logior prev
                                             (the (unsigned-byte 32)
                                                  (ash 1 (the (mod 32) (- 32 d)))))))
               (ecase lm-p
                 (0 ,(%emit-lead-swar-loop fn-name kind 0 t))
                 ,@(loop for p from 1 to 4
                         collect `(,p (if (zerop lm-rem)
                                          ,(%emit-lead-swar-loop fn-name kind p t)
                                          ,(%emit-lead-swar-loop fn-name kind p nil))))
                 (5 ,(%emit-lead-swar-loop fn-name kind 5 t))))
             (progn
               (setf run-len 0)
               (loop for d of-type fixnum from 1 to lead-min
                     while (in-lead-p (sb-sys:sap-ref-8 sap (- start d)))
                     do (incf run-len))
               (loop while (<= (+ i 32) end)
                     do (let ((cs 0))
                          (declare (type (unsigned-byte 32) cs))
                          (let ((v (sb-sys:sap-ref-64 sap i)))
                            (declare (type (unsigned-byte 64) v))
                            (setf cs (pack8 ,(%lead-cs-mask-expr :swar kind))))
                          (let ((v (sb-sys:sap-ref-64 sap (+ i 8))))
                            (declare (type (unsigned-byte 64) v))
                            (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 8))))
                          (let ((v (sb-sys:sap-ref-64 sap (+ i 16))))
                            (declare (type (unsigned-byte 64) v))
                            (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 16))))
                          (let ((v (sb-sys:sap-ref-64 sap (+ i 24))))
                            (declare (type (unsigned-byte 64) v))
                            (setf cs (logior cs (ash (pack8 ,(%lead-cs-mask-expr :swar kind)) 24))))
                          (let ((inv (logxor cs #xffffffff)))
                            (declare (type (unsigned-byte 32) inv))
                            (when (plusp run-len)
                              (let* ((lead-run (if (zerop inv) 32 (the (mod 32) (ftzcnt inv))))
                                     (lo-j (the fixnum (- lead-min run-len))))
                                (declare (type fixnum lead-run lo-j))
                                (when (and (<= lo-j 31) (<= lo-j lead-run))
                                  (let* ((hi-j (the fixnum (min 31 lead-run)))
                                         (hi-mask (if (= hi-j 31)
                                                      #xffffffff
                                                      (1- (the (unsigned-byte 32)
                                                               (ash 1 (the (integer 1 32) (1+ hi-j)))))))
                                         (lo-mask (if (<= lo-j 0)
                                                      0
                                                      (1- (the (unsigned-byte 32)
                                                               (ash 1 (the (mod 32) lo-j))))))
                                         (cross-r (logandc2 hi-mask lo-mask))
                                         (x32 0))
                                    (declare (type fixnum hi-j)
                                             (type (unsigned-byte 32) hi-mask lo-mask cross-r x32))
                                    (setf x32 (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap i) fold-v) target)))
                                    (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 8)) fold-v) target)) 8)))
                                    (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 16)) fold-v) target)) 16)))
                                    (setf x32 (logior x32 (ash (pack8 (%mask-8=/tier :swar (logior (sb-sys:sap-ref-64 sap (+ i 24)) fold-v) target)) 24)))
                                    (let ((cands (logand x32 cross-r)))
                                      (declare (type (unsigned-byte 32) cands))
                                      (when (plusp cands)
                                        (return-from ,fn-name (the fixnum (+ i (the (mod 32) (ftzcnt cands)))))))))))
                            (setf run-len (if (zerop inv)
                                              (the fixnum (+ run-len 32))
                                              (the fixnum (- 32 (integer-length inv)))))))
                        (incf i 32)))))))

  (defun %lead-swar-byte-fallback (fn-name)
    "SWAR byte-search + 8-byte cached-table verification with overlap watermark
for arbitrary :pos-lut sets."
    `(let ((target (%broadcast-8/tier :swar byte))
           (fold-v (%broadcast-8/tier :swar fold-bit))
           (cs-tbl (when (and cr (eq (cr-kind cr) :pos-lut))
                     (%ascii-lut-u8-table
                      (the (simple-array (unsigned-byte 8) (128)) (cr-lut-wide cr))
                      nil)))
           (ok-lo 0)
           (ok-hi 0))
       (declare (type (unsigned-byte 64) target fold-v)
                (type (or null (simple-array (unsigned-byte 8) (256))) cs-tbl)
                (type fixnum ok-lo ok-hi))
       (loop while (<= (+ i 8) end)
             do (let ((mask (%mask-8=/tier :swar
                                           (logior (sb-sys:sap-ref-64 sap i) fold-v)
                                           target))
                      (next-i (+ i 8)))
                  (declare (type (unsigned-byte 64) mask)
                           (type fixnum next-i))
                  (loop while (plusp mask)
                        do (let* ((bit (the (mod 64) (ftzcnt mask)))
                                  (lane (ash bit -3))
                                  (index (+ i lane))
                                  (lo-need (the fixnum (- index lead-min)))
                                  (lo-chk (if (and (<= ok-lo lo-need) (< lo-need ok-hi))
                                              ok-hi
                                              lo-need))
                                  (fail-k (if (>= lo-chk index)
                                              -1
                                              (if cs-tbl
                                                  (%swar-verify-cs-tbl sap lo-chk index cs-tbl)
                                                  (loop for k of-type fixnum from (1- index) downto lo-chk
                                                        unless (in-lead-p (sb-sys:sap-ref-8 sap k))
                                                          return k
                                                        finally (return -1))))))
                             (declare (type (mod 64) bit)
                                      (type (integer 0 7) lane)
                                      (type fixnum index lo-need lo-chk fail-k))
                             (when (< fail-k 0)
                               (return-from ,fn-name index))
                             (setf ok-lo (the fixnum (1+ fail-k))
                                   ok-hi index)
                             (let* ((next-min (+ fail-k 1 lead-min))
                                    (next-lane (- next-min i)))
                               (declare (type fixnum next-min next-lane))
                               (cond
                                 ((>= next-lane 8)
                                  (when (> next-min next-i)
                                    (setf next-i next-min))
                                  (return))
                                 (t
                                  (setf mask
                                        (logandc2
                                         mask
                                         (1- (the (unsigned-byte 64)
                                                  (ash 1 (the (integer 8 56)
                                                              (ash next-lane 3))))))))))))
                  (setf i next-i)))))

  (defun %lead-tier-vector-dispatch (tier fn-name)
    (ecase tier
      (:avx512
       `(when (and cr (>= (- end start) 64))
          (ecase (cr-kind cr)
            (:range   ,(%lead-bitpar-avx512 fn-name :range))
            (:range2  ,(%lead-bitpar-avx512 fn-name :range2))
            (:pos-lut ,(%lead-bitpar-avx512 fn-name :pos-lut)))))
      (:avx2
       `(when (and cr (>= (- end start) 32))
          (ecase (cr-kind cr)
            (:range   ,(%lead-bitpar-avx2 fn-name :range))
            (:range2  ,(%lead-bitpar-avx2 fn-name :range2))
            (:pos-lut ,(%lead-bitpar-avx2 fn-name :pos-lut)))))
      (:swar
       `(cond
          ((and cr (>= (- end start) 32) (eq (cr-kind cr) :range))
           ,(%lead-bitpar-swar fn-name :range))
          ((and cr (>= (- end start) 32) (eq (cr-kind cr) :range2))
           ,(%lead-bitpar-swar fn-name :range2))
          ((and cr (>= (- end start) 32) (eq (cr-swar-syntax cr) :word))
           ,(%lead-bitpar-swar fn-name :word))
          ((and cr (>= (- end start) 32) (eq (cr-swar-syntax cr) :space))
           ,(%lead-bitpar-swar fn-name :space))
          ((>= (- end start) 8)
           ,(%lead-swar-byte-fallback fn-name))))
      (:scalar nil))))

(defmacro %define-lead-byte-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-find-lead-byte-sap-forward tier)
             collect
             `(progn
                (declaim (ftype (function (sb-sys:system-area-pointer
                                           fixnum fixnum (unsigned-byte 8)
                                           t fixnum re-prefilter)
                                          (values fixnum &optional))
                                ,fn-name))
                (defun ,fn-name (sap start end byte case-fold lead-min pf)
                  (declare (type sb-sys:system-area-pointer sap)
                           (type fixnum start end lead-min)
                           (type (unsigned-byte 8) byte)
                           (type re-prefilter pf)
                           (optimize (speed 3) (safety 0) (debug 0)))
                  (when (>= start end)
                    (return-from ,fn-name -1))
                  (let* ((lo (pf-lead-lo pf))
                         (hi (pf-lead-hi pf))
                         (lo-xor-hi (logxor lo hi))
                         (cr (pf-lead-cr pf))
                         (fold-bit (if (and case-fold (<= 97 byte 122)) 32 0))
                         (run-len -1)
                         (i start))
                    (declare (type (unsigned-byte 64) lo hi lo-xor-hi)
                             (type (or null charset-run) cr)
                             (type (unsigned-byte 8) fold-bit)
                             (type fixnum run-len i)
                             (ignorable cr run-len))
                    (flet ((in-lead-p (b)
                             (declare (type (unsigned-byte 8) b))
                             (and (< b 128)
                                  (let* ((sel (ldb (byte 64 0)
                                                   (- (the (integer 0 1) (ash b -6)))))
                                         (word (logxor lo (logand lo-xor-hi sel))))
                                    (declare (type (unsigned-byte 64) sel word))
                                    (logbitp (logand b 63) word)))))
                      (declare (inline in-lead-p))
                      (flet ((verify-lead (index)
                               (declare (type fixnum index))
                               (loop for k of-type fixnum from (1- index)
                                       downto (the fixnum (- index lead-min))
                                     unless (in-lead-p (sb-sys:sap-ref-8 sap k))
                                       return k
                                     finally (return -1))))
                        (declare (inline verify-lead)
                                 (ignorable #'verify-lead))
                        ,(%lead-tier-vector-dispatch tier fn-name)
                        ;; Scalar tail: reuse RUN-LEN when set by a vector pass,
                        ;; else use skip-ahead verification for fast :scalar.
                        (if (>= run-len 0)
                            (loop while (< i end)
                                  do (let ((b (sb-sys:sap-ref-8 sap i)))
                                       (declare (type (unsigned-byte 8) b))
                                       (when (and (= (logior b fold-bit) byte)
                                                  (>= run-len lead-min))
                                         (return-from ,fn-name i))
                                       (if (in-lead-p b)
                                           (incf run-len)
                                           (setf run-len 0)))
                                     (incf i))
                            (loop while (< i end)
                                  do (if (= (logior (sb-sys:sap-ref-8 sap i) fold-bit) byte)
                                         (let ((fail-k (verify-lead i)))
                                           (declare (type fixnum fail-k))
                                           (when (< fail-k 0)
                                             (return-from ,fn-name i))
                                           (setf i (+ fail-k 1 lead-min)))
                                         (incf i))))
                        -1))))))))

(%define-lead-byte-tiers)

(define-tiered-dispatch simd-find-lead-byte-sap-forward
    (sap start end byte case-fold lead-min pf)
  :doc "Return the first offset LPOS in SAP[START..END) holding BYTE (folded if
CASE-FOLD) preceded by at least LEAD-MIN bytes from PF's leading ASCII set, or
-1.  Caller must ensure START >= LEAD-MIN."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end lead-min)
                          (type (unsigned-byte 8) byte)
                          (type re-prefilter pf))))

(defun %candidate-lead-forward (pf sap low high stop)
  "The next start of a run of a set before a string, or -1, going forward.
The string is looked for, and the run is followed back from it."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (optimize (speed 3) (safety 0)))
  (let* ((lit (the ub8-vector (pf-lit pf)))
         (lead-min (pf-lead-min pf))
         (lead-max (pf-lead-max pf))
         (lit-end (- (+ stop 1) (length lit))))
    (declare (type fixnum lead-min lead-max lit-end))
    (when (and (>= lead-max 0) (< lead-max (- lit-end high 1)))
      (setf lit-end (+ high lead-max 1)))
    (when (and (= (length lit) 1) (plusp lead-min))
      (let ((scan (+ low lead-min)))
        (declare (type fixnum scan))
        (when (>= scan lit-end)
          (return-from %candidate-lead-forward -1))
        (let ((lpos (simd-find-lead-byte-sap-forward
                     sap scan lit-end (aref lit 0) (pf-case-fold pf)
                     lead-min pf)))
          (declare (type fixnum lpos))
          (when (< lpos 0)
            (return-from %candidate-lead-forward -1))
          (let* ((floor (if (>= lead-max 0)
                            (max low (- lpos lead-max))
                            low))
                 (start (%lead-run-start pf sap (- lpos lead-min) floor)))
            (declare (type fixnum floor start))
            (return-from %candidate-lead-forward
              (if (> start high) -1 start))))))
    (loop with scan of-type fixnum = (+ low lead-min)
          for lpos of-type fixnum
            = (if (< scan lit-end)
                  (%lead-literal-forward pf sap scan lit-end)
                  -1)
          do (when (< lpos 0)
               (return -1))
             (let* ((floor (if (>= lead-max 0)
                               (max low (- lpos lead-max))
                               low))
                    (start (%lead-run-start pf sap lpos floor)))
               (declare (type fixnum floor start))
               (when (> start high)
                 (return -1))
               (when (>= (- lpos start) lead-min)
                 (return start))
               (setf scan (+ start lead-min))))))

(defun %candidate-lead-backward (pf sap low high stop)
  "The next start of a run of a set before a string, or -1, going backward."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (optimize (speed 3) (safety 0)))
  (let* ((lead-min (pf-lead-min pf))
         (lead-max (pf-lead-max pf))
         (lit-end (- (+ stop 1) (length (the ub8-vector (pf-lit pf))))))
    (declare (type fixnum lead-min lead-max lit-end))
    (when (and (>= lead-max 0) (< lead-max (- lit-end high 1)))
      (setf lit-end (+ high lead-max 1)))
    (loop with lit-floor of-type fixnum = (+ low lead-min)
          for lpos of-type fixnum
            = (if (> lit-end lit-floor)
                  (%lead-literal-backward pf sap lit-floor lit-end)
                  -1)
          do (when (< lpos 0)
               (return -1))
             ;; The last start in [LOW, HIGH] that can reach LPOS.
             (let* ((start (min high (- lpos lead-min)))
                    (run-start (%lead-run-start pf sap lpos start)))
               (declare (type fixnum start run-start))
               (when (and (>= start low) (= run-start start))
                 (return start))
               (setf lit-end run-start)))))

(defun %candidate-teddy (pf sap low high stop forward)
  "The next place of one of many strings, or -1."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (optimize (speed 3) (safety 0)))
  (let ((literals (the simple-vector (pf-lit pf)))
        (min-len (pf-teddy-min-len pf)))
    (if forward
        (let ((teddy-stop (min stop (+ high min-len))))
          (declare (type fixnum teddy-stop))
          (simd-find-teddy-sap-forward
           sap low teddy-stop literals
           (pf-teddy-wide0 pf) (pf-teddy-wide1 pf)
           min-len (pf-case-fold pf)
           (pf-teddy-wide2 pf) (pf-teddy-by-first pf)))
        (simd-find-teddy-sap-backward
         sap low (1+ (min high (- stop min-len)))
         literals stop (pf-case-fold pf)
         (pf-teddy-by-first pf)
         (pf-teddy-wide0 pf) (pf-teddy-wide1 pf) min-len
         (pf-teddy-wide2 pf)))))

(declaim (ftype (function (compiled-regexp sb-sys:system-area-pointer
                           fixnum fixnum fixnum fixnum fixnum)
                          (values fixnum &optional))
                prefilter-candidate-sap))
(defun prefilter-candidate-sap (regexp sap from limit beg end stop)
  "Return the next candidate start position in SAP for REGEXP, or -1."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from limit beg end stop)
           (optimize (speed 3) (safety 0)))
  (let* ((pf (re-prefilter regexp))
         (kind (pf-kind pf))
         (forward (<= from limit))
         (low (min from limit))
         (high (max from limit)))
    (declare (type fixnum low high))
    (case kind
      (:none from)
      (:bol (%candidate-bol regexp sap from limit beg end forward))
      (:literal (%candidate-literal pf sap low high stop forward))
      (:lead-cs-literal
       (if forward
           (%candidate-lead-forward pf sap low high stop)
           (%candidate-lead-backward pf sap low high stop)))
      (:teddy (%candidate-teddy pf sap low high stop forward))
      (t
       (let ((to (min (1+ high) stop)))
         (run-sap-byte-prefilter
          kind (if (eq kind :ascii-lut) (pf-lut-wide pf) (pf-lit pf))
          sap low to forward))))))

;; The vector part of the transliteration is written by the function below,
;; when it is compiled.  PACKAGE-NAME is the package of the vectors, which is
;; there only if the build has them.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %translit-vectors (package-name width)
    "The code that transliterates the vectors of WIDTH bytes of SRC-SAP from I
on, or nil if there is no such package."
    (declare (type string package-name)
             (type (integer 1 64) width))
    (let ((package (find-package package-name)))
      (when package
        (flet ((operation (suffix)
                 (find-symbol (format nil "U8.~D~A" width suffix) package)))
          (let ((broadcast (operation "-BROADCAST"))
                (sap-ref (operation "-SAP-REF"))
                (in-span (operation "<="))
                (subtract (operation "-"))
                (add (operation "+"))
                (select (operation "-IF")))
            `(when (>= (- end start) ,width)
               (loop with lo-v = (,broadcast lo)
                     with span-v = (,broadcast span)
                     with delta-v = (,broadcast delta)
                     while (<= (+ i ,width) end)
                     do (let* ((v (,sap-ref src-sap i))
                               (m (,in-span (,subtract v lo-v) span-v)))
                          (setf (,sap-ref dst-sap j)
                                (,select m (,add v delta-v) v)))
                        (incf i ,width)
                        (incf j ,width))))))))

  (defun %translit-swar ()
    "The code that transliterates 8-byte SWAR words for ASCII ranges (lo + span <= 127)."
    `(when (and (>= (- end start) 8)
                (<= (+ (the fixnum lo) (the fixnum span)) 127))
       (loop with lo-v of-type (unsigned-byte 64) = (%broadcast-8/tier :swar lo)
             with span-v of-type (unsigned-byte 64) = (%broadcast-8/tier :swar span)
             with delta-v of-type (unsigned-byte 64) = (%broadcast-8/tier :swar delta)
             while (<= (+ i 8) end)
             do (let* ((v (sb-sys:sap-ref-64 src-sap i))
                       (msb (%mask-range-8/tier :swar v lo-v span-v 0))
                       (full-m (%swar-msb-to-full-mask msb)))
                  (declare (type (unsigned-byte 64) v msb full-m))
                  (setf (sb-sys:sap-ref-64 dst-sap j)
                        (%swar-add-u8 v (logand delta-v full-m))))
                (incf i 8)
                (incf j 8)))))

(defmacro %define-translit-range-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-translit-range-sap tier)
             collect
             `(defun ,fn-name (src-sap dst-sap start end lo span delta)
                (declare (type sb-sys:system-area-pointer src-sap dst-sap)
                         (type fixnum start end)
                         (type (unsigned-byte 8) lo span delta)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (let ((i start)
                      (j 0))
                  (declare (type fixnum i j))
                  ,(ecase tier
                     (:avx512 (%translit-vectors "SB-SIMD-AVX512BW" 64))
                     (:avx2   (%translit-vectors "SB-SIMD-AVX2" 32))
                     (:swar   (%translit-swar))
                     (:scalar nil))
                  (loop while (< i end)
                        do (let ((b (sb-sys:sap-ref-8 src-sap i)))
                             (setf (sb-sys:sap-ref-8 dst-sap j)
                                   (if (<= (logand (- b lo) #xff) span)
                                       (logand (+ b delta) #xff)
                                       b)))
                           (incf i)
                           (incf j))
                  (the fixnum (- end start)))))))

(%define-translit-range-tiers)

(define-tiered-dispatch simd-translit-range-sap (src-sap dst-sap start end lo span delta)
  :doc "Transliterate SRC-SAP[START..END) into DST-SAP[0..END-START), adding DELTA
(mod 256) to bytes B where (B - LO) mod 256 <= SPAN."
  :declarations ((declare (type sb-sys:system-area-pointer src-sap dst-sap)
                          (type fixnum start end)
                          (type (unsigned-byte 8) lo span delta))))

(defmacro %cr-scalar-match-p (kind b lo0 hi0 lo1 hi1 b0 b1 delim wide)
  (ecase kind
    (:range      `(<= ,lo0 ,b ,hi0))
    (:range2     `(or (<= ,lo0 ,b ,hi0) (<= ,lo1 ,b ,hi1)))
    (:pos-lut    `(logtest (aref ,wide (logand ,b 15))
                           (aref ,wide (+ 64 (logand (ash ,b -4) 15)))))
    (:neg-bytes2 `(and (/= ,b ,b0) (/= ,b ,b1)))
    (:neg-range  `(and (/= ,b ,delim) (not (<= ,lo0 ,b ,hi0))))
    (:neg-lut    `(not (logtest (aref ,wide (logand ,b 15))
                                (aref ,wide (+ 64 (logand (ash ,b -4) 15))))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %cr-scan-bindings (tier kind)
    "The vectors that the scanner of KIND needs, as bindings of a LET*."
    (let ((ranges (member kind '(:range :range2 :neg-range)))
          (lut (member kind '(:pos-lut :neg-lut))))
      `(,@(when ranges
            `((lo0-v (%broadcast-8/tier ,tier lo0))
              (span0-v (%broadcast-8/tier ,tier span0))
              (zero-v (%broadcast-8/tier ,tier 0))))
        ,@(when (eq kind :range2)
            `((lo1-v (%broadcast-8/tier ,tier lo1))
              (span1-v (%broadcast-8/tier ,tier span1))))
        ,@(when (eq kind :neg-bytes2)
            `((t0 (%broadcast-8/tier ,tier b0))
              (t1 (%broadcast-8/tier ,tier b1))))
        ,@(when (eq kind :neg-range)
            `((delim-v (%broadcast-8/tier ,tier delim))))
        ,@(when lut
            `((tables (sb-sys:vector-sap
                       (the (simple-array (unsigned-byte 8) (128)) wide)))
              (low (%load-8/tier ,tier tables 0))
              (high (%load-8/tier ,tier tables 64))
              (nibble (%broadcast-8/tier ,tier 15)))))))

  (defun %cr-scan-hit-mask (tier kind invert-p pos-form)
    "The mask of the vector at POS-FORM, with a bit for each byte that the
scanner is looking for.  With INVERT-P that is a byte that is not in the set."
    (let ((raw `(%cr-match-mask/tier ,tier ,kind (%load-8/tier ,tier sap ,pos-form)
                                     lo0-v span0-v lo1-v span1-v
                                     t0 t1 delim-v low high nibble zero-v)))
      (if invert-p `(logxor ,raw ,(tier-all-lanes-mask tier)) raw)))

  (defun %cr-scan-vectors (fn-name tier kind invert-p not-found-expr width)
    "The code that looks at the vectors of WIDTH bytes from START, and the
last one, which overlaps the one before.  It returns from FN-NAME."
    (declare (type (integer 1 64) width))
    (let ((shift (tier-lane-shift tier)))
      `(when (>= (- end start) ,width)
         (,@(if (member kind '(:pos-lut :neg-lut))
                '(sb-sys:with-pinned-objects (wide))
                '(progn))
          (let* ,(%cr-scan-bindings tier kind)
            ,@(when (member kind '(:range :range2 :neg-range))
                '((declare (ignorable zero-v))))
            (loop while (<= (+ i ,width) end)
                  do (let ((mask ,(%cr-scan-hit-mask tier kind invert-p 'i)))
                       (declare (type (unsigned-byte 64) mask))
                       (when (plusp mask)
                         (return-from ,fn-name
                           (+ i (ash (the (mod 64) (ftzcnt mask)) ,(- shift))))))
                     (incf i ,width))
            (when (< i end)
              (let* ((tail-i (- end ,width))
                     (skip (- i tail-i))
                     (mask (ash (the (unsigned-byte 64)
                                     ,(%cr-scan-hit-mask tier kind invert-p
                                                         'tail-i))
                                (- (ash skip ,shift)))))
                (declare (type fixnum tail-i skip)
                         (type (unsigned-byte 64) mask))
                (when (plusp mask)
                  (return-from ,fn-name
                    (+ i (ash (the (mod 64) (ftzcnt mask)) ,(- shift)))))))
            (return-from ,fn-name ,not-found-expr))))))

  (defun %cr-scan-scalar (fn-name kind invert-p)
    "The code that looks at the bytes that are left, one at a time."
    (let ((in-set `(%cr-scalar-match-p
                    ,kind b lo0 hi0 lo1 hi1 b0 b1 delim
                    (the (simple-array (unsigned-byte 8) (128)) wide))))
      `(loop while (< i end)
             for b of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap i)
             do (when ,(if invert-p `(not ,in-set) in-set)
                  (return-from ,fn-name i))
                (incf i))))

  (defun %cr-scan-swar-syntax-mode (fn-name syntax-mode invert-p not-found-expr)
    `(when (>= (- end start) 8)
       (let ((delim-v (%broadcast-8/tier :swar delim)))
         (declare (type (unsigned-byte 64) delim-v))
         (loop while (<= (+ i 8) end)
               do (let* ((raw (%swar-utf8-syntax-ascii-mask
                               ,syntax-mode (sb-sys:sap-ref-64 sap i) delim-v))
                         (mask ,(if invert-p
                                    `(logxor raw #x8080808080808080)
                                    'raw)))
                    (declare (type (unsigned-byte 64) raw mask))
                    (when (plusp mask)
                      (return-from ,fn-name
                        (+ i (ash (the (mod 64) (ftzcnt mask)) -3)))))
                  (incf i 8))
         (when (< i end)
           (let* ((tail-i (- end 8))
                  (skip (- i tail-i))
                  (raw (%swar-utf8-syntax-ascii-mask
                        ,syntax-mode (sb-sys:sap-ref-64 sap tail-i) delim-v))
                  (mask (ash (the (unsigned-byte 64)
                                  ,(if invert-p
                                       `(logxor raw #x8080808080808080)
                                       'raw))
                             (- (ash skip 3)))))
             (declare (type fixnum tail-i skip)
                      (type (unsigned-byte 64) raw mask))
             (when (plusp mask)
               (return-from ,fn-name
                 (+ i (ash (the (mod 64) (ftzcnt mask)) -3))))))
         (return-from ,fn-name ,not-found-expr))))

  (defun %cr-scan-swar-syntax (fn-name kind invert-p not-found-expr)
    `(case (cr-swar-syntax cr)
       ,@(if (eq kind :pos-lut)
             `((:word  ,(%cr-scan-swar-syntax-mode fn-name :word invert-p not-found-expr))
               (:space ,(%cr-scan-swar-syntax-mode fn-name :space invert-p not-found-expr)))
             `((:not-word  ,(%cr-scan-swar-syntax-mode fn-name :not-word invert-p not-found-expr))
               (:not-space ,(%cr-scan-swar-syntax-mode fn-name :not-space invert-p not-found-expr))))))

  (defun %gen-cr-scan-form (fn-name tier kind invert-p not-found-expr width)
    "The body of a scanner of KIND, which returns from FN-NAME the first byte
that is in the set, or with INVERT-P the first that is not."
    (declare (type (integer 0 64) width))
    (let ((swar-lut-p (and (eq tier :swar) (member kind '(:pos-lut :neg-lut)))))
      `(let ((i start))
         (declare (type fixnum i))
         ,@(cond
             (swar-lut-p
              (list (%cr-scan-swar-syntax fn-name kind invert-p not-found-expr)))
             ((plusp width)
              (list (%cr-scan-vectors fn-name tier kind invert-p
                                      not-found-expr width))))
         ,(%cr-scan-scalar fn-name kind invert-p)
         ,not-found-expr))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %cr-kind-dispatch (kinds body-function)
    "The code that takes the fields of the charset run CR, and goes to the code
for its kind.  BODY-FUNCTION gives the code for each of KINDS."
    (declare (type function body-function))
    `(let* ((lo0 (cr-lo0 cr))
            (span0 (cr-span0 cr))
            (hi0 (+ lo0 span0))
            (lo1 (cr-lo1 cr))
            (span1 (cr-span1 cr))
            (hi1 (+ lo1 span1))
            (b0 (cr-b0 cr))
            (b1 (cr-b1 cr))
            (delim (cr-delim cr))
            (wide (cr-lut-wide cr)))
       (declare (type (unsigned-byte 8) lo0 span0 lo1 span1 b0 b1 delim)
                (type fixnum hi0 hi1)
                (ignorable lo0 span0 hi0 lo1 span1 hi1 b0 b1 delim wide))
       (ecase (cr-kind cr)
         ,@(loop for kind in kinds
                 collect `(,kind ,(funcall body-function kind)))))))

(defmacro %define-cr-scanner (name invert-p not-found-expr)
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for width = (tier-width tier)
             for fn-name = (%tier-fn-name name tier)
             collect
             `(progn
                (declaim (ftype (function (sb-sys:system-area-pointer fixnum fixnum
                                           charset-run)
                                          (values fixnum &optional))
                                ,fn-name))
                (defun ,fn-name (sap start end cr)
                  (declare (type sb-sys:system-area-pointer sap)
                           (type fixnum start end)
                           (type charset-run cr)
                           (optimize (speed 3) (safety 0) (debug 0)))
                  (when (>= start end)
                    (return-from ,fn-name ,not-found-expr))
                  ,(%cr-kind-dispatch
                    '(:range :range2 :pos-lut :neg-bytes2 :neg-range :neg-lut)
                    (lambda (kind)
                      (%gen-cr-scan-form fn-name tier kind invert-p
                                         not-found-expr width))))))
     (define-tiered-dispatch ,name (sap start end cr)
       :declarations ((declare (type sb-sys:system-area-pointer sap)
                               (type fixnum start end)
                               (type charset-run cr))))))

(%define-cr-scanner simd-find-charset-run-start-sap nil -1)
(%define-cr-scanner simd-find-charset-run-end-sap t end)

;;; Runs of UTF-8 characters of a syntax class, or of a set of classes

(declaim (inline %utf8-run-code-p))
(defun %utf8-run-code-p (mode class-mask code)
  "True if the character CODE above 127 is in the set of the UTF-8 run MODE."
  (declare (type fixnum class-mask code))
  (ecase mode
    (:word (word-code-p code))
    (:not-word (not (word-code-p code)))
    (:space (space-code-p code))
    (:not-space (not (space-code-p code)))
    (:classes (charset-in-classes-p class-mask code))
    (:not-classes (not (charset-in-classes-p class-mask code)))))

;; The forms of the scanners are made by the functions below, when the
;; scanners are compiled.  INVERT-P is true for a scanner that looks for the
;; first character that is not in the set, and FN-NAME is the per-tier scanner.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %utf8-scan-until (fn-name invert-p stop)
    "The code that goes through the characters from I up to STOP, one at a
time, and returns the place of the first one that is in the set."
    `(loop while (< i ,stop)
           do (multiple-value-bind (hit next) (in-set-p i)
                (when ,(if invert-p '(not hit) 'hit)
                  (return-from ,fn-name i))
                (setf i next))))

  (defun %utf8-vector-hit (fn-name tier invert-p width wbits)
    "The code that returns the first place of a vector of ASCII bytes that
is in the set, if there is one, and else goes on to the next vector.  The mask
of the vector has WBITS bits."
    (declare (type (integer 1 64) width wbits))
    `(let ((m ,(if invert-p
                   `(logxor (%lut-mask/tier ,tier v low high nibble)
                            (ldb (byte ,wbits 0) -1))
                   `(%lut-mask/tier ,tier v low high nibble))))
       (declare (type (unsigned-byte ,wbits) m))
       (when (plusp m)
         (return-from ,fn-name (+ i (the (mod 64) (ftzcnt m)))))
       (incf i ,width)))

  (defun %utf8-vector-loop (fn-name tier invert-p width wbits)
    "The code that goes through the vectors of WIDTH bytes from I on.  A
vector with a byte that is not ASCII is done one character at a time."
    (declare (type (integer 1 64) width wbits))
    `(when (>= (- end start) ,width)
       (sb-sys:with-pinned-objects (wide)
         (let* ((tables (sb-sys:vector-sap wide))
                (low (%load-8/tier ,tier tables 0))
                (high (%load-8/tier ,tier tables 64))
                (nibble (%broadcast-8/tier ,tier 15)))
           (loop while (<= (+ i ,width) end)
                 do (let ((v (%load-8/tier ,tier sap i)))
                      (if (zerop (%nonascii-mask-8/tier ,tier v))
                          ,(%utf8-vector-hit fn-name tier invert-p width wbits)
                          (let ((block-end (+ i ,width)))
                            (declare (type fixnum block-end))
                            ,(%utf8-scan-until fn-name invert-p 'block-end)))))))))

  (defun %utf8-swar-mode-loop (fn-name syntax-mode invert-p)
    `(when (>= (- end start) 8)
       (let ((delim-v (%broadcast-8/tier :swar (cr-delim cr))))
         (declare (type (unsigned-byte 64) delim-v))
         (loop while (<= (+ i 8) end)
               do (let ((v (sb-sys:sap-ref-64 sap i)))
                    (declare (type (unsigned-byte 64) v))
                    (if (zerop (%nonascii-mask-8/tier :swar v))
                        (let* ((raw (%swar-utf8-syntax-ascii-mask ,syntax-mode v delim-v))
                               (m ,(if invert-p
                                       `(logxor raw #x8080808080808080)
                                       'raw)))
                          (declare (type (unsigned-byte 64) raw m))
                          (when (plusp m)
                            (return-from ,fn-name
                              (+ i (ash (the (mod 64) (ftzcnt m)) -3))))
                          (incf i 8))
                        (let ((block-end (+ i 8)))
                          (declare (type fixnum block-end))
                          ,(%utf8-scan-until fn-name invert-p 'block-end))))))))

  (defun %utf8-swar-loop (fn-name invert-p)
    `(case mode
       (:word      ,(%utf8-swar-mode-loop fn-name :word invert-p))
       (:not-word  ,(%utf8-swar-mode-loop fn-name :not-word invert-p))
       (:space     ,(%utf8-swar-mode-loop fn-name :space invert-p))
       (:not-space ,(%utf8-swar-mode-loop fn-name :not-space invert-p))))

  (defun %utf8-in-set-function ()
    "The function of the scanner that tells if the character at POS is in the
set, and where the next one is."
    '(in-set-p (pos)
      (declare (type fixnum pos))
      (let ((b (sb-sys:sap-ref-8 sap pos)))
        (declare (type (unsigned-byte 8) b))
        (if (< b 128)
            (values (if (< b 64)
                        (logbitp b ascii-lo)
                        (logbitp (- b 64) ascii-hi))
                    (1+ pos))
            (multiple-value-bind (code next)
                (utf8-decode-sap sap pos end)
              (declare (type fixnum code next))
              (values (and (/= next (1+ pos))
                           (%utf8-run-code-p mode class-mask code))
                      next)))))))

(defmacro %define-utf8-run-scanner (name invert-p not-found-expr)
  "Define NAME of SAP, START, END and a CHARSET-RUN with a UTF-8 syntax: the
first character from START that is in the set, or with INVERT-P the first
that is not.  NOT-FOUND-EXPR is what it returns if there is none.  A byte
that does not belong to a UTF-8 character is in no set."
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for width = (tier-width tier)
             for wbits = (tier-mask-bits tier)
             for fn-name = (%tier-fn-name name tier)
             collect
             `(progn
                (declaim (ftype (function (sb-sys:system-area-pointer fixnum fixnum
                                           charset-run)
                                          (values fixnum &optional))
                                ,fn-name))
                (defun ,fn-name (sap start end cr)
                  (declare (type sb-sys:system-area-pointer sap)
                           (type fixnum start end)
                           (type charset-run cr)
                           (optimize (speed 3) (safety 0) (debug 0)))
                  (let ((wide (cr-lut-wide cr))
                        (mode (cr-utf8-syntax cr))
                        (class-mask (cr-class-mask cr))
                        (ascii-lo (cr-ascii-lo cr))
                        (ascii-hi (cr-ascii-hi cr))
                        (i start))
                    (declare (type (simple-array (unsigned-byte 8) (128)) wide)
                             (type fixnum class-mask i)
                             (type (unsigned-byte 64) ascii-lo ascii-hi)
                             (ignorable wide))
                    (flet (,(%utf8-in-set-function))
                      (declare (inline in-set-p))
                      ,(ecase tier
                         ((:avx512 :avx2) (%utf8-vector-loop fn-name tier invert-p width wbits))
                         (:swar (%utf8-swar-loop fn-name invert-p))
                         (:scalar nil))
                      ,(%utf8-scan-until fn-name invert-p 'end)
                      ,not-found-expr)))))
     (define-tiered-dispatch ,name (sap start end cr)
       :declarations ((declare (type sb-sys:system-area-pointer sap)
                               (type fixnum start end)
                               (type charset-run cr))))))

(%define-utf8-run-scanner simd-find-utf8-run-start-sap nil -1)
(%define-utf8-run-scanner simd-find-utf8-run-end-sap t end)

;;; Counting the lines that match, a chunk at a time

;; The vector part of the count is written by the functions below, when the
;; count is compiled.  The masks of a vector have a bit for each DELIM in it,
;; and for each place that is BYTE.  A line ends with BYTE if the place before
;; its DELIM is BYTE, so the mask of BYTE is shifted by one lane.  PREV (or
;; PREV-BYTE on :SWAR) is the last lane of the vector before, shifted in.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %eol-tally (tier width offset)
    "The code that counts the vector of WIDTH bytes at I plus OFFSET."
    (declare (type (integer 1 64) width))
    (if (eq tier :swar)
        `(let* ((v (sb-sys:sap-ref-64 sap (+ i ,offset)))
                (nl (the (unsigned-byte 64) (%mask-8=/tier :swar v delim-v)))
                (hit (the (unsigned-byte 64)
                          (%mask-8=/tier :swar (logior v fold-v) target)))
                (shifted (logior (ldb (byte 64 0) (ash hit 8)) prev-byte)))
           (declare (type (unsigned-byte 64) v nl hit shifted))
           (incf all (fpopcount nl))
           (incf matched (fpopcount (logand nl shifted)))
           (setf prev-byte (ash hit -56)))
        `(let* ((v (%load-8/tier ,tier sap (+ i ,offset)))
                (nl (the (unsigned-byte ,width) (%mask-8=/tier ,tier v delim-v)))
                (hit (the (unsigned-byte ,width)
                          (%mask-8=/tier ,tier (%or-8/tier ,tier v fold-v) target))))
           (incf all (fpopcount nl))
           (incf matched
                 (fpopcount
                  (logand nl (logior (ldb (byte ,width 0) (ash hit 1))
                                     prev))))
           (setf prev (ash hit ,(- 1 width))))))

  (defun %count-eol-vectors-form (tier)
    (let ((width (tier-width tier)))
      (when (plusp width)
        `(let ((delim-v (%broadcast-8/tier ,tier delim))
               (target (%broadcast-8/tier ,tier byte))
               (fold-v (%broadcast-8/tier ,tier fold-bit))
               ,@(when (eq tier :swar) '((prev-byte 0))))
           ,@(when (eq tier :swar) '((declare (type (unsigned-byte 8) prev-byte))))
           (loop while (<= (+ i ,(* 4 width)) end)
                 do ,@(loop for k below 4
                            collect (%eol-tally tier width (* k width)))
                    (incf i ,(* 4 width)))
           (loop while (<= (+ i ,width) end)
                 do ,(%eol-tally tier width 0)
                    (incf i ,width))
           ,@(when (eq tier :swar) '((setf prev (ash prev-byte -7)))))))))

(defmacro %define-count-eol-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'simd-count-eol-byte-lines-sap tier)
             collect
             `(defun ,fn-name (sap start end byte fold delim)
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end)
                         (type (unsigned-byte 8) byte delim)
                         (optimize (speed 3) (safety 0) (debug 0)))
                (when (>= start end)
                  (return-from ,fn-name (values 0 0)))
                (let ((i start)
                      (matched 0)
                      (all 0)
                      ;; the last place was BYTE
                      (prev 0)
                      (fold-bit (if (and fold (<= 97 byte 122)) 32 0)))
                  (declare (type fixnum i matched all)
                           (type bit prev)
                           (type (unsigned-byte 8) fold-bit))
                  ,(%count-eol-vectors-form tier)
                  (loop while (< i end)
                        do (let ((b (sb-sys:sap-ref-8 sap i)))
                             (cond ((= b delim)
                                    (incf all)
                                    (incf matched prev)
                                    (setf prev 0))
                                   (t (setf prev (if (= (logior b fold-bit) byte) 1 0)))))
                           (incf i))
                  (if (= (sb-sys:sap-ref-8 sap (1- end)) delim)
                      (values matched all)
                      (values (+ matched prev) (1+ all))))))))

(%define-count-eol-tiers)

(define-tiered-dispatch simd-count-eol-byte-lines-sap (sap start end byte fold delim)
  :doc "Count the lines in SAP[START..END), which are ended by DELIM, and those that
end with BYTE.  FOLD is true if BYTE may be in the other case, and then BYTE is
a lowercase letter.  Return the ones that do and all."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end)
                          (type (unsigned-byte 8) byte delim))))

(defmacro %run-mask (raw before k wbits shift)
  "The places of RAW, a WBITS-bit mask, that end a run of K ones.  BEFORE is the
mask of the vector before."
  `(let ((run ,raw))
     (declare (type (unsigned-byte ,wbits) run))
     (loop for j of-type (integer 1 8) from 1 below ,k
           for bit-shift of-type (integer 1 63) = (ash j ,shift)
           do (setf run
                    (logand run
                            (logior (ldb (byte ,wbits 0) (ash ,raw bit-shift))
                                    (ash ,before (- bit-shift ,wbits))))))
     run))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %cr-count-bindings (tier kind)
    "The vectors that the counter of KIND needs, as bindings of a LET*."
    (let ((ranges (member kind '(:range :range2 :neg-range)))
          (lut (member kind '(:pos-lut :neg-lut))))
      `((delim-v (%broadcast-8/tier ,tier delim))
        ,@(when ranges
            `((lo0-v (%broadcast-8/tier ,tier lo0))
              (span0-v (%broadcast-8/tier ,tier span0))
              (zero-v (%broadcast-8/tier ,tier 0))))
        ,@(when (eq kind :range2)
            `((lo1-v (%broadcast-8/tier ,tier lo1))
              (span1-v (%broadcast-8/tier ,tier span1))))
        ,@(when (eq kind :neg-bytes2)
            `((t0 (%broadcast-8/tier ,tier b0))
              (t1 (%broadcast-8/tier ,tier b1))))
        ,@(when lut
            `((tables (sb-sys:vector-sap wide))
              (low (%load-8/tier ,tier tables 0))
              (high (%load-8/tier ,tier tables 64))
              (nibble (%broadcast-8/tier ,tier 15)))))))

  (defun %cr-count-vector-step (tier kind width runs)
    "The code that counts the vector of WIDTH bytes at I, and goes on.  A line
that has a byte of the set is carried to its DELIM by adding the places that
are not DELIM to the hits.  With RUNS the hits are the ends of the runs."
    (declare (type (integer 1 64) width))
    (let* ((wbits (tier-mask-bits tier))
           (shift (tier-lane-shift tier))
           (wmask (ldb (byte wbits 0) -1)))
      `(progn
         (let* ((v (%load-8/tier ,tier sap i))
                (nl (the (unsigned-byte ,wbits) (%mask-8=/tier ,tier v delim-v)))
                (raw (the (unsigned-byte ,wbits)
                          (%cr-match-mask/tier
                           ,tier ,kind v lo0-v span0-v lo1-v span1-v
                           t0 t1 delim-v low high nibble zero-v)))
                (hit ,(let ((h (if runs
                                   `(%run-mask raw raw-before min-run ,wbits ,shift)
                                   'raw)))
                        (if (eq tier :swar)
                            `(logandc2 ,h nl)
                            h)))
                ;; A carry runs from each hit up the bytes that
                ;; are not newlines, and ends in the newline.
                (quiet (logxor nl ,wmask))
                (first (logand ,wmask (+ quiet hit)))
                (sum (logand ,wmask (+ first carry))))
           (declare (type (unsigned-byte ,wbits) nl raw hit quiet first sum))
           (incf all (fpopcount nl))
           (incf matched (fpopcount (logand nl sum)))
           (setf carry (if (or (< first quiet) (< sum first))
                           1
                           0))
           ,@(when runs '((setf raw-before raw))))
         (incf i ,width))))

  (defun %cr-count-vectors (tier kind width runs)
    "The code that counts the lines in whole vectors from I on."
    (declare (type (integer 1 64) width))
    `(,@(if (member kind '(:pos-lut :neg-lut))
            '(sb-sys:with-pinned-objects (wide))
            '(progn))
      (let* ,(%cr-count-bindings tier kind)
        ,@(when (member kind '(:range :range2 :neg-range))
            '((declare (ignorable zero-v))))
        (loop while (<= (+ i ,width) end)
              do ,@(rest (%cr-count-vector-step tier kind width runs))))))

  (defun %cr-count-open-run (tier width)
    "The code that sets RUN to the length of the run at the end of the last
vector, which goes on into the bytes that are left."
    (declare (type (integer 1 64) width))
    (let ((all-lanes (tier-all-lanes-mask tier))
          (shift (tier-lane-shift tier)))
      `(let ((open (logxor raw-before ,all-lanes)))
         (setf run (if (zerop open)
                       ,width
                       (- ,width (ash (integer-length open) ,(- shift))))))))

  (defun %cr-count-scalar (kind runs)
    "The code that counts the lines in the bytes that are left, one at a
time."
    `(loop while (< i end)
           do (let ((b (sb-sys:sap-ref-8 sap i)))
                (cond ((= b delim)
                       (incf all)
                       (incf matched carry)
                       (setf carry 0 ,@(when runs '(run 0))))
                      ((%cr-scalar-match-p
                        ,kind b lo0 hi0 lo1 hi1 b0 b1 delim
                        (the (simple-array (unsigned-byte 8) (128)) wide))
                       ,@(if runs
                             '((incf run)
                               (when (>= run min-run)
                                 (setf carry 1)))
                             '((setf carry 1))))
                      ,@(when runs '((t (setf run 0))))))
              (incf i)))

  (defun %cr-count-swar-syntax-mode (syntax-mode runs)
    `(let ((delim-v (%broadcast-8/tier :swar delim)))
       (declare (type (unsigned-byte 64) delim-v))
       (loop while (<= (+ i 8) end)
             do (let* ((v (sb-sys:sap-ref-64 sap i))
                       (nl (%mask-8=/tier :swar v delim-v))
                       (raw (%swar-utf8-syntax-ascii-mask ,syntax-mode v delim-v))
                       (hit (logandc2 ,(if runs
                                           '(%run-mask raw raw-before min-run 64 3)
                                           'raw)
                                      nl))
                       (quiet (logxor nl #xFFFFFFFFFFFFFFFF))
                       (first (logand #xFFFFFFFFFFFFFFFF (+ quiet hit)))
                       (sum (logand #xFFFFFFFFFFFFFFFF (+ first carry))))
                  (declare (type (unsigned-byte 64) v nl raw hit quiet first sum))
                  (incf all (fpopcount nl))
                  (incf matched (fpopcount (logand nl sum)))
                  (setf carry (if (or (< first quiet) (< sum first)) 1 0))
                  ,@(when runs '((setf raw-before raw))))
                (incf i 8))
       ,@(when runs (list (%cr-count-open-run :swar 8)))))

  (defun %cr-count-swar-syntax (kind runs)
    `(case (cr-swar-syntax cr)
       ,@(if (eq kind :pos-lut)
             `((:word  ,(%cr-count-swar-syntax-mode :word runs))
               (:space ,(%cr-count-swar-syntax-mode :space runs)))
             `((:not-word  ,(%cr-count-swar-syntax-mode :not-word runs))
               (:not-space ,(%cr-count-swar-syntax-mode :not-space runs))))))

  (defun %gen-cr-count-form (tier kind width &optional runs)
    "The body of a counter of the lines that have a byte of a CHARSET-RUN of
KIND."
    (declare (type (integer 0 64) width))
    (let ((swar-lut-p (and (eq tier :swar) (member kind '(:pos-lut :neg-lut)))))
      `(let ((i start)
             (matched 0)
             (all 0)
             ;; the line so far has had a byte of the run
             (carry 0)
             ,@(when runs '((raw-before 0) (run 0))))
         (declare (type fixnum i matched all)
                  (type bit carry)
                  ,@(when runs '((type (unsigned-byte 64) raw-before)
                                 (type fixnum run))))
         ,@(cond
             (swar-lut-p
              (list (%cr-count-swar-syntax kind runs)))
             ((plusp width)
              (append (list (%cr-count-vectors tier kind width runs))
                      (when runs
                        (list (%cr-count-open-run tier width))))))
         ,(%cr-count-scalar kind runs)
         (if (= (sb-sys:sap-ref-8 sap (1- end)) delim)
             (values matched all)
             (values (+ matched carry) (1+ all)))))))

(defmacro %define-charset-counter (name runs documentation)
  "Define NAME, a counter of the lines of CHARSET-RUN CR that RUNS says: with a
run of MIN-RUN bytes of it if true, else with one."
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for width = (tier-width tier)
             for fn-name = (%tier-fn-name name tier)
             collect
             `(defun ,fn-name (sap start end cr ,@(when runs '(min-run)))
                (declare (type sb-sys:system-area-pointer sap)
                         (type fixnum start end)
                         (type charset-run cr)
                         ,@(when runs '((type (integer 2 8) min-run)))
                         (optimize (speed 3) (safety 0) (debug 0)))
                (when (>= start end)
                  (return-from ,fn-name (values 0 0)))
                ,(%cr-kind-dispatch
                  (if runs
                      '(:range :range2 :pos-lut)
                      '(:range :range2 :pos-lut :neg-bytes2 :neg-range :neg-lut))
                  (lambda (kind)
                    (%gen-cr-count-form tier kind width runs)))))
     (define-tiered-dispatch ,name (sap start end cr ,@(when runs '(min-run)))
       :doc ,documentation
       :declarations ((declare (type sb-sys:system-area-pointer sap)
                               (type fixnum start end)
                               (type charset-run cr)
                               ,@(when runs '((type (integer 2 8) min-run))))))))

(%define-charset-counter simd-count-charset-lines-sap nil
  "Count the lines in SAP[START..END) that have a byte of the CHARSET-RUN CR,
and all of them.  Return both.")

(%define-charset-counter simd-count-charset-runs-sap t
  "Count the lines in SAP[START..END) that have MIN-RUN bytes of the
CHARSET-RUN CR in a row, and all of them.  Return both.")

(defun %set-run-counter (regexp delim)
  "A CHARSET-RUN, and a count from 2 to 8, if REGEXP matches a line that has
<that many bytes of the run in a row, as [0-9]{4} does.  Else nil."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) delim))
  (let ((items (ast-flat-items (re-ast regexp))))
    (when (and items (null (rest items))
               (eq (first (first items)) :repeat)
               (not (and (re-utf8 regexp) (re-case-fold regexp))))
      (destructuring-bind (body low high &rest more) (rest (first items))
        (declare (ignore more))
        (let ((bits (and (typep low '(integer 2 8))
                         (or (< high 0) (>= high low))
                         (%set-node-bits body (re-case-fold regexp)
                                         (re-utf8 regexp)))))
          (when bits
            (let ((cr (%charset-run-from-bits bits nil delim)))
              (when (and cr (member (cr-kind cr) '(:range :range2 :pos-lut)))
                (values cr low)))))))))

(defun make-line-counter (regexp delim)
  "A function of SAP, START and END that returns how many of the lines of
SAP[START..END), which DELIM ends, REGEXP matches, and how many lines there
are.  Nil if REGEXP is not a run of bytes of a set, or a byte at the end."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) delim))
  (let* ((utf8 (re-utf8 regexp))
         (fold (re-case-fold regexp))
         (cr (and (not (and utf8 fold))
                  (build-charset-run regexp delim))))
    (cond ((and cr
                (or (member (cr-kind cr) '(:range :range2 :pos-lut))
                    ;; a byte that is not UTF-8 is in no set that is negated
                    (and (not utf8) (not (eq (cr-kind cr) :utf8-syntax)))))
           (lambda (sap start end)
             (simd-count-charset-lines-sap sap start end cr)))
          ((multiple-value-bind (run min-run) (%set-run-counter regexp delim)
             (and run
                  (lambda (sap start end)
                    (simd-count-charset-runs-sap sap start end run min-run)))))
          (t
           (let ((es (build-eol-suffix regexp delim)))
             (when (and es
                        (= (length (es-lit es)) 1)
                        (or (not (es-has-prefix es))
                            (zerop (es-min-prefix es)))
                        ;; in UTF-8 K and S are in other bytes too
                        (not (and utf8 fold (member (aref (es-lit es) 0)
                                                    '(107 115)))))
               (let ((byte (aref (es-lit es) 0))
                     (fold (es-case-fold es)))
                 (lambda (sap start end)
                   (simd-count-eol-byte-lines-sap sap start end byte fold
                                                  delim)))))))))

;;; Tiered bulk UTF-8 validation (Keiser-Lemire nibble LUTs + ASCII fast-skip)

;; Error bit layout for (prev1, curr) pair check:
;;   0x01  TOO_SHORT         prev1 in C0..FF, curr not in 80..BF
;;   0x02  TOO_LONG          prev1 in 00..7F, curr in 80..BF
;;   0x04  OVERLONG_3        prev1 = E0,      curr in 80..9F
;;   0x08  SURROGATE         prev1 = ED,      curr in A0..BF
;;   0x10  OVERLONG_2        prev1 in C0..C1, curr in 80..BF
;;   0x20  OVERLONG_4_OR_F5  prev1 in F0,F5..FF, curr in 80..8F
;;   0x40  TOO_LARGE         prev1 in F4..FF, curr in 90..BF
;;   0x80  TWO_CONTS         prev1 in 80..BF, curr in 80..BF (XOR'd with is_34)
;;
;; Notice bit 7 (TWO_CONTS) is mutually exclusive with bits 0..6, so a lane is
;; valid iff (sc == 0 when is_34 == 0) and (sc == #x80 when is_34 == 1).
;; Stored as 3 x 64-byte repeated 16-byte tables:
;;   offset   0: byte1_hi[prev1 >> 4]
;;   offset  64: byte1_lo[prev1 & 15]
;;   offset 128: byte2_hi[curr  >> 4]
(declaim (type (simple-array (unsigned-byte 8) (192)) +utf8-kl-luts+))
(defparameter +utf8-kl-luts+
  (let ((wide (make-array 192 :element-type '(unsigned-byte 8) :initial-element 0))
        (b1-hi #(#x02 #x02 #x02 #x02 #x02 #x02 #x02 #x02
                 #x80 #x80 #x80 #x80 #x11 #x01 #x0d #x61))
        (b1-lo #(#xb7 #x93 #x83 #x83 #xc3 #xe3 #xe3 #xe3
                 #xe3 #xe3 #xe3 #xe3 #xe3 #xeb #xe3 #xe3))
        (b2-hi #(#x01 #x01 #x01 #x01 #x01 #x01 #x01 #x01
                 #xb6 #xd6 #xda #xda #x01 #x01 #x01 #x01)))
    (dotimes (i 64 wide)
      (let ((k (logand i 15)))
        (setf (aref wide i)         (aref b1-hi k)
              (aref wide (+ 64 i))  (aref b1-lo k)
              (aref wide (+ 128 i)) (aref b2-hi k))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %utf8-kl-preamble (fn-name)
    "Decode characters from I until I >= START + 3 so sap[i-1..i-3] stay in
bounds and I sits on a valid UTF-8 character boundary."
    `(loop with min-i of-type fixnum = (+ start 3)
           while (< i min-i)
           do (let ((b (sb-sys:sap-ref-8 sap i)))
                (declare (type (unsigned-byte 8) b))
                (if (< b 128)
                    (incf i)
                    (multiple-value-bind (code next) (utf8-decode-sap sap i end)
                      (declare (ignore code) (type fixnum next))
                      (when (= next (1+ i))
                        (return-from ,fn-name i))
                      (setf i next))))))

  (defun %utf8-kl-rewind ()
    "Rewind I back past any straddling UTF-8 sequence (at most 3 continuation
bytes plus 1 lead byte) when the preceding SIMD block contained high bytes."
    '(when (plusp prev-high)
       (let ((conts 0))
         (declare (type fixnum conts))
         (loop while (and (> i start)
                          (< conts 3)
                          (utf8-cont-p (sb-sys:sap-ref-8 sap (1- i))))
               do (decf i)
                  (incf conts))
         (when (and (> i start)
                    (>= (sb-sys:sap-ref-8 sap (1- i)) #xc0))
           (decf i)))))

  (defun %utf8-valid-avx512 (fn-name)
    #+cons-re-avx512bw
    `(when (<= (+ i 64) end)
       (let ((v-80 (avx512bw:u8.64-broadcast #x80)))
         ;; Phase 1: pure-ASCII fast-skip (no LUT loads until a high byte appears).
         (loop while (<= (+ i 64) end)
               do (let ((curr (avx512bw:u8.64-sap-ref sap i)))
                    (when (plusp (avx512bw:m8.64-value
                                  (avx512bw:u8.64-mask>= curr v-80)))
                      (return))
                    (incf i 64)))
         ;; Phase 2: Keiser-Lemire validation over overlapping SAP loads.
         (when (<= (+ i 64) end)
           (let ((luts +utf8-kl-luts+)
                 (prev-high 0))
             (declare (type (unsigned-byte 64) prev-high))
             (sb-sys:with-pinned-objects (luts)
               (let* ((tsap (sb-sys:vector-sap luts))
                      (t-b1-hi (avx512bw:u8.64-sap-ref tsap 0))
                      (t-b1-lo (avx512bw:u8.64-sap-ref tsap 64))
                      (t-b2-hi (avx512bw:u8.64-sap-ref tsap 128))
                      (nibble  (avx512bw:u8.64-broadcast #x0f))
                      (zero-v  (avx512bw:u8.64-broadcast 0))
                      (v-e0    (avx512bw:u8.64-broadcast #xe0))
                      (v-f0    (avx512bw:u8.64-broadcast #xf0)))
                 (loop while (<= (+ i 64) end)
                       do (let* ((curr (avx512bw:u8.64-sap-ref sap i))
                                 (nonascii (avx512bw:m8.64-value
                                            (avx512bw:u8.64-mask>= curr v-80))))
                            (declare (type (unsigned-byte 64) nonascii))
                            (cond
                              ((zerop (logior nonascii prev-high))
                               (incf i 64))
                              ((< i (the fixnum (+ start 3)))
                               ,(%utf8-kl-preamble fn-name))
                              (t
                               (let* ((prev1 (avx512bw:u8.64-sap-ref sap (1- i)))
                                      (prev2 (avx512bw:u8.64-sap-ref sap (- i 2)))
                                      (prev3 (avx512bw:u8.64-sap-ref sap (- i 3)))
                                      (p1-hi (avx512bw:u8.64-and
                                              (avx512bw:u8.64!
                                               (avx512bw:u16.32-shiftr
                                                (avx512bw:u16.32! prev1) 4))
                                              nibble))
                                      (p1-lo (avx512bw:u8.64-and prev1 nibble))
                                      (c-hi  (avx512bw:u8.64-and
                                              (avx512bw:u8.64!
                                               (avx512bw:u16.32-shiftr
                                                (avx512bw:u16.32! curr) 4))
                                              nibble))
                                      (sc (avx512bw:u8.64-and
                                           (avx512bw:u8.64-and
                                            (avx512bw:u8.64-shuffle t-b1-hi p1-hi)
                                            (avx512bw:u8.64-shuffle t-b1-lo p1-lo))
                                           (avx512bw:u8.64-shuffle t-b2-hi c-hi)))
                                      (m-nz (avx512bw:m8.64-value
                                             (avx512bw:u8.64-mask/= sc zero-v)))
                                      (m-tc (avx512bw:m8.64-value
                                             (avx512bw:u8.64-mask>= sc v-80)))
                                      (m34  (logior
                                             (avx512bw:m8.64-value
                                              (avx512bw:u8.64-mask>= prev2 v-e0))
                                             (avx512bw:m8.64-value
                                              (avx512bw:u8.64-mask>= prev3 v-f0))))
                                      (err  (logior (logxor m-nz m-tc)
                                                    (logxor m-tc m34))))
                                 (declare (type (unsigned-byte 64) m-nz m-tc m34 err))
                                 (when (plusp err)
                                   (return))
                                 (setf prev-high nonascii)
                                 (incf i 64))))))))
             ,(%utf8-kl-rewind)))))
    #-cons-re-avx512bw nil)

  (defun %utf8-valid-avx2 (fn-name)
    #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
    `(when (<= (+ i 32) end)
       ;; Phase 1: pure-ASCII fast-skip.
       (loop while (<= (+ i 32) end)
             do (let ((curr (avx2:u8.32-sap-ref sap i)))
                  (when (plusp (avx2:u8.32-movemask curr))
                    (return))
                  (incf i 32)))
       ;; Phase 2: Keiser-Lemire validation over overlapping SAP loads.
       (when (<= (+ i 32) end)
         (let ((luts +utf8-kl-luts+)
               (prev-high 0))
           (declare (type (unsigned-byte 32) prev-high))
           (sb-sys:with-pinned-objects (luts)
             (let* ((tsap (sb-sys:vector-sap luts))
                    (t-b1-hi (avx2:u8.32-sap-ref tsap 0))
                    (t-b1-lo (avx2:u8.32-sap-ref tsap 64))
                    (t-b2-hi (avx2:u8.32-sap-ref tsap 128))
                    (nibble  (avx2:u8.32-broadcast #x0f))
                    (zero-v  (avx2:u8.32-broadcast 0))
                    (v-df    (avx2:u8.32-broadcast #xdf))
                    (v-ef    (avx2:u8.32-broadcast #xef)))
               (loop while (<= (+ i 32) end)
                     do (let* ((curr (avx2:u8.32-sap-ref sap i))
                               (nonascii (avx2:u8.32-movemask curr)))
                          (declare (type (unsigned-byte 32) nonascii))
                          (cond
                            ((zerop (logior nonascii prev-high))
                             (incf i 32))
                            ((< i (the fixnum (+ start 3)))
                             ,(%utf8-kl-preamble fn-name))
                            (t
                             (let* ((prev1 (avx2:u8.32-sap-ref sap (1- i)))
                                    (prev2 (avx2:u8.32-sap-ref sap (- i 2)))
                                    (prev3 (avx2:u8.32-sap-ref sap (- i 3)))
                                    (p1-hi (avx2:u8.32-and
                                            (avx2:u8.32!
                                             (avx2:u32.8-shiftr
                                              (avx2:u32.8! prev1) 4))
                                            nibble))
                                    (p1-lo (avx2:u8.32-and prev1 nibble))
                                    (c-hi  (avx2:u8.32-and
                                            (avx2:u8.32!
                                             (avx2:u32.8-shiftr
                                              (avx2:u32.8! curr) 4))
                                            nibble))
                                    (sc (avx2:u8.32-and
                                         (avx2:u8.32-and
                                          (avx2:u8.32-shuffle t-b1-hi p1-hi)
                                          (avx2:u8.32-shuffle t-b1-lo p1-lo))
                                         (avx2:u8.32-shuffle t-b2-hi c-hi)))
                                    (m-nz (logandc1
                                           (avx2:u8.32-movemask
                                            (avx2:u8.32= sc zero-v))
                                           #xffffffff))
                                    (m-tc (avx2:u8.32-movemask sc))
                                    (is34 (avx2:u8.32-or
                                           (avx2:u8.32-sat- prev2 v-df)
                                           (avx2:u8.32-sat- prev3 v-ef)))
                                    (m34  (logandc1
                                           (avx2:u8.32-movemask
                                            (avx2:u8.32= is34 zero-v))
                                           #xffffffff))
                                    (err  (logior (logxor m-nz m-tc)
                                                  (logxor m-tc m34))))
                               (declare (type (unsigned-byte 32) m-nz m-tc m34 err))
                               (when (plusp err)
                                 (return))
                               (setf prev-high nonascii)
                               (incf i 32))))))))
           ,(%utf8-kl-rewind))))
    #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or)) nil)

  (defun %utf8-valid-swar-tail (fn-name unroll-p)
    "SWAR ASCII fast-skip (32-byte unrolled when UNROLL-P, then 8-byte) paired
with an inner decode loop that only re-enters the 32-byte skip once an 8-byte
ASCII run appears."
    `(loop while (< i end)
           do ,@(when unroll-p
                  '((loop while (and (<= (+ i 32) end)
                                     (not (logtest
                                           (logior (sb-sys:sap-ref-64 sap i)
                                                   (sb-sys:sap-ref-64 sap (+ i 8))
                                                   (sb-sys:sap-ref-64 sap (+ i 16))
                                                   (sb-sys:sap-ref-64 sap (+ i 24)))
                                           #x8080808080808080)))
                          do (incf i 32))))
              (loop while (and (<= (+ i 8) end)
                               (not (logtest (sb-sys:sap-ref-64 sap i)
                                             #x8080808080808080)))
                    do (incf i 8))
              (loop while (< i end)
                    for b of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap i)
                    do (if (< b 128)
                           (progn
                             (incf i)
                             (when (and (<= (+ i 8) end)
                                        (not (logtest (sb-sys:sap-ref-64 sap i)
                                                      #x8080808080808080)))
                               (incf i 8)
                               (return)))
                           (multiple-value-bind (code next) (utf8-decode-sap sap i end)
                             (declare (ignore code) (type fixnum next))
                             (when (= next (1+ i))
                               (return-from ,fn-name i))
                             (setf i next))))))

  (defun %utf8-valid-scalar-tail (fn-name)
    `(loop while (< i end)
           do (if (< (sb-sys:sap-ref-8 sap i) 128)
                  (incf i)
                  (multiple-value-bind (code next) (utf8-decode-sap sap i end)
                    (declare (ignore code) (type fixnum next))
                    (when (= next (1+ i))
                      (return-from ,fn-name i))
                    (setf i next))))))

(defmacro %define-utf8-valid-tiers ()
  `(progn
     ,@(loop for tier in (compiled-tiers)
             for fn-name = (%tier-fn-name 'utf8-valid-end tier)
             collect
             `(progn
                (declaim (ftype (function (sb-sys:system-area-pointer fixnum fixnum)
                                          (values fixnum &optional))
                                ,fn-name))
                (defun ,fn-name (sap start end)
                  (declare (type sb-sys:system-area-pointer sap)
                           (type fixnum start end)
                           (optimize (speed 3) (safety 0) (debug 0)))
                  (let ((i start))
                    (declare (type fixnum i))
                    ,(ecase tier
                       (:avx512 (%utf8-valid-avx512 fn-name))
                       (:avx2   (%utf8-valid-avx2 fn-name))
                       (:swar   nil)
                       (:scalar nil))
                    ,(ecase tier
                       (:scalar (%utf8-valid-scalar-tail fn-name))
                       (:swar   (%utf8-valid-swar-tail fn-name t))
                       ((:avx512 :avx2)
                        (if (compiled-swar-p)
                            (%utf8-valid-swar-tail fn-name nil)
                            (%utf8-valid-scalar-tail fn-name))))
                    end))))))

(%define-utf8-valid-tiers)

(define-tiered-dispatch utf8-valid-end (sap start end)
  :doc "Where the first byte of SAP[START..END) that is not part of a well-formed
UTF-8 character is, or END if there is none.  START is where a character begins."
  :declarations ((declare (type sb-sys:system-area-pointer sap)
                          (type fixnum start end))))

(declaim (inline utf8-valid-sap-p))
(defun utf8-valid-sap-p (sap start end)
  "True if SAP[START..END) holds well-formed UTF-8, as a line that is not an
encoding error."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (= (the fixnum (utf8-valid-end sap start end)) end))

;;; regex-simd.cl ends here
