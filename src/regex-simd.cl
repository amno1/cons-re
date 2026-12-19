;;; regex-simd.cl --- AVX-512 / AVX2 / scalar SAP search kernels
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

;; Zero-copy SIMD search kernels operating directly on raw
;; `sb-sys:system-area-pointer' ranges (from mmap or pinned UB8-VECTORs).
;; Width is chosen at compile time: 64 bytes (AVX-512BW), 32 bytes (AVX2),
;; or 0 (scalar fallback).  Set CONS_RE_NO_SIMD=1 or `*regex-simd-backend*' to
;; override.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defvar *regex-simd-backend* nil
    "The instruction set of the search kernels: :avx512, :avx2, or :scalar.")
  (defun detect-regex-simd-backend ()
    ;; The SIMD packages may not exist, so the functions are found by name
    ;; at run time, which is a full call the compiler cannot see through.
    (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
    (let ((no-simd (sb-ext:posix-getenv "CONS_RE_NO_SIMD")))
      (when (and no-simd (plusp (length no-simd)))
        (return-from detect-regex-simd-backend :scalar)))
    (flet ((has (set)
             (and (find-package "SB-SIMD-INTERNALS")
                  (funcall (intern "INSTRUCTION-SET-AVAILABLE-P" "SB-SIMD-INTERNALS")
                           (funcall (intern "FIND-INSTRUCTION-SET" "SB-SIMD-INTERNALS")
                                    set)))))
      (cond ((and (member :cons-re-avx512bw *features*) (has :avx512bw)) :avx512)
            ((and (find-package "SB-SIMD-AVX2") (has :avx2)) :avx2)
            (t :scalar))))
  (unless *regex-simd-backend*
    (setf *regex-simd-backend* (detect-regex-simd-backend)))
  (defun simd-backend-p (name)
    (string-equal *regex-simd-backend* name))
  (defun regex-simd-width (element-bytes)
    "Return how many ELEMENT-BYTES elements fit in one vector, or 0 for scalar."
    (declare (type (integer 1 64) element-bytes))
    (the (integer 0 64)
         (floor (the (integer 0 64)
                     (cond ((simd-backend-p "avx512") 64)
                           ((simd-backend-p "avx2") 32)
                           ((simd-backend-p "scalar") 0)
                           (t (error "Not a SIMD backend: ~S"
                                     *regex-simd-backend*))))
                element-bytes))))

;;; Backend primitives

(defmacro %load-8 (sap index)
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:u8.64-sap-ref ,sap ,index)
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-sap-ref ,sap ,index)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %broadcast-8 (byte)
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:u8.64-broadcast ,byte)
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-broadcast ,byte)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %mask-8= (a b)
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:m8.64-value (avx512bw:u8.64-mask= ,a ,b))
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-movemask (avx2:u8.32= ,a ,b))
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %mask-range-8 (v lo-v span-v zero-v)
  "Bitmask of lanes in V with unsigned (V - LO-V) <= SPAN-V."
  (declare (ignorable zero-v))
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:m8.64-value
       (avx512bw:u8.64-mask<= (avx512bw:u8.64- ,v ,lo-v) ,span-v))
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-movemask
       (avx2:u8.32= (avx2:u8.32-sat- (avx2:u8.32- ,v ,lo-v) ,span-v) ,zero-v))
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %and-8 (a b)
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:u8.64-and ,a ,b)
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-and ,a ,b)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %or-8 (a b)
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:u8.64-or ,a ,b)
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-or ,a ,b)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %nonascii-mask-8 (v)
  "Bitmask of lanes in V whose byte >= 128."
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:m8.64-value
       (avx512bw:u8.64-mask>= ,v (avx512bw:u8.64-broadcast 128)))
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(avx2:u8.32-movemask ,v)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %lut-nibble-and (vector low high nibble)
  "Per-lane bitwise AND of LOW[v & 0xF] and HIGH[(v >> 4) & 0xF]."
  (let ((v (gensym "VEC")))
    (cond
      ((simd-backend-p "avx512")
       #+cons-re-avx512bw
       `(let ((,v ,vector))
          (avx512bw:u8.64-and
           (avx512bw:u8.64-shuffle
            ,low (avx512bw:u8.64-and ,v ,nibble))
           (avx512bw:u8.64-shuffle
            ,high (avx512bw:u8.64-and
                   (avx512bw:u8.64!
                    (avx512bw:u16.32-shiftr (avx512bw:u16.32! ,v) 4))
                   ,nibble))))
       #-cons-re-avx512bw
       (error "AVX-512BW not available"))
      ((simd-backend-p "avx2")
       #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
       `(let ((,v ,vector))
          (avx2:u8.32-and
           (avx2:u8.32-shuffle ,low (avx2:u8.32-and ,v ,nibble))
           (avx2:u8.32-shuffle
            ,high (avx2:u8.32-and
                   (avx2:u8.32!
                    (avx2:u32.8-shiftr (avx2:u32.8! ,v) 4))
                   ,nibble))))
       #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
       (error "AVX2 not available"))
      (t (error "Scalar backend")))))

(defmacro %nonzero-mask-8 (vec)
  "Bitmask of lanes in byte vector VEC that are non-zero."
  (cond
    ((simd-backend-p "avx512")
     #+cons-re-avx512bw
     `(avx512bw:m8.64-value
       (avx512bw:u8.64-mask/= ,vec (avx512bw:u8.64-broadcast 0)))
     #-cons-re-avx512bw
     (error "AVX-512BW not available"))
    ((simd-backend-p "avx2")
     #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     `(logandc1
       (avx2:u8.32-movemask (avx2:u8.32= ,vec (avx2:u8.32-broadcast 0)))
       #xffffffff)
     #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
     (error "AVX2 not available"))
    (t (error "Scalar backend"))))

(defmacro %lut-mask (vector low high nibble)
  "Bitmask of lanes in VECTOR matching the nibble LUT (LOW, HIGH)."
  `(%nonzero-mask-8 (%lut-nibble-and ,vector ,low ,high ,nibble)))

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
    (let ((test (getf spec :test)))
      (if (getf spec :exact)
          `(when (plusp mask)
             (return-from kernel (+ ,base (the (mod 64) (ftzcnt mask)))))
          `(loop while (plusp mask)
                 do (let* ((bit (the (mod 64) (ftzcnt mask)))
                           (index (+ ,base bit)))
                      (declare (type (mod 64) bit)
                               (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask (logand mask (1- mask))))))))

  (defun %kernel-last-hit (spec base)
    "The code that returns the last place of MASK, counted from the place BASE,
that is a hit.  Else it goes on."
    (let ((test (getf spec :test)))
      (if (getf spec :exact)
          `(when (plusp mask)
             (return-from kernel
               (+ ,base (the (mod 64) (1- (integer-length mask))))))
          `(loop while (plusp mask)
                 do (let* ((bit (the (mod 64) (1- (integer-length mask))))
                           (index (+ ,base bit)))
                      (declare (type (mod 64) bit)
                               (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask (logandc2 mask
                                           (ldb (byte 64 0) (ash 1 bit)))))))))

  (defun %kernel-short-first-hit (spec)
    "The code for MASK of a range shorter than a vector, going forward."
    (let ((test (getf spec :test)))
      (if (getf spec :exact)
          (%kernel-first-hit spec 'i)
          `(loop while (plusp mask)
                 do (let ((index (+ i (the (mod 64) (ftzcnt mask)))))
                      (declare (type fixnum index))
                      (when ,test (return-from kernel index))
                      (setf mask
                            (logand mask (1- mask))))))))

  (defun %kernel-short-last-hit (spec)
    "The code for MASK of a range shorter than a vector, going backward."
    (let ((test (getf spec :test)))
      `(loop while (plusp mask)
             do (let* ((bit (1- (integer-length mask)))
                       (index (+ i bit)))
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
    (let ((mask (getf spec :mask))
          (width (getf spec :width)))
      `(progn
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
                  (mask (let ((i tail-i))
                          (declare (type fixnum i))
                          (ash (the (unsigned-byte 64) ,mask) (- skip)))))
             (declare (type fixnum base-i tail-i skip)
                      (type (unsigned-byte 64) mask))
             ,(%kernel-first-hit spec 'base-i))
           (return-from kernel -1)))))

  (defun %kernel-forward-short (spec)
    "The code that reads a range shorter than a vector as one, going forward."
    `(when (and (< start end) ,(%kernel-one-page spec 'start))
       (let ((mask (logand (the (unsigned-byte 64) ,(getf spec :mask))
                           (1- (ash 1 (the (mod 64)
                                           (- end start)))))))
         (declare (type (unsigned-byte 64) mask))
         ,(%kernel-short-first-hit spec)
         (return-from kernel -1))))

  (defun %kernel-backward-vectors (spec)
    "The code that reads the range in vectors, going backward.  The last one
may be a part of a vector."
    (let ((mask (getf spec :mask))
          (width (getf spec :width)))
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
                  (valid (1- (the (unsigned-byte 64) (ash 1 keep))))
                  (mask (let ((i start))
                          (declare (type fixnum i))
                          (logand (the (unsigned-byte 64) ,mask) valid))))
             (declare (type (integer 1 ,(max 2 width)) keep)
                      (type (unsigned-byte 64) valid mask))
             ,(%kernel-last-hit spec 'start))
           (return-from kernel -1)))))

  (defun %kernel-backward-short (spec)
    "The code that reads a range shorter than a vector as one, going backward."
    (let ((width (getf spec :width)))
      `(when (and (< start end)
                  ,(%kernel-one-page spec `(- end ,width)))
         (let* ((i (- end ,width))
                (mask (logandc2
                       (the (unsigned-byte 64) ,(getf spec :mask))
                       (1- (ash 1 (the (mod 64)
                                       (- start i)))))))
           (declare (type fixnum i)
                    (type (unsigned-byte 64) mask))
           ,(%kernel-short-last-hit spec)
           (return-from kernel -1)))))

  (defun %kernel-vectors (spec loop-form short-form)
    "The code for the vectors: LOOP-FORM if the range is as long as one, else
SHORT-FORM.  Both are in the code that makes the vectors that SPEC says.  There
is none if the kernel is scalar."
    (let ((width (getf spec :width)))
      (declare (type (integer 0 64) width))
      (flet ((prepared (form)
               (let ((inner `(let* (,@(getf spec :prepare)) ,form))
                     (pinned (getf spec :pinned)))
                 (if pinned
                     `(sb-sys:with-pinned-objects ,pinned ,inner)
                     inner))))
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
  "Define NAME-forward and NAME-backward over (SAP START END . PARAMETERS).

The option :reach is how far past a place the mask reads, less one vector."
  (declare (type symbol name))
  (let ((spec (list* :width (regex-simd-width 1) options)))
    `(progn
       ,(%kernel-definition
         (intern (concatenate 'string (string name) "-FORWARD"))
         parameters spec (%kernel-forward-body spec))
       ,(%kernel-definition
         (intern (concatenate 'string (string name) "-BACKWARD"))
         parameters spec (%kernel-backward-body spec)))))

(define-sap-kernel simd-find-u8-sap (byte)
  :exact t
  :declarations ((type (unsigned-byte 8) byte))
  :prepare ((target (%broadcast-8 byte)))
  :mask (%mask-8= (%load-8 sap i) target)
  :test (= (sb-sys:sap-ref-8 sap index) byte))

(define-sap-kernel simd-find-bytes2-u8-sap (b0 b1)
  :exact t
  :declarations ((type (unsigned-byte 8) b0 b1))
  :prepare ((t0 (%broadcast-8 b0))
            (t1 (%broadcast-8 b1)))
  :mask (let ((v (%load-8 sap i)))
          (logior (%mask-8= v t0) (%mask-8= v t1)))
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (or (= c b0) (= c b1))))

(define-sap-kernel simd-find-bytes4-u8-sap (b0 b1 b2 b3)
  :exact t
  :declarations ((type (unsigned-byte 8) b0 b1 b2 b3))
  :prepare ((t0 (%broadcast-8 b0))
            (t1 (%broadcast-8 b1))
            (t2 (%broadcast-8 b2))
            (t3 (%broadcast-8 b3)))
  :mask (let ((v (%load-8 sap i)))
          (logior (%mask-8= v t0) (%mask-8= v t1) (%mask-8= v t2) (%mask-8= v t3)))
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (or (= c b0) (= c b1) (= c b2) (= c b3))))

(define-sap-kernel simd-find-ascii-lut-sap (wide)
  :exact t
  :declarations ((type (simple-array (unsigned-byte 8) (128)) wide))
  :pinned (wide)
  :prepare ((tables (sb-sys:vector-sap wide))
            (low (%load-8 tables 0))
            (high (%load-8 tables 64))
            (nibble (%broadcast-8 15)))
  :mask (%lut-mask (%load-8 sap i) low high nibble)
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (logtest (aref wide (logand c 15))
                   (aref wide (+ 64 (logand (ash c -4) 15))))))

(define-sap-kernel simd-find-ascii-lut-or-nonascii-sap (wide)
  :exact t
  :declarations ((type (simple-array (unsigned-byte 8) (128)) wide))
  :pinned (wide)
  :prepare ((tables (sb-sys:vector-sap wide))
            (low (%load-8 tables 0))
            (high (%load-8 tables 64))
            (nibble (%broadcast-8 15)))
  :mask (let ((v (%load-8 sap i)))
          (logior (%lut-mask v low high nibble) (%nonascii-mask-8 v)))
  :test (let ((c (sb-sys:sap-ref-8 sap index)))
          (or (>= c 128)
              (logtest (aref wide (logand c 15))
                       (aref wide (+ 64 (logand (ash c -4) 15)))))))

(declaim (inline literal-at-sap))
(defun literal-at-sap (sap index literal case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type ub8-vector literal)
           (type fixnum index)
           (optimize (speed 3) (safety 0)))
  (loop for k of-type fixnum below (length literal)
        for c of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap (+ index k))
        for folded of-type (unsigned-byte 8) = (if (and case-fold (<= 65 c 90)) (+ c 32) c)
        always (= folded (aref literal k))))

;; Caller passes END = (+ (- chunk-end (length literal)) 1).
;; Because rare-a, rare-b <= (1- (length literal)), (+ i rare-b width) <= chunk-end,
;; preventing over-read past the end of an mmap'd page.
(define-sap-kernel simd-find-literal-sap (literal rare-a rare-b case-fold)
  :reach (max rare-a rare-b)
  :declarations ((type ub8-vector literal)
                 (type fixnum rare-a rare-b))
  :prepare ((byte-a (aref literal rare-a))
            (byte-b (aref literal rare-b))
            (target-a (%broadcast-8 byte-a))
            (target-b (%broadcast-8 byte-b))
            (case-a (%broadcast-8 (if (and case-fold (<= 97 byte-a 122)) 32 0)))
            (case-b (%broadcast-8 (if (and case-fold (<= 97 byte-b 122)) 32 0))))
  :mask (logand (%mask-8= (%or-8 (%load-8 sap (+ i rare-a)) case-a) target-a)
                (%mask-8= (%or-8 (%load-8 sap (+ i rare-b)) case-b) target-b))
  :test (literal-at-sap sap index literal case-fold))

;;; Teddy multi-literal SAP scanner for :alt prefilter

(declaim (inline teddy-match-at-sap))
(defun teddy-match-at-sap (sap index literals stop case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum index stop)
           (type simple-vector literals)
           (optimize (speed 3) (safety 0)))
  (loop with avail of-type fixnum = (- stop index)
        for k of-type fixnum below (length literals)
        for lit of-type ub8-vector = (svref literals k)
        for n of-type fixnum = (length lit)
        thereis (and (<= n avail)
                     (literal-at-sap sap index lit case-fold))))

(declaim (inline teddy-first-byte-p))
(defun teddy-first-byte-p (wide0 byte)
  "True if some literal of the nibble tables WIDE0 may begin with BYTE."
  (declare (type (simple-array (unsigned-byte 8) (128)) wide0)
           (type (unsigned-byte 8) byte))
  (/= 0 (logand (aref wide0 (logand byte 15))
                (aref wide0 (+ 64 (ash byte -4))))))

;; The vector part of the forward search is written by the functions below,
;; when the search is compiled, so that there is none in a build without
;; vectors.  A literal begins where the first byte matches the nibble tables
;; WIDE0, and, if there is a table WIDE1 and the literals are two bytes or
;; longer, where the second byte matches WIDE1.  Each vector gives a mask of
;; the places that may hold a literal, and each of them is tried.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %teddy-hits ()
    "The code that tries each place of MASK, from the lowest, and returns the
first one where a literal is."
    '(loop while (plusp mask)
           do (let* ((bit (the (mod 64) (ftzcnt mask)))
                     (idx (+ i bit)))
                (declare (type (mod 64) bit)
                         (type fixnum idx))
                (when (teddy-match-at-sap sap idx literals stop case-fold)
                  (return-from simd-find-teddy-sap-forward idx))
                (setf mask (logand mask (1- mask))))))

  (defun %teddy-pair-bindings (at)
    "The bindings of the masks M0 and M1 of the vectors at AT and after it."
    `((m0 (%lut-nibble-and (%load-8 sap ,at) lo0 hi0 nibble))
      (m1 (%lut-nibble-and (%load-8 sap (1+ ,at)) lo1 hi1 nibble))))

  (defun %teddy-pair-loop (width)
    "The code that reads whole vectors, with the tables of two bytes."
    `(loop while (<= (+ i ,width) vec-limit)
           do (let* (,@(%teddy-pair-bindings 'i)
                     (mask (%nonzero-mask-8 (%and-8 m0 m1))))
                (declare (type (unsigned-byte 64) mask))
                ,(%teddy-hits))
              (incf i ,width)))

  (defun %teddy-pair-tail (width)
    "The code that reads the last vector, which overlaps the one before."
    `(when (and (< i vec-limit) (>= (- vec-limit start) ,width))
       (let* ((tail-i (- vec-limit ,width))
              (skip (- i tail-i))
              ,@(%teddy-pair-bindings 'tail-i)
              (mask (ash (%nonzero-mask-8 (%and-8 m0 m1))
                         (- skip))))
         (declare (type fixnum tail-i skip)
                  (type (unsigned-byte 64) mask))
         ,(%teddy-hits)
         (setf i vec-limit))))

  (defun %teddy-pair-search (width)
    "The code for literals of two bytes or more, with tables for two bytes."
    `(sb-sys:with-pinned-objects (wide0 wide1)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8 t0 0))
              (hi0 (%load-8 t0 64))
              (t1 (sb-sys:vector-sap wide1))
              (lo1 (%load-8 t1 0))
              (hi1 (%load-8 t1 64))
              (nibble (%broadcast-8 15))
              (vec-limit (min limit (- stop 1))))
         (declare (type fixnum vec-limit))
         ,(%teddy-pair-loop width)
         ,(%teddy-pair-tail width))))

  (defun %teddy-single-loop (width)
    "The code that reads whole vectors, with the table of the first byte."
    `(loop while (<= (+ i ,width) limit)
           do (let ((mask (%lut-mask (%load-8 sap i) lo0 hi0 nibble)))
                (declare (type (unsigned-byte 64) mask))
                ,(%teddy-hits))
              (incf i ,width)))

  (defun %teddy-single-tail (width)
    "The code that reads the last vector, which overlaps the one before."
    `(when (and (< i limit) (>= (- limit start) ,width))
       (let* ((tail-i (- limit ,width))
              (skip (- i tail-i))
              (mask (ash (%lut-mask (%load-8 sap tail-i) lo0 hi0 nibble)
                         (- skip))))
         (declare (type fixnum tail-i skip)
                  (type (unsigned-byte 64) mask))
         ,(%teddy-hits)
         (return-from simd-find-teddy-sap-forward -1))))

  (defun %teddy-single-search (width)
    "The code that looks at the first byte of a literal only."
    `(sb-sys:with-pinned-objects (wide0)
       (let* ((t0 (sb-sys:vector-sap wide0))
              (lo0 (%load-8 t0 0))
              (hi0 (%load-8 t0 64))
              (nibble (%broadcast-8 15)))
         ,(%teddy-single-loop width)
         ,(%teddy-single-tail width)))))

(defmacro %teddy-vector-search ()
  "Search the whole vectors of SAP from I, if the build has vectors.  With
tables for two bytes and literals of two bytes or more, the first two bytes
are looked at.  Else it is the first byte.  The loop after the macro does the
rest."
  (let ((width (regex-simd-width 1)))
    (when (plusp width)
      `(if (and wide1 (>= min-len 2))
           ,(%teddy-pair-search width)
           ,(%teddy-single-search width)))))

(defun simd-find-teddy-sap-forward (sap start stop literals wide0 wide1
                                    min-len case-fold)
  "Return the first place in [START, STOP) where one of LITERALS is, or -1.
WIDE0 and WIDE1 are the nibble tables of its first and second bytes, and
MIN-LEN is the length of the shortest literal."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start stop min-len)
           (type simple-vector literals)
           (type (simple-array (unsigned-byte 8) (128)) wide0)
           (type (or null (simple-array (unsigned-byte 8) (128))) wide1)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((limit (- (+ stop 1) min-len))
        (i start))
    (declare (type fixnum limit i))
    (when (>= start limit)
      (return-from simd-find-teddy-sap-forward -1))
    (%teddy-vector-search)
    (loop while (< i limit)
          do (when (and (teddy-first-byte-p wide0 (sb-sys:sap-ref-8 sap i))
                        (teddy-match-at-sap sap i literals stop case-fold))
               (return-from simd-find-teddy-sap-forward i))
             (incf i))
    -1))

(defun simd-find-teddy-sap-backward (sap low high literals stop case-fold)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (type simple-vector literals)
           (optimize (speed 3) (safety 0)))
  (loop for i of-type fixnum downfrom (1- high) to low
        when (teddy-match-at-sap sap i literals stop case-fold)
          return i
        finally (return -1)))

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

  (defun %count-tail (width mask-bits counter)
    "The code that counts the last vector, which overlaps the one before, in
COUNTER."
    `(when (and (< i end) (>= (- end start) ,width))
       (let* ((tail-i (- end ,width))
              (skip (- i tail-i))
              (mask (ash (the (unsigned-byte ,mask-bits)
                              (%mask-8= (%load-8 sap tail-i) target))
                         (- skip))))
         (declare (type fixnum tail-i skip)
                  (type (unsigned-byte 64) mask))
         (incf ,counter (fpopcount mask))
         (setf i end))))

  (defun %count-u8-avx512 ()
    "The code that counts with vectors of 64 bytes."
    `(let ((target (%broadcast-8 byte))
           (a 0) (b 0) (c 0) (d 0))
       (declare (type (unsigned-byte 58) a b c d))
       (macrolet ((tally (sum lane-offset)
                    `(incf ,sum
                           (fpopcount
                            (the (unsigned-byte 64)
                                 (%mask-8= (%load-8 sap (+ i ,lane-offset))
                                           target))))))
         ,@(%count-tally-loops 64))
       ,(%count-tail 64 64 'a)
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
       ,(%count-tail 32 32 'n))
    #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
    nil))

(defmacro %count-u8-vectors ()
  "Count the bytes of SAP that are BYTE, from I on, in whole vectors, if the
build has vectors."
  (case (regex-simd-width 1)
    (64 (%count-u8-avx512))
    (32 (%count-u8-avx2))))

(defun simd-count-u8-sap (sap start end byte)
  "Count occurrences of BYTE in SAP[START..END) using 8-way unrolled SIMD."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end)
           (type (unsigned-byte 8) byte)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((i start)
        (n 0))
    (declare (type fixnum i n))
    (%count-u8-vectors)
    (loop while (< i end)
          do (when (= (sb-sys:sap-ref-8 sap i) byte)
               (incf n))
             (incf i))
    n))

;; The vector part of the count is written by the functions below, when the
;; count is compiled.  The mask of a vector has a bit for each BYTE in it.  A
;; BYTE ends an empty line if the place before it is a BYTE too, so the mask
;; is shifted by one place and ANDed with itself.  PREV is the last place of the
;; vector before, which is the bit that is shifted in.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %empty-tally (width offset)
    "The code that counts the vector of WIDTH bytes at I plus OFFSET."
    (declare (type (integer 1 64) width))
    `(let ((mask (the (unsigned-byte ,width)
                      (%mask-8= (%load-8 sap (+ i ,offset))
                                target))))
       (incf all (fpopcount mask))
       (incf empty
             (fpopcount
              (logand mask
                      (logior (ldb (byte ,width 0)
                                   (ash mask 1))
                              prev))))
       (setf prev (ash mask ,(- 1 width))))))

(defmacro %count-empty-vectors ()
  "Count the bytes of SAP that are BYTE from I on, in whole vectors, if the
build has vectors."
  (let ((width (regex-simd-width 1)))
    (when (plusp width)
      `(let ((target (%broadcast-8 byte)))
         (loop while (<= (+ i ,(* 4 width)) end)
               do ,@(loop for k below 4
                          collect (%empty-tally width (* k width)))
                  (incf i ,(* 4 width)))
         (loop while (<= (+ i ,width) end)
               do ,(%empty-tally width 0)
                  (incf i ,width))))))

(defun simd-count-empty-lines-sap (sap start end byte)
  "Count the occurrences of BYTE in SAP[START..END), and those that end an
empty line.  START begins a line.  Return the empty ones and all."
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
    (%count-empty-vectors)
    (loop while (< i end)
          do (cond ((/= (sb-sys:sap-ref-8 sap i) byte)
                    (setf prev 0))
                   (t (incf all)
                      (incf empty prev)
                      (setf prev 1)))
             (incf i))
    (values empty all)))

;; The vector part of the search is written by the functions below, when the
;; search is compiled.  The mask of a vector has a bit for each BYTE in it.
;; Four vectors are counted at a time, and while the count is below what is
;; left to find, the whole block is skipped.  Where it is not, the bits of the
;; vector that has it are dropped one at a time, until the one is the last.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %nth-pick-bit (base mask rest)
    "The code that returns the place after the REST-th bit of MASK.  BASE is the
place of the vector."
    `(let ((m ,mask)
           (r ,rest))
       (declare (type (unsigned-byte 64) m)
                (type fixnum r))
       (loop repeat (1- r)
             do (setf m (logand m (1- m))))
       (return-from simd-find-nth-u8-sap-forward
         (values (+ ,base (the (mod 64) (ftzcnt m)) 1) 0))))

  (defun %nth-block-hit (width)
    "The code that finds the place in the block of four vectors, which has the
bit that is next to find."
    (declare (type (integer 1 64) width))
    `(cond
       ((< tot rem)
        (decf rem tot)
        (incf i stride))
       ((>= c0 rem)
        ,(%nth-pick-bit 'i 'm0 'rem))
       ((>= (+ c0 c1) rem)
        (let ((r (- rem c0)))
          ,(%nth-pick-bit `(+ i ,width) 'm1 'r)))
       ((>= (+ c0 c1 c2) rem)
        (let ((r (- rem c0 c1)))
          ,(%nth-pick-bit `(+ i ,(* 2 width)) 'm2 'r)))
       (t
        (let ((r (- rem c0 c1 c2)))
          ,(%nth-pick-bit `(+ i ,(* 3 width)) 'm3 'r)))))

  (defun %nth-block-loop (width)
    "The code that reads four vectors at a time."
    (declare (type (integer 1 64) width))
    `(loop while (<= (+ i stride) end)
           do (let* ((m0 (the (unsigned-byte 64)
                              (%mask-8= (%load-8 sap i) target)))
                     (m1 (the (unsigned-byte 64)
                              (%mask-8= (%load-8 sap (+ i ,width)) target)))
                     (m2 (the (unsigned-byte 64)
                              (%mask-8= (%load-8 sap (+ i ,(* 2 width)))
                                        target)))
                     (m3 (the (unsigned-byte 64)
                              (%mask-8= (%load-8 sap (+ i ,(* 3 width)))
                                        target)))
                     (c0 (fpopcount m0))
                     (c1 (fpopcount m1))
                     (c2 (fpopcount m2))
                     (c3 (fpopcount m3))
                     (tot (+ c0 c1 c2 c3)))
                (declare (type (unsigned-byte 64) m0 m1 m2 m3)
                         (type fixnum c0 c1 c2 c3 tot))
                ,(%nth-block-hit width))))

  (defun %nth-single-loop (width)
    "The code that reads one vector at a time, for what the blocks leave."
    (declare (type (integer 1 64) width))
    `(loop while (<= (+ i ,width) end)
           do (let* ((m (the (unsigned-byte 64)
                             (%mask-8= (%load-8 sap i) target)))
                     (c (fpopcount m)))
                (declare (type (unsigned-byte 64) m)
                         (type fixnum c))
                (when (>= c rem)
                  ,(%nth-pick-bit 'i 'm 'rem))
                (decf rem c)
                (incf i ,width)))))

(defmacro %find-nth-vectors ()
  "Look for the byte in whole vectors of SAP from I on, if the build has
vectors."
  (let ((width (regex-simd-width 1)))
    (when (plusp width)
      `(let ((target (%broadcast-8 byte))
             (stride ,(* 4 width)))
         (declare (type fixnum stride))
         ,(%nth-block-loop width)
         ,(%nth-single-loop width)))))

(defun simd-find-nth-u8-sap-forward (sap start end byte target-count)
  "Return the offset after the TARGET-COUNT-th BYTE in SAP[START..END), and
0, with 4-way unrolled SIMD popcount scanning.  If there are fewer, return END
and how many are left to find."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end target-count)
           (type (unsigned-byte 8) byte)
           (optimize (speed 3) (safety 0) (debug 0)))
  (when (or (<= target-count 0) (>= start end))
    (return-from simd-find-nth-u8-sap-forward
      (values start (max 0 target-count))))
  (let ((i start)
        (rem target-count))
    (declare (type fixnum i rem))
    (%find-nth-vectors)
    (loop while (< i end)
          do (when (= (sb-sys:sap-ref-8 sap i) byte)
               (decf rem)
               (when (zerop rem)
                 (return-from simd-find-nth-u8-sap-forward (values (1+ i) 0))))
             (incf i))
    (values end rem)))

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
                     ,@(%replace-pass package width nil))))))))))

(defmacro %replace-u8-vectors ()
  "Copy the vectors of SRC to DST from OFF on, if the build has vectors."
  (case (regex-simd-width 1)
    (64 (%replace-vectors "SB-SIMD-AVX512BW" 64))
    (32 (%replace-vectors "SB-SIMD-AVX2" 32))))

(defun simd-replace-u8-sap (src start end dst dst-start from-byte to-byte
                            &optional fold-ascii)
  "Branchlessly copy SRC[START..END) to DST[DST-START..), replacing FROM-BYTE
with TO-BYTE (and uppercase ASCII counterpart when FOLD-ASCII is true).
Safe when SRC and DST point to the same memory with START = DST-START."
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
      (return-from simd-replace-u8-sap nil))
    (%replace-u8-vectors)
    (loop while (< off len)
          for b of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 src (+ start off))
          do (setf (sb-sys:sap-ref-8 dst (+ dst-start off))
                   (if (or (= b from-byte) (= b hi-byte)) to-byte b))
             (incf off))
    nil))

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

(defun %candidate-lead-forward (pf sap low high stop)
  "The next start of a run of a set before a string, or -1, going forward.
The string is looked for, and the run is followed back from it."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high stop)
           (optimize (speed 3) (safety 0)))
  (let ((lead-min (pf-lead-min pf))
        (lit-end (- (+ stop 1) (length (the ub8-vector (pf-lit pf))))))
    (declare (type fixnum lead-min lit-end))
    (loop with scan of-type fixnum = (+ low lead-min)
          while (< scan lit-end)
          for lpos of-type fixnum = (%lead-literal-forward pf sap scan lit-end)
          do (when (< lpos 0)
               (return -1))
             (let ((start (%lead-run-start pf sap lpos low)))
               (declare (type fixnum start))
               (when (> start high)
                 (return -1))
               (when (>= (- lpos start) lead-min)
                 (return start))
               (setf scan (1+ lpos)))
          finally (return -1))))

(defun %candidate-lead-backward (pf sap low high beg stop)
  "The next start of a run of a set before a string, or -1, going backward."
  (declare (type re-prefilter pf)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low high beg stop)
           (optimize (speed 3) (safety 0)))
  (let ((lead-min (pf-lead-min pf))
        (lit-end (- (+ stop 1) (length (the ub8-vector (pf-lit pf))))))
    (declare (type fixnum lead-min lit-end))
    (loop with lit-floor of-type fixnum = (+ low lead-min)
          while (> lit-end lit-floor)
          for lpos of-type fixnum
            = (%lead-literal-backward pf sap lit-floor lit-end)
          do (when (< lpos 0)
               (return -1))
             ;; the last start in the run that is also in [LOW, HIGH]
             (let ((run-start (%lead-run-start pf sap lpos beg))
                   (start (min high (- lpos lead-min))))
               (declare (type fixnum run-start start))
               (when (and (>= start low) (>= start run-start))
                 (return start)))
             (setf lit-end lpos)
          finally (return -1))))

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
           min-len (pf-case-fold pf)))
        (simd-find-teddy-sap-backward
         sap low (1+ (min high (- stop min-len)))
         literals stop (pf-case-fold pf)))))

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
           (%candidate-lead-backward pf sap low high beg stop)))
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
    (declare (type (integer 1 64) width))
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
                        (incf j ,width)))))))))

(defmacro %translit-u8-vectors ()
  "Transliterate the vectors of SRC-SAP into DST-SAP from I on, if the build
has vectors."
  (case (regex-simd-width 1)
    (64 (%translit-vectors "SB-SIMD-AVX512BW" 64))
    (32 (%translit-vectors "SB-SIMD-AVX2" 32))))

(defun simd-translit-range-sap (src-sap dst-sap start end lo span delta)
  "Transliterate SRC-SAP[START..END) into DST-SAP[0..END-START), adding DELTA
(mod 256) to bytes B where (B - LO) mod 256 <= SPAN."
  (declare (type sb-sys:system-area-pointer src-sap dst-sap)
           (type fixnum start end)
           (type (unsigned-byte 8) lo span delta)
           (optimize (speed 3) (safety 0) (debug 0)))
  (let ((i start)
        (j 0))
    (declare (type fixnum i j))
    (%translit-u8-vectors)
    (loop while (< i end)
          do (let ((b (sb-sys:sap-ref-8 src-sap i)))
               (setf (sb-sys:sap-ref-8 dst-sap j)
                     (if (<= (logand (- b lo) #xff) span)
                         (logand (+ b delta) #xff)
                         b)))
             (incf i)
             (incf j))
    (the fixnum (- end start))))

(defmacro %cr-match-mask (kind v lo0-v span0-v lo1-v span1-v t0 t1 delim-v low high nibble zero-v)
  "Return the width-bit mask of bytes in vector V belonging to CHARSET-RUN KIND."
  ;; WMASK is a 64-bit integer that is boxed to be put into the form.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((wmask (if (simd-backend-p "avx512") #xffffffffffffffff #xffffffff)))
    (ecase kind
      (:range
       `(%mask-range-8 ,v ,lo0-v ,span0-v ,zero-v))
      (:range2
       `(logior (%mask-range-8 ,v ,lo0-v ,span0-v ,zero-v)
                (%mask-range-8 ,v ,lo1-v ,span1-v ,zero-v)))
      (:pos-lut
       `(%lut-mask ,v ,low ,high ,nibble))
      (:neg-bytes2
       `(logxor (logior (%mask-8= ,v ,t0) (%mask-8= ,v ,t1)) ,wmask))
      (:neg-range
       `(logxor (logior (%mask-range-8 ,v ,lo0-v ,span0-v ,zero-v)
                        (%mask-8= ,v ,delim-v))
                ,wmask))
      (:neg-lut
       `(logxor (%lut-mask ,v ,low ,high ,nibble) ,wmask)))))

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
  (defun %gen-cr-scan-form (name kind invert-p not-found-expr width wmask)
    (declare (type (integer 0 64) width))
    (let ((need-lut (member kind '(:pos-lut :neg-lut))))
      (labels ((hit-mask-expr (pos-form)
                 (let ((raw `(%cr-match-mask ,kind (%load-8 sap ,pos-form)
                                             lo0-v span0-v lo1-v span1-v
                                             t0 t1 delim-v low high nibble zero-v)))
                   (if invert-p `(logxor ,raw ,wmask) raw))))
        `(let ((i start))
           (declare (type fixnum i))
           ,@(when (plusp width)
               `((when (>= (- end start) ,width)
                   (,@(if need-lut
                          `(sb-sys:with-pinned-objects (wide))
                          `(progn))
                    (let* (,@(when (member kind '(:range :range2 :neg-range))
                               `((lo0-v (%broadcast-8 lo0))
                                 (span0-v (%broadcast-8 span0))
                                 (zero-v (%broadcast-8 0))))
                           ,@(when (eq kind :range2)
                               `((lo1-v (%broadcast-8 lo1))
                                 (span1-v (%broadcast-8 span1))))
                           ,@(when (eq kind :neg-bytes2)
                               `((t0 (%broadcast-8 b0))
                                 (t1 (%broadcast-8 b1))))
                           ,@(when (eq kind :neg-range)
                               `((delim-v (%broadcast-8 delim))))
                           ,@(when need-lut
                               `((tables (sb-sys:vector-sap
                                          (the (simple-array (unsigned-byte 8) (128)) wide)))
                                 (low (%load-8 tables 0))
                                 (high (%load-8 tables 64))
                                 (nibble (%broadcast-8 15)))))
                      ,@(when (member kind '(:range :range2 :neg-range))
                          `((declare (ignorable zero-v))))
                      (loop while (<= (+ i ,width) end)
                            do (let ((mask ,(hit-mask-expr 'i)))
                                 (declare (type (unsigned-byte 64) mask))
                                 (when (plusp mask)
                                   (return-from ,name (+ i (the (mod 64) (ftzcnt mask))))))
                               (incf i ,width))
                      (when (< i end)
                        (let* ((tail-i (- end ,width))
                               (skip (- i tail-i))
                               (mask (ash (the (unsigned-byte 64) ,(hit-mask-expr 'tail-i))
                                          (- skip))))
                          (declare (type fixnum tail-i skip)
                                   (type (unsigned-byte 64) mask))
                          (when (plusp mask)
                            (return-from ,name (+ i (the (mod 64) (ftzcnt mask)))))))
                      (return-from ,name ,not-found-expr))))))
           (loop while (< i end)
                 for b of-type (unsigned-byte 8) = (sb-sys:sap-ref-8 sap i)
                 do (when ,(if invert-p
                               `(not (%cr-scalar-match-p ,kind b lo0 hi0 lo1 hi1 b0 b1 delim
                                                         (the (simple-array (unsigned-byte 8) (128)) wide)))
                               `(%cr-scalar-match-p ,kind b lo0 hi0 lo1 hi1 b0 b1 delim
                                                    (the (simple-array (unsigned-byte 8) (128)) wide)))
                      (return-from ,name i))
                    (incf i))
           ,not-found-expr)))))

(defmacro %define-cr-scanner (name invert-p not-found-expr)
  ;; WMASK is a 64-bit integer that is boxed to be put into the form.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let* ((width (regex-simd-width 1))
         (wmask (if (= width 64) #xffffffffffffffff #xffffffff)))
    (declare (type (integer 0 64) width))
    `(progn
     (declaim (ftype (function (sb-sys:system-area-pointer fixnum fixnum
                                charset-run)
                               (values fixnum &optional))
                     ,name))
     (defun ,name (sap start end cr)
       (declare (type sb-sys:system-area-pointer sap)
                (type fixnum start end)
                (type charset-run cr)
                (optimize (speed 3) (safety 0) (debug 0)))
       (when (>= start end)
         (return-from ,name ,not-found-expr))
       (let* ((lo0 (cr-lo0 cr))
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
           (:range      ,(%gen-cr-scan-form name :range invert-p not-found-expr width wmask))
           (:range2     ,(%gen-cr-scan-form name :range2 invert-p not-found-expr width wmask))
           (:pos-lut    ,(%gen-cr-scan-form name :pos-lut invert-p not-found-expr width wmask))
           (:neg-bytes2 ,(%gen-cr-scan-form name :neg-bytes2 invert-p not-found-expr width wmask))
           (:neg-range  ,(%gen-cr-scan-form name :neg-range invert-p not-found-expr width wmask))
           (:neg-lut    ,(%gen-cr-scan-form name :neg-lut invert-p not-found-expr width wmask))))))))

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
;; first character that is not in the set, and NAME is the scanner.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %utf8-scan-until (name invert-p stop)
    "The code that goes through the characters from I up to STOP, one at a
time, and returns the place of the first one that is in the set."
    `(loop while (< i ,stop)
           do (multiple-value-bind (hit next) (in-set-p i)
                (when ,(if invert-p '(not hit) 'hit)
                  (return-from ,name i))
                (setf i next))))

  (defun %utf8-vector-hit (name invert-p width wbits)
    "The code that returns the first place of a vector of ASCII bytes that
is in the set, if there is one, and else goes on to the next vector.  The mask
of the vector has WBITS bits."
    (declare (type (integer 1 64) width wbits))
    `(let ((m ,(if invert-p
                   `(logxor (%lut-mask v low high nibble)
                            (ldb (byte ,wbits 0) -1))
                   `(%lut-mask v low high nibble))))
       (declare (type (unsigned-byte ,wbits) m))
       (when (plusp m)
         (return-from ,name (+ i (the (mod 64) (ftzcnt m)))))
       (incf i ,width)))

  (defun %utf8-vector-loop (name invert-p width wbits)
    "The code that goes through the vectors of WIDTH bytes from I on.  A
vector with a byte that is not ASCII is done one character at a time."
    (declare (type (integer 1 64) width wbits))
    `(when (>= (- end start) ,width)
       (sb-sys:with-pinned-objects (wide)
         (let* ((tables (sb-sys:vector-sap wide))
                (low (%load-8 tables 0))
                (high (%load-8 tables 64))
                (nibble (%broadcast-8 15)))
           (loop while (<= (+ i ,width) end)
                 do (let ((v (%load-8 sap i)))
                      (if (zerop (%nonascii-mask-8 v))
                          ,(%utf8-vector-hit name invert-p width wbits)
                          (let ((block-end (+ i ,width)))
                            (declare (type fixnum block-end))
                            ,(%utf8-scan-until name invert-p 'block-end)))))))))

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
  (let* ((width (regex-simd-width 1))
         (wbits (if (= width 64) 64 32)))
    `(progn
       (declaim (ftype (function (sb-sys:system-area-pointer fixnum fixnum
                                  charset-run)
                                 (values fixnum &optional))
                       ,name))
       (defun ,name (sap start end cr)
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
             ,@(when (plusp width)
                 (list (%utf8-vector-loop name invert-p width wbits)))
             ,(%utf8-scan-until name invert-p 'end)
             ,not-found-expr))))))

(%define-utf8-run-scanner simd-find-utf8-run-start-sap nil -1)
(%define-utf8-run-scanner simd-find-utf8-run-end-sap t end)

;;; Counting the lines that match, a chunk at a time

;; The vector part of the count is written by the functions below, when the
;; count is compiled.  The masks of a vector have a bit for each DELIM in it,
;; and for each place that is BYTE.  A line ends with BYTE if the place before
;; its DELIM is BYTE, so the mask of BYTE is shifted by one place.  PREV is
;; the last place of the vector before, which is the bit that is shifted in.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %eol-tally (width offset)
    "The code that counts the vector of WIDTH bytes at I plus OFFSET."
    (declare (type (integer 1 64) width))
    `(let* ((v (%load-8 sap (+ i ,offset)))
            (nl (the (unsigned-byte ,width) (%mask-8= v delim-v)))
            (hit (the (unsigned-byte ,width)
                      (%mask-8= (%or-8 v fold-v) target))))
       (incf all (fpopcount nl))
       (incf matched
             (fpopcount
              (logand nl (logior (ldb (byte ,width 0) (ash hit 1))
                                 prev))))
       (setf prev (ash hit ,(- 1 width))))))

(defmacro %count-eol-vectors ()
  "Count the lines that end with BYTE, and all lines, in whole vectors of SAP
from I on, if the build has vectors."
  (let ((width (regex-simd-width 1)))
    (when (plusp width)
      `(let ((delim-v (%broadcast-8 delim))
             (target (%broadcast-8 byte))
             (fold-v (%broadcast-8 fold-bit)))
         (loop while (<= (+ i ,(* 4 width)) end)
               do ,@(loop for k below 4
                          collect (%eol-tally width (* k width)))
                  (incf i ,(* 4 width)))
         (loop while (<= (+ i ,width) end)
               do ,(%eol-tally width 0)
                  (incf i ,width))))))

(defun simd-count-eol-byte-lines-sap (sap start end byte fold delim)
  "Count the lines in SAP[START..END), which are ended by DELIM, and those that
end with BYTE.  FOLD is true if BYTE may be in the other case, and then BYTE is
a lowercase letter.  Return the ones that do and all."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end)
           (type (unsigned-byte 8) byte delim)
           (optimize (speed 3) (safety 0) (debug 0)))
  (when (>= start end)
    (return-from simd-count-eol-byte-lines-sap (values 0 0)))
  (let ((i start)
        (matched 0)
        (all 0)
        ;; the last place was BYTE
        (prev 0)
        (fold-bit (if (and fold (<= 97 byte 122)) 32 0)))
    (declare (type fixnum i matched all)
             (type bit prev)
             (type (unsigned-byte 8) fold-bit))
    (%count-eol-vectors)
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
        (values (+ matched prev) (1+ all)))))

(defmacro %run-mask (raw before k width)
  "The places of RAW, a WIDTH-bit mask, that end a run of K ones.  BEFORE is the
mask of the vector before."
  `(let ((run ,raw))
     (declare (type (unsigned-byte ,width) run))
     (loop for j of-type (integer 1 8) from 1 below ,k
           do (setf run
                    (logand run
                            (logior (ldb (byte ,width 0) (ash ,raw j))
                                    (ash ,before (- j ,width))))))
     run))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %cr-count-bindings (kind)
    "The vectors that the counter of KIND needs, as bindings of a LET*."
    (let ((ranges (member kind '(:range :range2 :neg-range)))
          (lut (member kind '(:pos-lut :neg-lut))))
      `((delim-v (%broadcast-8 delim))
        ,@(when ranges
            `((lo0-v (%broadcast-8 lo0))
              (span0-v (%broadcast-8 span0))
              (zero-v (%broadcast-8 0))))
        ,@(when (eq kind :range2)
            `((lo1-v (%broadcast-8 lo1))
              (span1-v (%broadcast-8 span1))))
        ,@(when (eq kind :neg-bytes2)
            `((t0 (%broadcast-8 b0))
              (t1 (%broadcast-8 b1))))
        ,@(when lut
            `((tables (sb-sys:vector-sap wide))
              (low (%load-8 tables 0))
              (high (%load-8 tables 64))
              (nibble (%broadcast-8 15)))))))

  (defun %cr-count-vector-step (kind width runs)
    "The code that counts the vector of WIDTH bytes at I, and goes on.  A line
that has a byte of the set is carried to its DELIM by adding the places that
are not DELIM to the hits.  With RUNS the hits are the ends of the runs."
    (declare (type (integer 1 64) width))
    (let ((wmask (if (= width 64) #xffffffffffffffff #xffffffff)))
      `(progn
         (let* ((v (%load-8 sap i))
                (nl (the (unsigned-byte ,width) (%mask-8= v delim-v)))
                (raw (the (unsigned-byte ,width)
                          (%cr-match-mask
                           ,kind v lo0-v span0-v lo1-v span1-v
                           t0 t1 delim-v low high nibble zero-v)))
                (hit ,(if runs
                          `(%run-mask raw raw-before min-run ,width)
                          'raw))
                ;; A carry runs from each hit up the bytes that
                ;; are not newlines, and ends in the newline.
                (quiet (logxor nl ,wmask))
                (first (logand ,wmask (+ quiet hit)))
                (sum (logand ,wmask (+ first carry))))
           (declare (type (unsigned-byte ,width) nl raw hit quiet first sum))
           (incf all (fpopcount nl))
           (incf matched (fpopcount (logand nl sum)))
           (setf carry (if (or (< first quiet) (< sum first))
                           1
                           0))
           ,@(when runs '((setf raw-before raw))))
         (incf i ,width))))

  (defun %cr-count-vectors (kind width runs)
    "The code that counts the lines in whole vectors from I on."
    (declare (type (integer 1 64) width))
    `(,@(if (member kind '(:pos-lut :neg-lut))
            '(sb-sys:with-pinned-objects (wide))
            '(progn))
      (let* ,(%cr-count-bindings kind)
        ,@(when (member kind '(:range :range2 :neg-range))
            '((declare (ignorable zero-v))))
        (loop while (<= (+ i ,width) end)
              do ,@(rest (%cr-count-vector-step kind width runs))))))

  (defun %cr-count-open-run (width)
    "The code that sets RUN to the length of the run at the end of the last
vector, which goes on into the bytes that are left."
    (declare (type (integer 1 64) width))
    `(let ((open (logxor raw-before (ldb (byte ,width 0) -1))))
       (setf run (if (zerop open)
                     ,width
                     (- ,width (integer-length open))))))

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

  (defun %gen-cr-count-form (kind width &optional runs)
    "The body of a counter of the lines that have a byte of a CHARSET-RUN of
KIND."
    (declare (type (integer 0 64) width))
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
       ,@(when (plusp width)
           (list (%cr-count-vectors kind width runs)))
       ;; the run that ends at the last vector goes on
       ,@(when (and runs (plusp width))
           (list (%cr-count-open-run width)))
       ,(%cr-count-scalar kind runs)
       (if (= (sb-sys:sap-ref-8 sap (1- end)) delim)
           (values matched all)
           (values (+ matched carry) (1+ all))))))

(defmacro %define-charset-counter (name runs documentation)
  "Define NAME, a counter of the lines of CHARSET-RUN CR that RUNS says: with a
run of MIN-RUN bytes of it if true, else with one."
  (let ((width (regex-simd-width 1)))
    `(defun ,name (sap start end cr ,@(when runs '(min-run)))
       ,documentation
       (declare (type sb-sys:system-area-pointer sap)
                (type fixnum start end)
                (type charset-run cr)
                ,@(when runs '((type (integer 2 8) min-run)))
                (optimize (speed 3) (safety 0) (debug 0)))
       (when (>= start end)
         (return-from ,name (values 0 0)))
       (let* ((lo0 (cr-lo0 cr))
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
           ,@(loop for kind in (if runs
                                   '(:range :range2 :pos-lut)
                                   '(:range :range2 :pos-lut :neg-bytes2
                                     :neg-range :neg-lut))
                   collect `(,kind ,(%gen-cr-count-form kind width runs))))))))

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

;;; regex-simd.cl ends here
