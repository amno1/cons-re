;;;; regex-teddy.cl --- a few dozen strings found a vector at a time
;;;; Copyright (C) 2026  Arthur Miller

;;;; This program is free software; you can redistribute it and/or modify
;;;; it under the terms of the GNU General Public License as published by
;;;; the Free Software Foundation, either version 3 of the License, or
;;;; (at your option) any later version.
;;;;
;;;; This program is distributed in the hope that it will be useful,
;;;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;;;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;;;; GNU General Public License for more details.
;;;;
;;;; You should have received a copy of the GNU General Public License
;;;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Teddy with sixteen buckets, for more strings than the eight buckets of the
;;; prefilter can tell apart.  A place passes if, for some bucket, each of its
;;; first two to four bytes is one that a string in the bucket has there.

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(defconstant +fat-teddy-max+ 128
  "Number of strings Fat Teddy takes.")

(defconstant +fat-teddy-long+ 100
  "A threshold count when to switch to automaton.

Use automaton if there are more than +fat-teddy-long+ strings, and none is
shorter than three bytes")

(defstruct (fat-teddy (:conc-name fat-) (:constructor %make-fat)
                      (:copier nil) (:predicate nil))
  "Tables for finding the strings.  Threads can share them."
  ;; the nibble tables of the first eight buckets, then of the other eight,
  ;; each with one table for every byte looked at
  (tables nil :type simple-vector)
  ;; how many of the first bytes are looked at
  (bytes 3 :type (integer 2 4))
  ;; for each byte, the strings that begin with it
  (by-first nil :type simple-vector)
  (case-fold nil :type boolean))

(defun %fat-tables (literals case-fold bytes)
  "Make the nibble tables for the first BYTES bytes of LITERALS."
  (declare (type simple-vector literals)
           (type (integer 2 4) bytes))
  (loop for position from 0 below bytes
        collect (teddy-fill-pos-tables literals position case-fold t)))

(defun %literal< (a b)
  "True if the string A sorts before B, comparing bytes."
  (declare (type ub8-vector a b))
  (let ((at (mismatch a b)))
    (and at
         (< at (length b))
         (or (= at (length a))
             (< (aref a at) (aref b at))))))

(defun %fat-by-first (literals case-fold)
  "LITERALS grouped by first byte. With CASE-FOLD ignore the casing."
  (let ((by-first (make-array 256 :initial-element nil)))
    (dolist (literal literals)
      (declare (type ub8-vector literal))
      (let ((byte (aref literal 0)))
        (push literal (svref by-first byte))
        (when (and case-fold (<= 97 byte 122))
          (push literal (svref by-first (- byte 32))))))
    (dotimes (byte 256 by-first)
      (setf (svref by-first byte)
            (coerce (the list (svref by-first byte)) 'simple-vector)))))

(defun make-fat-teddy (literals case-fold)
  "Make a scanner for LITERALS.  Return nil if there are too many, if one is
too short, or if the automaton is faster for them."
  (declare (type list literals))
  (let ((count (length literals))
        (tier (simd-tier))
        (shortest (loop for literal in literals
                        minimize (length (the ub8-vector literal)))))
    (when (and (<= count +fat-teddy-max+)
               (or (< count +fat-teddy-long+) (< shortest 3))
               (>= shortest 2)
               (tier-shuffle-p tier))
      ;; strings that begin alike share a bucket, so each bucket passes fewer
      ;; places
      (let ((sorted (sort (coerce literals 'simple-vector) #'%literal<))
            (half (ceiling count 2))
            ;; four bytes need sixteen table registers, which only the wide
            ;; vectors have
            (bytes (cond ((= shortest 2) 2)
                         ((and (>= shortest 4) (= (tier-width tier) 64)) 4)
                         (t 3))))
        (%make-fat
         :case-fold (and case-fold t)
         :bytes bytes
         :by-first (%fat-by-first literals case-fold)
         :tables (coerce (append (%fat-tables (subseq sorted 0 half)
                                              case-fold bytes)
                                 (%fat-tables (subseq sorted half)
                                              case-fold bytes))
                         'simple-vector))))))

(declaim (inline %fat-match-p))
(defun %fat-match-p (fat sap at end)
  "True if one of the strings of FAT starts at AT and ends by END."
  (declare (type fat-teddy fat)
           (type sb-sys:system-area-pointer sap)
           (type fixnum at end))
  (loop with second of-type (unsigned-byte 8)
          = (if (< (1+ at) end) (sb-sys:sap-ref-8 sap (1+ at)) 0)
        with folded of-type (unsigned-byte 8)
          = (if (and (fat-case-fold fat) (<= 65 second 90))
                (+ second 32)
                second)
        for literal across (the simple-vector
                                (svref (fat-by-first fat)
                                       (sb-sys:sap-ref-8 sap at)))
        thereis (and (<= (length (the ub8-vector literal)) (- end at))
                     (= (aref (the ub8-vector literal) 1) folded)
                     (literal-at-sap sap at literal (fat-case-fold fat)))))

(defmacro %high-nibbles/tier (tier vector nibble)
  "The upper four bits of each byte of VECTOR, moved down to the lower four."
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:u8.64-and
               (avx512bw:u8.64!
                (avx512bw:u16.32-shiftr (avx512bw:u16.32! ,vector) 4))
               ,nibble)
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-and
               (avx2:u8.32! (avx2:u32.8-shiftr (avx2:u32.8! ,vector) 4))
               ,nibble)
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))))

(defmacro %lookup-8/tier (tier low high lows highs)
  "Look up the low nibbles LOW in the table LOWS and the high nibbles HIGH in
HIGHS, and AND the results.  The result has a bit for each bucket that both
nibbles of a byte are in."
  (ecase tier
    (:avx512 #+cons-re-avx512bw
             `(avx512bw:u8.64-and (avx512bw:u8.64-shuffle ,lows ,low)
                                  (avx512bw:u8.64-shuffle ,highs ,high))
             #-cons-re-avx512bw (error "AVX-512BW not available: ~A" tier))
    (:avx2   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             `(avx2:u8.32-and (avx2:u8.32-shuffle ,lows ,low)
                              (avx2:u8.32-shuffle ,highs ,high))
             #-#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
             (error "AVX2 not available: ~A" tier))))

(defmacro %with-nibbles/tier (tier (low high vector nibble) &body body)
  "Run BODY with LOW and HIGH bound to the low and high nibbles of each byte
of VECTOR.  NIBBLE is a vector of 15s."
  (let ((v (gensym "VECTOR")))
    `(let* ((,v ,vector)
            (,low (%and-8/tier ,tier ,v ,nibble))
            (,high (%high-nibbles/tier ,tier ,v ,nibble)))
       ,@body)))

(defmacro %fat-mask/tier (tier sap at nibble tables)
  "Return a mask with a bit for each place of the vector at AT where some
bucket passes.  TABLES are the names of the tables for the first eight
buckets, then for the other eight, with two to four bytes in each."
  (declare (type list tables))
  (let ((bytes (floor (length tables) 4))
        (lows (loop repeat 4 collect (gensym "LOW")))
        (highs (loop repeat 4 collect (gensym "HIGH"))))
    (flet ((half (names)
             (reduce (lambda (a b) `(%and-8/tier ,tier ,a ,b))
                     (loop for (low-table high-table) on names by #'cddr
                           for low in lows
                           for high in highs
                           collect `(%lookup-8/tier ,tier ,low ,high
                                                    ,low-table ,high-table)))))
      (loop with form = `(%nonzero-mask-8/tier
                          ,tier
                          (%or-8/tier ,tier
                                      ,(half (subseq tables 0 (* 2 bytes)))
                                      ,(half (subseq tables (* 2 bytes)))))
            for i from (1- bytes) downto 0
            do (setf form `(%with-nibbles/tier ,tier
                               (,(nth i lows) ,(nth i highs)
                                (%load-8/tier ,tier ,sap (+ ,at ,i))
                                ,nibble)
                             ,form))
            finally (return form)))))

(defmacro %with-fat-tables/tier (tier (fat nibble names) &body body)
  "Run BODY with the tables of FAT loaded into the variables NAMES, a low half
and a high half for each.  NIBBLE is bound to a vector of 15s."
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let* ((count (floor (length names) 2))
         (vectors (loop repeat count collect (gensym "TABLE")))
         (saps (loop repeat count collect (gensym "SAP"))))
    `(let ,(loop for vector in vectors
                 for i from 0
                 collect `(,vector (svref (fat-tables ,fat) ,i)))
       (declare (type (simple-array (unsigned-byte 8) (128)) ,@vectors))
       (sb-sys:with-pinned-objects ,vectors
         (let* (,@(loop for sap in saps
                        for vector in vectors
                        collect `(,sap (sb-sys:vector-sap ,vector)))
                ,@(loop for (low high) on names by #'cddr
                        for sap in saps
                        collect `(,low (%load-8/tier ,tier ,sap 0))
                        collect `(,high (%load-8/tier ,tier ,sap 64)))
                (,nibble (%broadcast-8/tier ,tier 15)))
           ,@body)))))

(defmacro %fat-vectors/tier (tier fn-name fat sap start end names)
  "Return from FN-NAME the first place in SAP[START..END) where a string of
FAT begins, or END.  It works a vector at a time, and reads a few bytes past
each vector."
  (declare (type list names))
  (let* ((width (the fixnum (tier-width tier)))
         (bytes (floor (length names) 4))
         (reach (the (mod 128) (+ width bytes -1))))
    `(%with-fat-tables/tier ,tier (,fat nibble ,names)
       ;; AT is where the vector begins, and MASK has a bit for each of its
       ;; places that may start a string.  The vector before this one has
       ;; already looked at the places before SKIP.  NEXT is the first place
       ;; after this vector.
       (loop
         with at of-type fixnum = ,start
         with skip of-type fixnum = ,start
         with next of-type fixnum = ,start
         with mask of-type (unsigned-byte 64) = 0 do
           (cond ((plusp mask)
                  ;; try the lowest place in the mask, then clear its bit
                  (let ((place (+ at (the (mod 64) (ftzcnt mask)))))
                    (when (and (>= place skip)
                               (%fat-match-p ,fat ,sap place ,end))
                      (return-from ,fn-name place))
                    (setf mask (logand mask (1- mask)))))
                 ((> (+ next ,(1- bytes)) (1- ,end))
                  (return-from ,fn-name ,end))
                 (t
                  ;; the last vector is moved back to end at the end of the
                  ;; input, so it may repeat places that were looked at
                  (setf skip next
                        at (min next (- ,end ,reach))
                        next (+ at ,width)
                        mask (%fat-mask/tier ,tier ,sap at nibble ,names))))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %define-fat-scan-tiers ()
    `(progn
       ,@(loop for tier in (compiled-tiers :shuffle-only t)
               for fn-name = (%tier-fn-name '%fat-scan tier)
               for width = (tier-width tier)
               collect
               `(defun ,fn-name (fat sap start end)
                  (declare (type fat-teddy fat)
                           (type sb-sys:system-area-pointer sap)
                           (type fixnum start end)
                           (ignorable fat sap start end)
                           (optimize (speed 3) (safety 0) (debug 0)))
                  ,(when (plusp width)
                     `(case (fat-bytes fat)
                        (2 (when (> (- end start) ,width)
                             (%fat-vectors/tier ,tier ,fn-name fat sap start end
                                                (l0 h0 l1 h1 m0 k0 m1 k1))))
                        (3 (when (> (- end start) ,(1+ width))
                             (%fat-vectors/tier ,tier ,fn-name fat sap start end
                                                (l0 h0 l1 h1 l2 h2 m0 k0 m1 k1 m2 k2))))
                        ,@(when (= width 64)
                            `((t (when (> (- end start) ,(+ width 2))
                                   (%fat-vectors/tier ,tier ,fn-name fat sap start end
                                                      (l0 h0 l1 h1 l2 h2 l3 h3
                                                       m0 k0 m1 k1 m2 k2 m3 k3)))))))))))))

(defmacro %emit-fat-scan-tiers ()
  (%define-fat-scan-tiers))

(%emit-fat-scan-tiers)

(define-tiered-dispatch %fat-scan (fat sap start end)
  :shuffle-only t
  :doc "Return where the first string of FAT in SAP[START..END) begins, or END.
Return nil if the span is too short for a vector or the tier lacks shuffle.")

(defun fat-teddy-find (fat sap start end)
  "Return where the leftmost string of FAT in SAP[START..END) begins, or END
if there is none."
  (declare (type fat-teddy fat)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (or (%fat-scan fat sap start end)
      (loop for place of-type fixnum from start below end
            when (%fat-match-p fat sap place end)
              return place
            finally (return end))))

;;; regex-teddy.cl ends here
