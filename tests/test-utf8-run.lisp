;;; test-utf8-run.lisp
;;; Copyright (C) 2026  Arthur Miller

;;; The scanners for runs of UTF-8 characters, such as the ones of \w+ and
;;; [[:alpha:]]+, must find the same starts and ends as a loop that tests each
;;; character, on random text with multibyte characters and bytes that are
;;; not UTF-8.
;;;
;;; Run: sbcl --script test-utf8-run.lisp

(require :asdf)
(dolist (dir '("../" "../../character-classes/"))
  (push (truename (merge-pathnames
                   dir (make-pathname :name nil :type nil
                                      :defaults *load-truename*)))
        asdf:*central-registry*))
(handler-bind ((warning #'muffle-warning))
  (asdf:load-system "cons-re"))

(defpackage :test-utf8-run
  (:use :cl :cons-re))
(in-package :test-utf8-run)

(defparameter *patterns*
  '("\\w+" "\\W+" "\\s+" "\\S+" "[[:alpha:]]+" "[[:alnum:]]+" "[[:upper:]]+"
    "[^[:alpha:]]+" "[[:alpha:][:digit:]]+" "[[:punct:]]+"))

(defparameter *pieces*
  (vector "a" "Z" "7" "_" " " "-" "." "é" "É" "ß" "λ" "世" "　" "—" "𝒜"
          (string (code-char #xff)) (string (code-char #x80))
          "ab" "xyz" "\\"))

(defun random-bytes (n)
  "N random pieces as UTF-8 bytes, a byte at a time for the ones that are not."
  (let ((bytes (make-array 0 :element-type '(unsigned-byte 8)
                             :adjustable t :fill-pointer t)))
    (dotimes (i n (coerce bytes '(simple-array (unsigned-byte 8) (*))))
      (let ((piece (aref *pieces* (random (length *pieces*)))))
        (if (and (= (length piece) 1) (>= (char-code (char piece 0)) #x80)
                 (< (char-code (char piece 0)) #x100))
            (vector-push-extend (char-code (char piece 0)) bytes)
            (loop for byte across (sb-ext:string-to-octets
                                   piece :external-format :utf-8)
                  do (vector-push-extend byte bytes)))))))

(defun in-set-p (cr bytes i)
  "Whether the character at I of BYTES is in the set, and where the next is."
  (let ((b (aref bytes i)))
    (if (< b 128)
        (values (if (< b 64)
                    (logbitp b (cr-ascii-lo cr))
                    (logbitp (- b 64) (cr-ascii-hi cr)))
                (1+ i))
        (multiple-value-bind (code next)
            (sb-sys:with-pinned-objects (bytes)
              (utf8-decode-sap (sb-sys:vector-sap bytes) i (length bytes)))
          (values (and (/= next (1+ i))
                       (ecase (cr-utf8-syntax cr)
                         (:word (word-code-p code))
                         (:not-word (not (word-code-p code)))
                         (:space (space-code-p code))
                         (:not-space (not (space-code-p code)))
                         (:classes (charset-in-classes-p (cr-class-mask cr) code))
                         (:not-classes
                          (not (charset-in-classes-p (cr-class-mask cr) code)))))
                  next)))))

(defun slow (cr bytes start end want)
  "The first position from START whose character is in the set if WANT, or
is not, else END or -1."
  (let ((i start))
    (loop while (< i end)
          do (multiple-value-bind (hit next) (in-set-p cr bytes i)
               (when (eq (and hit t) want)
                 (return-from slow i))
               (setf i next)))
    (if want -1 end)))

(defun fast (cr bytes start end want)
  (sb-sys:with-pinned-objects (bytes)
    (let ((sap (sb-sys:vector-sap bytes)))
      (if want
          (simd-find-utf8-run-start-sap sap start end cr)
          (simd-find-utf8-run-end-sap sap start end cr)))))

(let ((checks 0) (wrong 0) (runs 0))
  (dolist (pattern *patterns*)
    (let* ((regexp (compile-regexp pattern :dialect :ere :longest t))
           (cr (build-charset-run regexp 10)))
      (when (and cr (cr-utf8-syntax cr))
        (incf runs)
        (dotimes (round 3000)
          (let* ((bytes (random-bytes (random 90)))
                 (n (length bytes))
                 ;; a start on a character: where the slow loop is, or 0
                 (start (let ((p (random (1+ n))))
                          (loop while (and (< p n)
                                           (= (logand (aref bytes p) #xc0) #x80))
                                do (incf p))
                          p)))
            (dolist (want '(t nil))
              (incf checks)
              (let ((a (slow cr bytes start n want))
                    (b (fast cr bytes start n want)))
                (unless (= a b)
                  (incf wrong)
                  (when (< wrong 6)
                    (format t "WRONG ~a ~a from ~d: ~d, wanted ~d on ~s~%"
                            pattern (if want "start" "end") start b a
                            (coerce bytes 'list))))))))))) 
  (format t "~d scanners, ~d checks, ~d wrong~%" runs checks wrong)
  (sb-ext:exit :code (if (zerop wrong) 0 1)))
