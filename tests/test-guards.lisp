;;; test-guards.lisp --- guards must not change what the matcher finds
;;; Copyright (C) 2026  Arthur Miller

;;; Random patterns are compiled with and without guards, and both have to give
;;; the same match and groups in random texts.
;;;
;;; Run: sbcl --script test-guards.lisp

(require :asdf)
(dolist (dir '("../" "../../character-classes/"))
  (push (truename (merge-pathnames
                   dir (make-pathname :name nil :type nil
                                      :defaults *load-truename*)))
        asdf:*central-registry*))
(handler-bind ((warning #'muffle-warning))
  (asdf:load-system "cons-re"))

(defpackage :test-guards
  (:use :cl :cons-re))
(in-package :test-guards)

(defvar *state* (sb-ext:seed-random-state 20261226))

(defun pick (choices)
  (elt choices (random (length choices) *state*)))

(defun random-atom (depth)
  (case (if (< depth 3) (random 8 *state*) (random 6 *state*))
    ((0 1 2) (pick '("a" "b" "c" "x" "é" " " "ab")))
    (3 (pick '("." "[ab]" "[^a]" "[^\"a]" "[[:space:]]" "[é-ü]")))
    (4 (pick '("\\w" "\\W" "\\s" "\\S")))
    (5 (pick '("\\b" "\\<" "\\>" "^" "$" "\\1" "")))
    (t (format nil "(~a)" (random-pattern (1+ depth))))))

(defun random-piece (depth)
  (format nil "~a~a" (random-atom depth)
          (pick '("" "" "" "*" "+" "?" "{0,2}" "{2}"))))

(defun random-branch (depth)
  (format nil "~{~a~}"
          (loop repeat (random 4 *state*) collect (random-piece depth))))

(defun random-pattern (depth)
  (format nil "~{~a~^|~}"
          (loop repeat (1+ (random (if (zerop depth) 2 3) *state*))
                collect (random-branch depth))))

(defun random-text ()
  (let ((alphabet (coerce (list #\a #\a #\b #\c #\x #\A #\B #\Space #\"
                                #\Newline (code-char #xE9) (code-char #xC9))
                          'string)))
    (coerce (loop repeat (random 12 *state*) collect (pick alphabet)) 'string)))

(defun result (regexp text)
  "What REGEXP finds in TEXT, or that it signals an error, or takes too long.
Some random patterns backtrack for hours."
  (let* ((octets (sb-ext:string-to-octets text :external-format :utf-8))
         (registers (make-regexp-registers regexp))
         (end (length octets)))
    (handler-case
        (sb-ext:with-timeout 0.02
          (let ((start (search-ub8 regexp octets 0 end 0 end end registers)))
            (and start (coerce registers 'list))))
      (sb-ext:timeout () :slow)
      (error () :error))))

(defun compiled (pattern guards keys)
  "PATTERN compiled with or without GUARDS, or nil if it is not valid."
  (let ((cons-re::*regex-guards-enabled* guards))
    (handler-case (apply #'compile-regexp pattern keys)
      (invalid-regexp () nil))))

(defun check-pattern (pattern keys)
  "Return the number of texts on which guards change the answer for PATTERN,
or nil if PATTERN is not valid."
  (let ((plain (compiled pattern nil keys))
        (guarded (compiled pattern t keys)))
    (when plain
      (loop repeat 20
            for text = (random-text)
            for want = (result plain text)
            for got = (result guarded text)
            until (or (eq want :slow) (eq got :slow))
            count (unless (equal got want)
                    (format t "WRONG ~s ~s on ~s: ~s, wanted ~s~%"
                            pattern keys text got want)
                    t)))))

(let ((patterns 0)
      (wrong 0))
  (loop while (and (< patterns 3000) (< wrong 10))
        do (let ((count (check-pattern (random-pattern 0)
                                       (list :dialect :ere
                                             :case-fold (pick '(nil nil t))
                                             :posix (pick '(nil nil nil t))
                                             :multiline (pick '(nil t))))))
             (when count
               (incf patterns)
               (incf wrong count))))
  (format t "~d patterns, ~d wrong answers~%" patterns wrong)
  (sb-ext:exit :code (if (zerop wrong) 0 1)))
