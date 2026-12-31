;;; test-regressions.lisp
;;; Copyright (C) 2026  Arthur Miller

;;; Cases that once gave a wrong answer, each with the answer it should give.
;;;
;;; Run: sbcl --script test-regressions.lisp

(require :asdf)
(dolist (dir '("../" "../../character-classes/"))
  (push (truename (merge-pathnames
                   dir (make-pathname :name nil :type nil
                                      :defaults *load-truename*)))
        asdf:*central-registry*))
(handler-bind ((warning #'muffle-warning))
  (asdf:load-system "cons-re"))

(defpackage :test-regressions
  (:use :cl :cons-re))
(in-package :test-regressions)

(defvar *checks* 0)
(defvar *wrong* 0)

(defun octets (string)
  (coerce (sb-ext:string-to-octets string :external-format :utf-8)
          '(simple-array (unsigned-byte 8) (*))))

(defun check (what got want)
  (incf *checks*)
  (unless (equalp got want)
    (incf *wrong*)
    (format t "WRONG ~a: ~s, wanted ~s~%" what got want)))

(defun search-from (pattern text from limit &rest keys)
  "The start and the registers of the first match of PATTERN in TEXT."
  (let* ((regexp (apply #'compile-regexp pattern keys))
         (registers (make-regexp-registers regexp))
         (bytes (octets text))
         (end (length bytes))
         (start (search-ub8 regexp bytes from limit 0 end end registers)))
    (list start (and start (subseq registers 0 2)))))

(defun forward (pattern text &rest keys)
  (apply #'search-from pattern text 0 (length (octets text)) keys))

(defun counts (pattern text &rest keys)
  "How many lines of TEXT the line counter of PATTERN says match, and the
number of lines."
  (let* ((regexp (apply #'compile-regexp pattern keys))
         (counter (make-line-counter regexp 10))
         (bytes (octets text)))
    (and counter
         (sb-sys:with-pinned-objects (bytes)
           (multiple-value-list
            (funcall counter (sb-sys:vector-sap bytes) 0 (length bytes)))))))

(let ((nl (string #\Newline)))
  ;; a dot takes a newline, so the loop of .* may not be left to the newline
  (check ".*NL" (forward (format nil ".*~a" nl) (format nil "abc~adef" nl)
                         :dialect :ere)
         '(0 #(0 4)))
  (check ".*NL multiline"
         (forward (format nil ".*~a" nl) (format nil "abc~adef" nl)
                  :dialect :ere :multiline t)
         '(0 #(0 4)))
  ;; the counter of the lines that end in one byte, with case folded
  (check "_$ fold" (counts "_$" (format nil "a_~ab_~ac" nl nl)
                           :dialect :ere :case-fold t)
         '(2 3))
  (check "1$ fold" (counts "1$" (format nil "x1~ax~a~ay" nl (code-char 17) nl)
                           :dialect :ere :case-fold t)
         '(1 3))
  (check "a$ fold" (counts "a$" (format nil "xA~axa~ax!" nl nl)
                           :dialect :ere :case-fold t)
         '(2 3)))

;; the last start before a point, in a run of the letters that lead
(check "backward 2 1" (search-from "[a-z]+=" "aaa=" 2 1 :dialect :ere)
       '(2 #(2 4)))
(check "backward 2 0" (search-from "[a-z]+=" "aaa=" 2 0 :dialect :ere)
       '(2 #(2 4)))
(check "backward 3 0" (search-from "[a-z]+=" "aaa=" 3 0 :dialect :ere)
       '(2 #(2 4)))
(check "backward 1 0" (search-from "[a-z]+=" "aaa=" 1 0 :dialect :ere)
       '(1 #(1 4)))

;; a back-reference to a letter that is in the other case
(check "backref fold" (forward "(é)\\1" "éÉ" :dialect :ere :case-fold t)
       '(0 #(0 4)))
(check "backref fold ascii" (forward "(a)\\1" "aA" :dialect :ere :case-fold t)
       '(0 #(0 2)))
(check "backref no fold" (forward "(é)\\1" "éÉ" :dialect :ere) '(nil nil))

;; a pattern of octets is the text they hold, and may be looked up again
(check "octets pattern" (re-pattern (compile-regexp (octets "é"))) "é")
(let ((a (cached-compile-regexp (octets "abc") :dialect :ere))
      (b (cached-compile-regexp (octets "abc") :dialect :ere)))
  (check "cached octets" (eq a b) t))
(check "cached longest"
       (cons-re::re-posix (cached-compile-regexp "a|ab" :dialect :ere :longest t)) t)
(check "cached longest apart from plain"
       (eq (cached-compile-regexp "a|ab" :dialect :ere :longest t)
           (cached-compile-regexp "a|ab" :dialect :ere))
       nil)
(check "cached string apart from octets"
       (eq (cached-compile-regexp "abc" :dialect :ere)
           (cached-compile-regexp (octets "abc") :dialect :ere))
       nil)

;; a set of few strings, if it is asked for
(check "string set of 3" (and (make-string-set '("foo" "bar" "baz")) t) nil)
(let* ((set (make-string-set '("foo" "bar" "baz") :few 0))
       (bytes (octets "xx bar yy"))
       (end (length bytes)))
  (check "string set of 3, few 0"
         ;; any byte of "bar", which is at 3 to 5, may be the answer
         (and set
              (sb-sys:with-pinned-objects (bytes)
                (<= 3 (string-set-search set (sb-sys:vector-sap bytes) 0 end)
                    5)))
         t))

;; a DFA is for lines that end with newlines, and must have room for its rows
(check "dfa for newline" (and (make-line-dfa (compile-regexp "ab+c" :dialect :ere)) t) t)
(check "dfa for NUL" (make-line-dfa (compile-regexp "ab+c" :dialect :ere :line-delim 0)) nil)
(check "dfa too small" (make-line-dfa (compile-regexp "ab+c" :dialect :ere) 4) nil)
(check "backward dfa too small"
       (make-line-dfa (compile-regexp "ab+c" :dialect :ere) 20 t) nil)

;; with case folded, a letter that only has a lower case of its own folds
;; as GNU does: the long s to s, the dotless i to i, the final sigma to sigma;
;; the Kelvin sign is not k, as in GNU
(dolist (case '(("s" "xſ" 1) ("ſ" "S" 0) ("i" "ı" 0)
                ("σ" "ς" 0) ("Σ" "ς" 0)
                ("[s]t" "ſt" 0) ("k" "K" nil) ("[k]" "K" nil)
                ("[^k]" "K" 0)))
  (destructuring-bind (pattern text start) case
    (check (format nil "fold ~a in ~a" pattern text)
           (first (forward pattern text :dialect :ere :case-fold t))
           start)))

;; the match at one place gives where it ends, or nil
(let* ((regexp (compile-regexp "ab"))
       (text (octets "xab"))
       (registers (make-regexp-registers regexp)))
  (check "match-ub8 at 1" (match-ub8 regexp text 1 0 3 3 registers) 3)
  (check "match-ub8 at 0" (match-ub8 regexp text 0 0 3 3 registers) nil))

;; the counter loops of the JIT and of the VM agree, with and without a loop
;; that takes nothing
(dolist (case (quote (("(a|b){1,5000}c" 300 99)
                    ("(a|b){1,5000}c" 5 98)
                    ("(a*){2,5}b" 40 98)
                    ("(a?){3,}b" 40 98)
                    ("(a|b){2,4}c" 3 99))))
  (destructuring-bind (pattern n last) case
    (let ((text (let ((v (make-array (1+ n) :element-type (quote (unsigned-byte 8))
                                             :initial-element 97)))
                  (setf (aref v n) last)
                  (map (quote string) (function code-char) v)))
          (answers (quote ())))
      (dolist (jit (quote (t nil)))
        (let ((cons-re::*regex-jit-enabled* jit))
          (push (forward pattern text :dialect :ere) answers)))
      (check (format nil "counter loop ~a on ~d" pattern n)
             (first answers) (second answers)))))

;; The search for one of several strings finds the first place that the
;; strings are at, with the table of the first byte only, and with the tables
;; of the first two.  A table of the first byte is all there is for a string
;; of one byte, and for the strings of a set that has no second table.
(defun first-place (literals text start stop case-fold)
  "The first place in [START, STOP) where one of LITERALS is, or -1."
  (loop for i from start below stop
        when (some (lambda (literal)
                     (and (<= (+ i (length literal)) stop)
                          (loop for k below (length literal)
                                for c = (aref text (+ i k))
                                always (= (if (and case-fold (<= 65 c 90))
                                              (+ c 32)
                                              c)
                                          (aref literal k)))))
                   literals)
          do (return i)
        finally (return -1)))

(defun random-literal (alphabet low high)
  (let ((literal (make-array (+ low (random (1+ (- high low))))
                             :element-type '(unsigned-byte 8))))
    (dotimes (i (length literal) literal)
      (setf (aref literal i)
            (char-code (char alphabet (random (length alphabet))))))))

(let ((*random-state* (sb-ext:seed-random-state 77))
      (alphabet "abcAB"))
  (dolist (shape '((1 1 nil) (1 3 nil) (2 4 nil) (2 4 t)))
    (destructuring-bind (low high second-table) shape
      (dolist (case-fold '(nil t))
        (dotimes (round 60)
          (let* ((literals (coerce (loop repeat (+ 2 (random 4))
                                         collect (random-literal
                                                  (if case-fold "abc" alphabet)
                                                  low high))
                                   'simple-vector))
                 (min-len (reduce #'min literals :key #'length))
                 (wide0 (cons-re::teddy-fill-pos-tables literals 0 case-fold))
                 (wide1 (when (and second-table (>= min-len 2))
                          (cons-re::teddy-fill-pos-tables literals 1
                                                          case-fold))))
            (dotimes (try 30)
              (let* ((length (random 200))
                     (text (make-array (+ length 64)
                                       :element-type '(unsigned-byte 8)
                                       :initial-element 0))
                     (start (random (1+ length)))
                     (stop (+ start (random (1+ (- length start))))))
                (dotimes (i length)
                  (setf (aref text i)
                        (char-code (char alphabet (random (length alphabet))))))
                (sb-sys:with-pinned-objects (text)
                  (check (format nil "teddy ~s ~s ~a ~a on ~s" shape
                                 (map 'list #'length literals) case-fold
                                 (list start stop) (subseq text 0 length))
                         (cons-re::simd-find-teddy-sap-forward
                          (sb-sys:vector-sap text) start stop literals wide0
                          wide1 min-len case-fold)
                         (first-place literals text start stop case-fold)))))))))))

;; A line too long for the stack of choices is an error, not a full heap.
(let* ((regexp (compile-regexp "(a|aa)*c" :dialect :ere))
       (run (make-string 10000 :initial-element #\a))
       (text (octets (format nil "~ac" run)))
       (end (length text))
       (registers (make-regexp-registers regexp))
       (cons-re::*vm-stack-limit* 4096))
  (check "stack limit"
         (handler-case (match-ub8 regexp text 0 0 end end registers)
           (error (condition) (princ-to-string condition)))
         "Stack overflow in regexp matcher"))

;; A long run needs no more stack than a short one, also with a choice left
;; from before it.
(let* ((regexp (let ((cons-re::*regex-jit-enabled* nil))
                 (compile-regexp "\"([^\"\\\\]|\\\\.)*\\\\?\"" :dialect :ere)))
       (run (make-string 100000 :initial-element #\a))
       (text (octets (format nil "\"\\\"~a" run)))
       (end (length text))
       (registers (make-regexp-registers regexp))
       (cons-re::*vm-stack-limit* 4096))
  (check "long run"
         (handler-case (match-ub8 regexp text 0 0 end end registers)
           (error (condition) (princ-to-string condition)))
         3))

;; The :EMACS dialect, which tac -r uses.
(flet ((match (pattern text)
         (forward pattern text :dialect :emacs))
       (at (start end)
         (list start (and start (vector start end)))))
  (let ((nl (string #\Newline)))
    (check "emacs +" (match "a+" "xaaay") (at 1 4))
    (check "emacs \\+" (match "a\\+" "xaaa+y") (at 3 5))
    (check "emacs ?" (match "ab?c" "xac") (at 1 3))
    (check "emacs leading +" (match "+x" "a+x") (at 1 3))
    (check "emacs braces" (match "a\\{2\\}" "xaaa{2}") (at 3 7))
    (check "emacs [:" (match "[[:digit:]]" "1:]d]") (at 1 3))
    (check "emacs dot" (match "a.b" (format nil "a~abaXb" nl)) (at 3 6))
    (check "emacs [^]" (match "a[^x]b" (format nil "a~ab" nl)) (at 0 3))
    (check "emacs \\n" (match "\\n" (format nil "~an" nl)) (at 1 2))
    (check "emacs \\x" (match "\\x41" "Ax41") (at 1 4))))

(format t "~d checks, ~d wrong~%" *checks* *wrong*)
(sb-ext:exit :code (if (zerop *wrong*) 0 1))
