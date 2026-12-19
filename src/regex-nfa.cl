;;; regex-nfa.cl
;;; Copyright (C) 2026  Arthur Miller

;;; This program is free software; you can redistribute it and/or modify
;;; it under the terms of the GNU General Public License as published by
;;; the Free Software Foundation, either version 3 of the License, or
;;; (at your option) any later version.
;;;
;;; This program is distributed in the hope that it will be useful,
;;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;;; GNU General Public License for more details.
;;;
;;; You should have received a copy of the GNU General Public License
;;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;;; The lazy DFA in regex-dfa.cl does not read the parsed regexp.  It reads
;;; the automaton that this file makes from it.
;;;
;;; An automaton is a numbered list of states, and a state is one of four
;;; kinds.  The kind decides what the rest of the state means:
;;;
;;;   :byte    Reads one byte.  ARGS is the set of bytes it accepts, and NEXT
;;;            is the state to go to afterwards.
;;;   :split   Reads nothing and goes to NEXT or to OTHER, whichever works.
;;;   :assert  Reads nothing and goes to NEXT, but only where the assertion
;;;            in ARGS holds, for example at the start of a line.
;;;   :match   The end.  Getting here means the regexp matched.
;;;
;;; A NEXT or OTHER that a state does not use is -1.
;;;
;;; The states are made from the end towards the start.  Each function that
;;; makes the states of one part of the regexp is told which state comes after
;;; that part, and returns the first state of the part.  To make a sequence we
;;; make its last element first, then the one before it pointing at the first,
;;; and so on.
;;;
;;; Lines are matched one at a time, so no state takes a newline.
;;;
;;; The automaton may accept more than the regexp does, but never less.  A
;;; back-reference can stand for any string, and a character that is not
;;; ASCII is often taken as any run of high bytes, without checking which
;;; character it is.  So a line the automaton rejects can safely be skipped,
;;; while one it accepts may still have to be checked by the regexp engine.

;;; Code:

(in-package #:cons-re)

(declaim (optimize (speed 3) (safety 1)))

(defconstant +nfa-limit+ 4000
  "The most states an automaton may have.  A regexp that needs more gets none.")

(defstruct (nfa (:copier nil))
  "The states of an automaton, numbered from 0.  The four vectors hold one
element for each state: its kind, and its ARGS, NEXT and OTHER (see above)."
  (kinds (make-array 64 :adjustable t :fill-pointer 0) :type growable-vector)
  (args (make-array 64 :adjustable t :fill-pointer 0) :type growable-vector)
  (next (make-array 64 :adjustable t :fill-pointer 0) :type growable-vector)
  (other (make-array 64 :adjustable t :fill-pointer 0) :type growable-vector)
  ;; the regexp ignores case
  (case-fold nil :type boolean)
  ;; characters are UTF-8, not single bytes
  (utf8 t :type boolean)
  ;; the automaton reads from right to left
  (backward nil :type boolean))

(defun %nfa-state (nfa kind arg next &optional (other -1))
  "Add a state to NFA and return its number.  If that makes more states than
+NFA-LIMIT+ allows, throw to TOO-LARGE instead."
  (declare (type nfa nfa))
  (let ((number (length (nfa-kinds nfa))))
    (when (>= number +nfa-limit+)
      (throw 'too-large nil))
    (vector-push-extend kind (nfa-kinds nfa))
    (vector-push-extend arg (nfa-args nfa))
    (vector-push-extend next (nfa-next nfa))
    (vector-push-extend other (nfa-other nfa))
    number))

;;; Characters
;;;
;;; An ASCII character is one byte.  Any other character is several, and
;;; only %LITERAL spells those out.  The other functions accept a high byte
;;; followed by any continuation bytes, and do not check that these make up
;;; the character the regexp means.

(defun %byte-set (predicate)
  "Return the bytes that satisfy PREDICATE, as a vector of 256 bits."
  (declare (type function predicate))
  (let ((set (make-array 256 :element-type 'bit :initial-element 0)))
    (dotimes (byte 256 set)
      (when (funcall predicate byte)
        (setf (sbit set byte) 1)))))

(defun %bytes (nfa low high next)
  "Add a state that reads one byte from LOW to HIGH, then goes to NEXT.
Return its number."
  (declare (type fixnum low high))
  (%nfa-state nfa :byte (%byte-set (lambda (byte) (<= low byte high))) next))

(defun %high-run (nfa next)
  "Add states that read one non-ASCII character, then go to NEXT.  Return the
first of them.  The character is a high byte and any number of bytes after
it, which we don't check."
  ;; AGAIN either reads one more byte and comes back here, or leaves for
  ;; NEXT.  Its way into the byte has to be filled in afterwards, as that
  ;; byte state needs to know AGAIN.
  (let ((again (%nfa-state nfa :split nil -1 next)))
    ;; Reading backwards, the first byte of a character comes last, and it
    ;; is not a continuation byte, so then any high byte may follow.
    (setf (aref (nfa-next nfa) again)
          (%bytes nfa #x80 (if (nfa-backward nfa) #xFF #xBF) again))
    (%bytes nfa #x80 #xFF again)))

(defun %character (nfa ascii high next)
  "Add states that read one character, then go to NEXT.  Return the first of
them.  ASCII is a function that says which ASCII bytes are accepted.  If HIGH
is true, any character that is not ASCII is accepted too."
  (declare (type function ascii))
  ;; A newline is never accepted, as a line ends there.
  (let ((one (%nfa-state nfa :byte
                         (%byte-set (lambda (byte)
                                      (declare (type (unsigned-byte 8) byte))
                                      (and (< byte 128) (/= byte 10)
                                           (funcall ascii byte))))
                         next)))
    (if high
        (%nfa-state nfa :split nil one (%high-run nfa next))
        one)))

(defun %folds (nfa code)
  "Return the ASCII codes that CODE stands for: itself, and its other case if
NFA ignores case."
  (declare (type (integer 0 127) code))
  (if (nfa-case-fold nfa)
      (list code (char-code (char-upcase (code-char code)))
            (char-code (char-downcase (code-char code))))
      (list code)))

(defun %literal (nfa code next)
  "Add states that read the character CODE, then go to NEXT.  Return the first
of them."
  (declare (type fixnum code))
  (cond ((< code 128)
         (let ((codes (%folds nfa code)))
           ;; Ignoring case, a letter may also be a character that is not
           ;; ASCII, like the long s for s, so letters accept those too.
           (%character nfa
                       (lambda (byte)
                         (declare (type (unsigned-byte 8) byte))
                         (member byte codes))
                       (and (nfa-case-fold nfa)
                            (alpha-char-p (code-char code)))
                       next)))
        ;; We don't say which characters fold to CODE, so any will do.
        ((nfa-case-fold nfa) (%high-run nfa next))
        ;; One state for each byte of the character.  They are made from the
        ;; last one to read towards the first one.  Reading forwards that is
        ;; the last byte of the character, backwards it is the first.
        (t (loop with bytes = (code-to-utf8-bytes code (nfa-utf8 nfa))
                 for byte in (if (nfa-backward nfa)
                                 bytes
                                 (reverse bytes))
                 do (setf next (%bytes nfa byte byte next))
                 finally (return next)))))

(defconstant +ascii-classes+ (logior (ash 1 4) (ash 1 11))
  "The classes digit and xdigit, which hold ASCII characters only.")

(defun %set (nfa charset next)
  "Add states that read a character of CHARSET, then go to NEXT.  Return the
first of them."
  (declare (type re-charset charset))
  (%character nfa
              ;; Ask the set about the byte, as its lower case if the regexp
              ;; ignores case.
              (lambda (byte)
                (eq (charset-member charset
                                    (fold-code byte (nfa-case-fold nfa)
                                               (nfa-utf8 nfa))
                                    (nfa-utf8 nfa))
                    :yes))
              ;; A character that is not ASCII may be in the set if the set
              ;; is negated, has a range or a class other than those two,
              ;; or if case is ignored.  We don't look at which.
              (or (cs-negated charset)
                  (plusp (length (cs-ranges charset)))
                  (logtest (cs-class-mask charset) (lognot +ascii-classes+))
                  (nfa-case-fold nfa))
              next))

(defun %syntax (nfa class wanted next)
  "Add states that read a character in the syntax CLASS, or one that is not
in it if WANTED is nil, then go to NEXT.  Return the first of them."
  (declare (type fixnum class))
  (%character nfa
              (lambda (byte)
                (eq wanted
                    (not (not (if (= class +sword+)
                                  (word-code-p byte nil)
                                  (space-code-p byte nil))))))
              ;; We don't say whether a character that is not ASCII is in
              ;; the class, so any of them may be.
              t
              next))

;;; The tree
;;;
;;; The parsed regexp is a tree of lists.  What these functions need to know
;;; about it is that :seq and :alt hold their parts after the keyword, that
;;; :group holds its part as the third element, and that (:repeat BODY LOW
;;; HIGH) has -1 as HIGH if there is no limit.

(defun %repeatingp (node)
  "True if something in NODE may be repeated more than once."
  (declare (type list node))
  (case (first node)
    (:group (%repeatingp (third node)))
    ((:seq :alt) (some #'%repeatingp (rest node)))
    ;; Repeating at most once is no repeat, unless the body has one.
    (:repeat (let ((most (fourth node)))
               (declare (type fixnum most))
               (or (< most 0)
                   (> most 1)
                   (%repeatingp (second node)))))))

(declaim (inline regexp-repeats-p))
(defun regexp-repeats-p (regexp)
  "True if REGEXP may repeat something more than once.  Such a regexp may be
costly to try at every position."
  (declare (type compiled-regexp regexp))
  (and (%repeatingp (re-ast regexp)) t))

(defun %empty-at-p (node edge)
  "True if NODE can match the empty string at EDGE, which is :bol for the
start of a line or :eol for its end."
  (declare (type list node))
  (case (first node)
    (:seq (loop for part in (rest node)
                always (%empty-at-p part edge)))
    (:alt (loop for part in (rest node)
                thereis (%empty-at-p part edge)))
    (:group (%empty-at-p (third node) edge))
    ;; It may be read zero times, or the body may match the empty string.
    (:repeat (or (zerop (the fixnum (third node)))
                 (%empty-at-p (second node) edge)))
    ;; The assertion is the edge itself, or the same edge of the whole text.
    (:assert (or (eq (second node) edge)
                 (eq (second node) (if (eq edge :bol) :bos :eos))))
    (:empty t)))

(declaim (inline regexp-every-line-p))
(defun regexp-every-line-p (regexp)
  "True if REGEXP matches in every line there is.  That is so if it can match
the empty string at the start of a line or at the end of one, like a* or ^."
  (declare (type compiled-regexp regexp))
  (let ((ast (re-ast regexp)))
    (or (%empty-at-p ast :bol)
        (%empty-at-p ast :eol))))

(declaim (inline regexp-empty-line-p))
(defun regexp-empty-line-p (regexp)
  "True if REGEXP is ^$, which matches the empty lines and no others."
  (declare (type compiled-regexp regexp))
  (equal (re-ast regexp) '(:seq (:assert :bol) (:assert :eol))))

;;; Making the states

(defun %nfa-star (nfa body next)
  "Add states that read BODY any number of times, then go to NEXT.  Return the
first of them."
  ;; AGAIN is where we are before each round.  It either goes into BODY,
  ;; which comes back to AGAIN when it is done, or leaves for NEXT.  BODY
  ;; needs the number of AGAIN, so AGAIN is made first and its way into BODY
  ;; is filled in afterwards.
  (let ((again (%nfa-state nfa :split nil -1 next)))
    (setf (aref (nfa-next nfa) again) (%nfa-node nfa body again))
    again))

(defun %nfa-repeat (nfa body low high next)
  "Add states that read BODY from LOW to HIGH times, then go to NEXT.  HIGH is
-1 if there is no upper limit.  Return the first of the states."
  (declare (type fixnum low high))
  (if (< high 0)
      (setf next (%nfa-star nfa body next))
      ;; The copies beyond LOW are optional.  Each is a split between reading
      ;; the body and going on, and a copy that is left out goes on to the
      ;; copies after it, not to the end.  So a{0,3} is made like a?a?a?.
      (loop repeat (- high low)
            do (setf next (%nfa-state nfa :split nil
                                      (%nfa-node nfa body next) next))))
  ;; The copies that have to be there come first.
  (loop repeat low
        do (setf next (%nfa-node nfa body next)))
  next)

(defun %nfa-choice (nfa nodes next)
  "Add states that read any one of NODES, then go to NEXT.  Return the first
of them."
  (declare (type list nodes))
  ;; Each split chooses between the choices made so far and the next node.
  ;; Every node leads to NEXT.
  (let ((entry (%nfa-node nfa (first nodes) next)))
    (dolist (node (rest nodes) entry)
      (setf entry (%nfa-state nfa :split nil entry
                              (%nfa-node nfa node next))))))

(defun %nfa-node (nfa node next)
  "Add the states of NODE, followed by NEXT.  Return the first of them."
  (declare (type list node))
  (ecase (first node)
    (:char (%literal nfa (second node) next))
    (:any (%character nfa (constantly t) t next))
    (:set (%set nfa (second node) next))
    (:syntax (%syntax nfa (second node) t next))
    (:not-syntax (%syntax nfa (second node) nil next))
    ;; It takes no byte.  The DFA looks at the assertion when it gets here.
    (:assert (%nfa-state nfa :assert (second node) next))
    ;; A back-reference can be any string, so we read it as .*
    (:backref (%nfa-star nfa '(:any) next))
    (:empty next)
    (:group (%nfa-node nfa (third node) next))
    ;; The last part first, as each part needs the state that follows it.
    (:seq (loop for part in (reverse (rest node))
                do (setf next (%nfa-node nfa part next))
                finally (return next)))
    (:alt (%nfa-choice nfa (rest node) next))
    (:repeat (%nfa-repeat nfa (second node) (third node) (fourth node)
                          next))))

(defun %reversed (node)
  "Return the tree NODE as it reads from right to left."
  (declare (type list node))
  ;; The parts of a sequence come in the opposite order, and an assertion
  ;; that looks at one side now looks at the other.  Everything else reads
  ;; the same from both ends.
  (case (first node)
    (:seq (cons :seq (reverse (mapcar #'%reversed (rest node)))))
    (:alt (cons :alt (mapcar #'%reversed (rest node))))
    (:group (list :group (second node) (%reversed (third node))))
    (:repeat (list* :repeat (%reversed (second node)) (cddr node)))
    (:assert (list :assert (case (second node)
                             (:bol :eol)
                             (:eol :bol)
                             (:bos :eos)
                             (:eos :bos)
                             (:wordbeg :wordend)
                             (:wordend :wordbeg)
                             (t (second node)))))
    (t node)))

(defun build-nfa (ast case-fold utf8 &optional backward)
  "Build the automaton of the parsed regexp AST.  Return it and its first
state, or nil if it would be too large.  CASE-FOLD and UTF8 are as the regexp
was compiled.  If BACKWARD, the automaton reads from right to left."
  ;; %NFA-STATE throws here if there get to be too many states.
  (catch 'too-large
    (let ((nfa (make-nfa :case-fold (and case-fold t) :utf8 (and utf8 t)
                         :backward (and backward t))))
      ;; The match state is made first, as everything ends in it.
      (values nfa
              (%nfa-node nfa
                         (if backward (%reversed ast) ast)
                         (%nfa-state nfa :match nil -1))))))

;;; regex-nfa.cl ends here
