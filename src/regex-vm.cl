;;; regex-vm.cl --- zero-consing backtracking regexp VM over SAPs and byte vectors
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

;; A backtracking matcher that runs the instructions regex-compile.cl made
;; from a regexp.  The opcodes are those of GNU's regex, with a few more.
;;
;; It reads bytes straight from memory, either a range that a
;; `sb-sys:system-area-pointer' points at, or a byte vector kept in place
;; meanwhile, and it does not allocate while it runs.  It can read single
;; bytes or UTF-8.
;;
;; On x86-64 a regexp that the JIT could compile runs as machine code, and
;; this VM runs only when there is none, or when the machine code runs out
;; of stack.  The VM is also what defines what a regexp means.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

;;; Results that are numbers
;;
;; The functions that are called often return a fixnum, and say "no" with a
;; negative one.  That way the result needs no type test, and it is the same
;; thing that the machine code of the JIT returns in a register.  What a
;; negative number means depends on the function:
;;
;;   %MATCH-IN-SAP-RAW  -1 means no match.  -(p + 3) means no match, and that
;;                      the JIT found that no match begins at p or before it.
;;                      That is when the regexp starts with a run such as
;;                      [a-z]+, and p is where the run ended.  The JIT's -2,
;;                      for running out of stack, is handled inside it and
;;                      never gets out.
;;   %MATCH-SAP         -1 means no match.
;;   SAP-PREV-CODEPOINT -1 means the bytes before POS are not a UTF-8
;;                      character.
;;
;; The functions that other code calls return NIL instead.  SEARCH-SAP,
;; SEARCH-UB8, MATCH-SAP and MATCH-UB8 are those.

;; The stack of choices starts with this many cells, on the real stack.
(defconstant +vm-stack-size+ 256)
;; It doubles when it is full, but never past the number of cells that
;; VM-STACK-LIMIT gives.
(defvar *vm-stack-limit* (ash 1 25)
  "The most cells that the stack of choices of a match may have.  A cell is 8
bytes.  A small heap lowers the limit further.")

;; The counters are on the real stack if there are no more than this many of
;; them, else in a vector that is allocated.  The registers of the best match
;; of a POSIX search are the same, with the second number.
(defconstant +vm-small-counters+ 16)
(defconstant +vm-small-registers+ 32)

(defconstant +vm-frame-choice+ 0)
(defconstant +vm-frame-register+ 1)
(defconstant +vm-frame-counter+ 2)

(defmacro re-case (op &body clauses)
  "Like CASE on the opcode OP, but the keys are opcode names, such as
EXACTN, for the constants +RE-EXACTN+ and so on."
  (flet ((number-of (name)
           (declare (type symbol name))
           (symbol-value
              ;; Expanded also where a caller inlines the matcher.
              (find-symbol (concatenate 'string "+RE-"
                                        (string-upcase (string name)) "+")
                           :cons-re))))
    `(case ,op
       ,@(loop for (key . body) in clauses
               collect (cons (if (consp key) (mapcar #'number-of key) (number-of key))
                             body))
       (t (error "Not a regexp opcode: ~S" ,op)))))

;;; Charset & word matching helpers

(defun charset-ranges-member (ranges code)
  "True if CODE is in one of RANGES, which hold the low and high end of each
range in turn, in order.  It is a binary search."
  (declare (type fixnum-vector ranges)
           (type fixnum code)
           (optimize (speed 3) (safety 0)))
  (loop with low of-type fixnum = 0
        with high of-type fixnum = (1- (ash (length ranges) -1))
        for middle of-type fixnum = (ash (+ low high) -1)
        while (<= low high)
        do (cond ((< code (aref ranges (* 2 middle))) (setf high (1- middle)))
                 ((> code (aref ranges (1+ (* 2 middle)))) (setf low (1+ middle)))
                 (t (return t)))))

(declaim (inline vm-ascii-in-charset-p))
(defun vm-ascii-in-charset-p (charset code)
  "True if the ASCII character CODE is in CHARSET, not looking at negation."
  (declare (type re-charset charset)
           (type fixnum code)
           (optimize (speed 3) (safety 0)))
  (charset-ascii-bit-p charset code))

(defun vm-non-ascii-in-charset-p (charset code original case-fold utf8)
  "True if a character that is not ASCII is in CHARSET, not looking at
negation.  ORIGINAL is the character, and CODE is it ignoring case."
  (declare (type re-charset charset)
           (type fixnum code original)
           (optimize (speed 3) (safety 1)))
  (or (charset-ranges-member (cs-ranges charset) code)
      (and case-fold (/= code original)
           (charset-ranges-member (cs-ranges charset) original))
      (let ((mask (cs-class-mask charset)))
        (declare (type fixnum mask))
        (and (not (zerop mask))
             (loop for class of-type fixnum from 0 to 16
                   thereis (and (logbitp class mask)
                                (or (char-class-p original class utf8)
                                    (and case-fold
                                         (char-class-p code class utf8)))))))))

(declaim (inline vm-charset-matches))
(defun vm-charset-matches (charset code original case-fold utf8)
  "True if CHARSET takes a character.  ORIGINAL is the character, and CODE is
it ignoring case."
  (declare (type re-charset charset)
           (type fixnum code original)
           (optimize (speed 3) (safety 0)))
  (let ((inside (if (< code 128)
                    (vm-ascii-in-charset-p charset code)
                    (vm-non-ascii-in-charset-p charset code original case-fold utf8))))
    (if (cs-negated charset)
        (not inside)
        inside)))

;;; The character before a position, for \b, \< and \> where POS is after BEG

(defun sap-prev-codepoint (sap pos beg utf8)
  "Return the character code immediately preceding POS (>= BEG) in SAP, or -1
if it is not a UTF-8 character."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum pos beg)
           (optimize (speed 3) (safety 0)))
  (let ((b (sb-sys:sap-ref-8 sap (1- pos))))
    (declare (type (unsigned-byte 8) b))
    (if (or (not utf8) (< b 128))
        b
        (let ((from (1- pos))
              (limit (max beg (- pos 4))))
          (declare (type fixnum from limit))
          (loop while (and (> from limit)
                           (utf8-cont-p (sb-sys:sap-ref-8 sap from)))
                do (decf from))
          (multiple-value-bind (cp next) (utf8-decode-sap sap from pos)
            ;; what ends here is not a character if it is not UTF-8
            (if (and (= next pos) (> next (1+ from)))
                cp
                -1))))))

;; A byte that is not UTF-8 is no character, but for \b, \<, \> and \B it is
;; taken for a word constituent, as in GNU grep.
(declaim (inline word-or-invalid-p))
(defun word-or-invalid-p (code utf8)
  "True if CODE is a word character, or if it is negative, which means a byte
that is not UTF-8."
  (declare (type fixnum code))
  (or (< code 0) (word-code-p code utf8)))

;;; How a match runs
;;
;; PC is the instruction that runs next, and POS is where in the text the
;; match is.  Most instructions read something at POS, move POS on, and go on
;; to the next instruction, or fail if what they read is not what they want.
;;
;; An instruction that can go on in two ways, such as the start of a loop or
;; of an alternative, takes the first way and leaves the other on the stack as
;; a choice: the instruction to go on at, and the position to go on from.
;; When something fails, the matcher takes the newest choice off the stack
;; and goes on from there.  That is backtracking.  The match is a failure if
;; the stack is empty.
;;
;; The registers hold where each group begins and ends, and the counters hold
;; how many times a repeat has run.  When an instruction changes one of them
;; and there is a choice to go back to, the old value goes on the stack too, so
;; that backtracking can put it back.  With no choice there is nothing to
;; undo.
;;
;; The stack is a vector of fixnums that holds three kinds of frames, which
;; are told apart by their last cell:
;;
;;   choice    the previous choice, position, instruction, +VM-FRAME-CHOICE+
;;   register  old start, old end, register number, +VM-FRAME-REGISTER+
;;   counter   old value, counter number, +VM-FRAME-COUNTER+
;;
;; CHOICE is where the newest choice frame begins, or -1 if there is none.
;; The first cell of a choice frame leads to the one before it.

;;; VM state & stack macros

;;; Not trying a choice twice
;;
;; A pattern such as \(a+b*\)*c can fail in as many ways as there are splits of
;; a run.  Without a back-reference or a counter, how a match goes on from an
;; instruction and a position does not depend on how it got there, so where it
;; failed once it need not try again.  Remembering costs, and is done only for a
;; match that has failed often.

(defconstant +vm-memo-after+ 2000
  "Number of failures after which a match starts to remember its choices.")

(defvar *kept-stack* nil
  "A cons of the largest backtracking stack of a search, or nil.")

(defvar *kept-memo* nil
  "A cons of the bit vector of a search and the last bit set in it, or nil.")

(defun vm-stack-limit ()
  "Return the most cells that the stack of choices may grow to, which keeps it
within a quarter of the heap."
  (min (the fixnum *vm-stack-limit*)
       (floor (sb-ext:dynamic-space-size) 32)))

(defun grown-stack (stack used)
  "Return a stack with more room than STACK that begins with its first USED
cells.  It is an error if STACK may not grow."
  (declare (type fixnum-vector stack)
           (type fixnum used))
  (when (> (* 2 (length stack)) (vm-stack-limit))
    (error "Stack overflow in regexp matcher"))
  (let* ((kept *kept-stack*)
         ;; The first stack that is kept is empty, and not of fixnums.
         (bigger (if (and kept (> (length (the simple-array (car kept)))
                                  (length stack)))
                     (car kept)
                     (make-array (* 2 (length stack))
                                 :element-type 'fixnum
                                 :initial-element 0))))
    (declare (type fixnum-vector bigger))
    (when kept
      (setf (car kept) bigger))
    (replace bigger stack :end2 used)))

(defun fresh-memo ()
  "Return a bit vector with no choice in it, that of the search if it has one."
  (let ((kept *kept-memo*))
    (if (and kept (car kept))
        (let ((bits (car kept)))
          (declare (type simple-bit-vector bits))
          (fill bits 0 :end (1+ (the fixnum (cdr kept))))
          (setf (cdr kept) -1)
          bits)
        (let ((bits (make-array 4096 :element-type 'bit :initial-element 0)))
          (when kept
            (setf (car kept) bits))
          bits))))

(defun make-choice-memo (regexp)
  "Return a bit for each choice of a match of REGEXP, or nil if choices cannot
be told apart by instruction and position."
  (let ((ops (re-ops regexp)))
    (declare (type u32-vector ops))
    (and (zerop (re-counter-count regexp))
         (loop with pc of-type fixnum = 0
               while (< pc (length ops))
               for op = (re-word-op (aref ops pc))
               never (= op +re-duplicate+)
               do (incf pc (1+ (the fixnum (svref *re-opcode-extras* op)))))
         (fresh-memo))))

(defmacro with-vm-state (&body body)
  "Bind the variables of one match.  It is used inside a function that has
REGEXP, START, BEG, END, STOP and REGISTERS as arguments.  BEG and END are the
edges of the text that ^ and $ see, and nothing is read at or after STOP."
  `(let* ((ops (re-ops regexp))
          (consts (re-consts regexp))
          (case-fold (re-case-fold regexp))
          (posix (re-posix regexp))
          (utf8 (re-utf8 regexp))
          (line-delim (re-line-delim regexp))
          (multiline (re-multiline regexp))
          (groups (min (re-group-count regexp) +re-max-regnum+))
          (register-count (* 2 (1+ groups)))
          (counter-count (re-counter-count regexp))
          (first-stack (make-array +vm-stack-size+ :element-type 'fixnum :initial-element 0))
          (stack first-stack)
          (small-counters (make-array +vm-small-counters+ :element-type 'fixnum
                                                          :initial-element 0))
          (counters (if (<= counter-count +vm-small-counters+)
                        small-counters
                        (make-array counter-count :element-type 'fixnum :initial-element 0)))
          (small-registers (make-array +vm-small-registers+ :element-type 'fixnum
                                                            :initial-element 0))
          (sp 0)
          ;; where the newest choice frame begins, or -1
          (choice -1)
          (pc 0)
          (pos start)
          ;; for POSIX, the longest match so far, and where it ends
          (best-end -1)
          ;; how many times the match has failed, see +VM-MEMO-AFTER+
          (failures 0)
          (memo nil)
          (best-registers nil))
     (declare (type u32-vector ops)
              (type simple-vector consts)
              (type fixnum-vector stack counters registers)
              (type fixnum groups register-count sp choice pc pos best-end)
              (type fixnum failures)
              (type fixnum start beg end stop)
              (dynamic-extent first-stack small-counters small-registers))
     (fill registers -1 :end register-count)
     ,@body))

;; WITH-VM-STACK is made from the functions below, one for each function that
;; it defines.  Each returns the definition of a local function, to be
;; compiled where the variables of the match are.  The stack has frames of
;; choices, and of registers and counters that are to be restored.  A frame
;; has its kind as the last word.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %vm-reserve-function ()
    "Make room for SIZE more words on the stack, which grows if need be."
    '(reserve (size)
      (declare (type fixnum size))
      (when (> (+ sp size) (length stack))
        (setf stack (grown-stack stack sp)))))

  (defun %vm-push-choice-function ()
    "Leave the instruction at ADDRESS as a choice to be run from POSITION."
    '(push-choice (address position)
      (declare (type fixnum address position))
      (reserve 4)
      (setf (aref stack sp) choice
            (aref stack (+ sp 1)) position
            (aref stack (+ sp 2)) address
            (aref stack (+ sp 3)) +vm-frame-choice+
            choice sp)
      (incf sp 4)))

  (defun %vm-save-register-function ()
    "Keep the group NUMBER, to get it back if there is a choice to go to."
    '(save-register (number)
      (declare (type fixnum number))
      ;; A save of the same group on top of the stack has older values, which
      ;; are all that backtracking needs.
      (when (and (>= choice 0)
                 (not (and (= (aref stack (- sp 1)) +vm-frame-register+)
                           (= (aref stack (- sp 2)) number))))
        (reserve 4)
        (setf (aref stack sp) (aref registers (* 2 number))
              (aref stack (+ sp 1)) (aref registers (1+ (* 2 number)))
              (aref stack (+ sp 2)) number
              (aref stack (+ sp 3)) +vm-frame-register+)
        (incf sp 4))))

  (defun %vm-save-counter-function ()
    "Keep the counter NUMBER, to get it back if there is a choice to go to."
    '(save-counter (number)
      (declare (type fixnum number))
      (when (>= choice 0)
        (reserve 3)
        (setf (aref stack sp) (aref counters number)
              (aref stack (+ sp 1)) number
              (aref stack (+ sp 2)) +vm-frame-counter+)
        (incf sp 3))))

  (defun %vm-loop-found-function ()
    "True if the choices at this position have one for the instruction at
ADDRESS."
    '(loop-found-p (address)
      (declare (type fixnum address))
      (loop with frame of-type fixnum = choice
            while (and (>= frame 0) (= (aref stack (+ frame 1)) pos))
            do (when (= (aref stack (+ frame 2)) address)
                 (return t))
               (setf frame (aref stack frame)))))

  (defun %vm-triedp-function ()
    "True if the choice of this instruction at this position has been taken
before.  If not, it is marked as taken."
    '(triedp ()
      ;; was the choice of this instruction at this position taken
      (let ((key (+ (the fixnum (* (- pos start) (length ops))) pc))
            (bits memo))
        (declare (type fixnum key)
                 (type simple-bit-vector bits))
        (when (>= key (length bits))
          (let ((bigger (make-array (max (* 2 (length bits)) (1+ key))
                                    :element-type 'bit
                                    :initial-element 0)))
            (setf bits (replace bigger bits)
                  memo bits)
            (when *kept-memo*
              (setf (car *kept-memo*) bits))))
        (let ((kept *kept-memo*))
          (when (and kept (> key (the fixnum (cdr kept))))
            (setf (cdr kept) key)))
        (prog1 (= (sbit bits key) 1)
          (setf (sbit bits key) 1)))))

  (defun %vm-restore-register-function ()
    "Take a frame of a register off the stack and put the register back."
    '(restore-register ()
      (decf sp 4)
      (let ((number (aref stack (+ sp 2))))
        (setf (aref registers (* 2 number)) (aref stack sp)
              (aref registers (1+ (* 2 number))) (aref stack (+ sp 1))))))

  (defun %vm-restore-counter-function ()
    "Take a frame of a counter off the stack and put the counter back."
    '(restore-counter ()
      (decf sp 3)
      (setf (aref counters (aref stack (+ sp 1))) (aref stack sp))))

  (defun %vm-resume-choice-function ()
    "Take a frame of a choice off the stack and go on from it.  Return false
if the choice is nothing to run."
    '(resume-choice ()
      (decf sp 4)
      (let* ((address (aref stack (+ sp 2)))
             (position (aref stack (+ sp 1)))
             (word (aref ops address))
             (op (re-word-op word)))
        (setf choice (aref stack sp)
              pos position)
        (cond
          ((= op +re-no-op+) nil)
          ((= op +re-counter-loop+)
           (setf pc (+ address (re-signed-32 (aref ops (+ address 3)))))
           t)
          (t
           (when (= op +re-on-failure-jump-nastyloop+)
             (push-choice (1- address) position))
           (setf pc (+ address (re-word-operand word)))
           t)))))

  (defun %vm-backtrack-function ()
    "Take the frames off the stack until a choice can be run.  Return false
if there is none."
    '(backtrack ()
      (loop for tag of-type fixnum = (if (zerop sp)
                                         (return nil)
                                         (aref stack (1- sp)))
            do (cond ((= tag +vm-frame-register+) (restore-register))
                     ((= tag +vm-frame-counter+) (restore-counter))
                     ((resume-choice) (return t)))))))

(defmacro with-vm-stack (&body body)
  "Define the functions that change the stack and backtrack."
  `(labels (,(%vm-reserve-function)
            ,(%vm-push-choice-function)
            ,(%vm-save-register-function)
            ,(%vm-save-counter-function)
            ,(%vm-loop-found-function)
            ,(%vm-triedp-function)
            ,(%vm-restore-register-function)
            ,(%vm-restore-counter-function)
            ,(%vm-resume-choice-function)
            ,(%vm-backtrack-function))
     ,@body))

(declaim (inline %valid-run-end))
(defun %valid-run-end (utf8 sap from to)
  "TO, or where the first byte that is not UTF-8 in SAP[FROM..TO) is, when
UTF-8 is what is read."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum from to))
  (if utf8 (utf8-valid-end sap from to) to))

(defmacro with-vm-characters (&body body)
  "Define the functions that read characters at a position.  DECODE-AT returns
the code of the character and where the next one begins.  A byte that is not
UTF-8 is a character of its own, with the code -1."
  `(labels ((byte-at (position)
              (declare (type fixnum position))
              (sb-sys:sap-ref-8 sap position))
            (decode-at (position)
              (declare (type fixnum position))
              (let ((b (byte-at position)))
                (if (or (not utf8) (< b 128))
                    (values b (1+ position))
                    ;; a byte that is not UTF-8 is no character, code -1
                    (multiple-value-bind (code next)
                        (utf8-decode-sap sap position stop)
                      (declare (type fixnum code next))
                      (values (if (= next (1+ position)) -1 code) next)))))
            (folded-byte (b)
              (declare (type (unsigned-byte 8) b))
              (if (and case-fold (< b 128))
                  (aref +ascii-fold-table+ b)
                  b))
            (syntax-match-p (class code)
              (declare (type fixnum class code))
              (if (= class +sword+)
                  (word-code-p code utf8)
                  (space-code-p code utf8)))
            (newline-at-p (position)
              (declare (type fixnum position))
              (= (byte-at position) line-delim)))
     (declare (inline byte-at decode-at folded-byte syntax-match-p newline-at-p))
     ,@body))

;; WITH-VM-STRINGS is made from the functions below.  The ones that end in
;; -CLAUSE make a clause of the COND of LITERAL-END, for one way to compare,
;; and the ones that end in -FORM or -FORMS make a part of GROUP-END.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %vm-exact-literal-clause ()
    "The clause for a literal that is compared byte by byte, as it is."
    '(;; Compare eight bytes at a time, then four, then one.
      (not case-fold)
      (when (> (+ pos length) stop)
        (return-from literal-end -1))
      (sb-sys:with-pinned-objects (literal)
        (let ((lsap (sb-sys:vector-sap literal))
              (i 0))
          (declare (type fixnum i))
          (loop while (<= (+ i 8) length)
                do (unless (= (sb-sys:sap-ref-64 sap (+ pos i))
                              (sb-sys:sap-ref-64 lsap i))
                     (return-from literal-end -1))
                   (incf i 8))
          (when (<= (+ i 4) length)
            (unless (= (sb-sys:sap-ref-32 sap (+ pos i))
                       (sb-sys:sap-ref-32 lsap i))
              (return-from literal-end -1))
            (incf i 4))
          (loop while (< i length)
                do (unless (= (sb-sys:sap-ref-8 sap (+ pos i))
                              (sb-sys:sap-ref-8 lsap i))
                     (return-from literal-end -1))
                   (incf i))
          (+ pos length)))))

  (defun %vm-ascii-literal-clause ()
    "The clause for a literal of ASCII, which is compared in lower case."
    '(;; The literal is all ASCII, and kept in lower case, so
      ;; the text is brought to lower case byte by byte.
      (or (not utf8) (every (lambda (b) (< b 128)) literal))
      (when (> (+ pos length) stop)
        (return-from literal-end -1))
      (dotimes (i length (+ pos length))
        (unless (= (folded-byte (byte-at (+ pos i)))
                   (aref literal i))
          (return-from literal-end -1)))))

  (defun %vm-utf8-literal-clause ()
    "The clause for a literal that has a character that is not ASCII."
    '(t
      ;; The literal has a character that is not ASCII.  That
      ;; may take other bytes in the other case, so we read
      ;; characters and compare them in lower case.
      (sb-sys:with-pinned-objects (literal)
        (loop with lit-sap = (sb-sys:vector-sap literal)
              with li of-type fixnum = 0
              with si of-type fixnum = pos
              while (< li length)
              do (when (>= si stop)
                   (return-from literal-end -1))
                 (let ((lb (aref literal li))
                       (sb (byte-at si)))
                   (if (and (< lb 128) (< sb 128))
                       (progn
                         (unless (= (folded-byte sb) lb)
                           (return-from literal-end -1))
                         (incf li)
                         (incf si))
                       (multiple-value-bind (lcp next-li)
                           (if (< lb 128)
                               (values lb (1+ li))
                               (utf8-decode-sap lit-sap li length))
                         (multiple-value-bind (scp next-si)
                             (decode-at si)
                           (when (< scp 0)
                             (return-from literal-end -1))
                           (unless (= (fold-code scp t t)
                                      (fold-code lcp t t))
                             (return-from literal-end -1))
                           (setf li next-li
                                 si next-si)))))
              finally (return si)))))

  (defun %vm-literal-end-function ()
    "LITERAL-END of a LITERAL: where it ends if it matches at POS, or -1."
    `(literal-end (literal)
      (declare (type ub8-vector literal))
      (let ((length (length literal)))
        (declare (type fixnum length))
        (cond
          ,(%vm-exact-literal-clause)
          ,(%vm-ascii-literal-clause)
          ,(%vm-utf8-literal-clause)))))

  (defun %vm-group-end-folded-form ()
    "The code of GROUP-END for the characters of UTF-8 in both cases."
    '(when (and case-fold utf8)
      ;; a character may take other bytes in the other case
      (loop with gi of-type fixnum = first
            with si of-type fixnum = pos
            while (< gi last)
            do (when (>= si stop)
                 (return-from group-end -1))
               (multiple-value-bind (gcp gnext) (decode-at gi)
                 (multiple-value-bind (scp snext) (decode-at si)
                   (declare (type fixnum gcp gnext scp snext))
                   (unless (if (or (< gcp 0) (< scp 0))
                               (and (< gcp 0) (< scp 0)
                                    (= (byte-at gi) (byte-at si)))
                               (= (fold-code gcp t t)
                                  (fold-code scp t t)))
                     (return-from group-end -1))
                   (setf gi gnext
                         si snext)))
            finally (return-from group-end si))))

  (defun %vm-group-end-bytes-forms ()
    "The forms of GROUP-END that compare the bytes of the group."
    '((when (> (+ pos length) stop)
        (return-from group-end -1))
      (if case-fold
          (dotimes (i length (+ pos length))
            (unless (= (folded-byte (byte-at (+ pos i)))
                       (folded-byte (byte-at (+ first i))))
              (return-from group-end -1)))
          (dotimes (i length (+ pos length))
            (unless (= (byte-at (+ pos i)) (byte-at (+ first i)))
              (return-from group-end -1))))))

  (defun %vm-group-end-function ()
    "GROUP-END of a NUMBER: where the text of the group matches at POS, or -1.
A group that has not matched fails."
    `(group-end (number)
      (declare (type fixnum number))
      (let* ((first (aref registers (* 2 number)))
             (last (aref registers (1+ (* 2 number))))
             (length (max 0 (- last first))))
        (declare (type fixnum first last length))
        (when (or (< first 0) (< last 0))
          (return-from group-end -1))
        ,(%vm-group-end-folded-form)
        ,@(%vm-group-end-bytes-forms)))))

(defmacro with-vm-strings (&body body)
  "Define LITERAL-END and GROUP-END, which return where a string matched at POS
ends, or -1 if it does not match."
  `(labels (,(%vm-literal-end-function)
            ;; A back-reference: the text has to be what group NUMBER
            ;; matched.  A group that has not matched fails.
            ,(%vm-group-end-function))
     ,@body))

(defmacro with-vm-conditions (&body body)
  "Define the tests of the assertions, such as ^ and \\b, at POS."
  `(labels ((word-before-p ()
              (word-or-invalid-p (sap-prev-codepoint sap pos beg utf8) utf8))
            (word-here-p ()
              (multiple-value-bind (cp next) (decode-at pos)
                (declare (ignore next))
                (word-or-invalid-p cp utf8)))
            (line-start-p ()
              (or (= pos beg) (and multiline (newline-at-p (1- pos)))))
            (line-end-p ()
              (or (= pos end) (and multiline (newline-at-p pos))))
            (word-boundary-p ()
              (cond ((= pos beg) (and (< pos stop) (word-here-p)))
                    ((= pos end) (word-before-p))
                    (t (not (eq (word-before-p) (word-here-p))))))
            (word-start-p ()
              (and (< pos stop)
                   (word-here-p)
                   (or (= pos beg) (not (word-before-p)))))
            (word-end-p ()
              (and (/= pos beg)
                   (word-before-p)
                   (or (= pos end) (not (word-here-p))))))
     (declare (inline line-start-p line-end-p))
     ,@body))

(defmacro with-vm-results (&body body)
  "Define what happens when the match ends, and the test of a counted loop."
  `(labels (;; Set the first two registers to the whole match, and forget a
            ;; group that has only a start or only an end.
            (finish (last)
              (declare (type fixnum last))
              (setf (aref registers 0) start
                    (aref registers 1) last)
              (loop for i of-type fixnum from 1 to groups
                    do (when (or (< (aref registers (* 2 i)) 0)
                                 (< (aref registers (1+ (* 2 i))) 0))
                         (setf (aref registers (* 2 i)) -1
                               (aref registers (1+ (* 2 i))) -1)))
              last)
            ;; Give back the longest match that was kept.
            (best ()
              (replace registers best-registers :end2 register-count)
              (finish best-end))
            ;; Remember this match if it is longer than the others so far.
            (keep-if-longest ()
              (when (> pos best-end)
                (setf best-end pos
                      best-registers
                      (or best-registers
                          (if (<= register-count +vm-small-registers+)
                              small-registers
                              (make-array register-count :element-type 'fixnum))))
                (replace best-registers registers :end1 register-count)))
            ;; The match reached the end of the regexp.  Return where it ends,
            ;; or nil if the matcher is to go on looking.  Normally the first
            ;; match found is the one.  For POSIX it is the longest, so a match
            ;; is kept and the other choices are tried, unless it reaches STOP,
            ;; which signals no match is longer.  When no choice is left the
            ;; longest of the kept matches is returned.
            (match-end-here ()
              (cond ((or (not posix) (= pos stop))
                     (finish pos))
                    ((>= choice 0)
                     (keep-if-longest)
                     nil)
                    ((and best-registers (not (> pos best-end)))
                     (best))
                    (t
                     (finish pos))))
            ;; Where a counted loop goes on, such as for a{2,5}.  Into the
            ;; body if it has run fewer than the least number of times.  Out
            ;; if it has run the most, or if the last round read nothing.
            ;; Else it may do either: go into the body, and leave the exit
            ;; as a choice.
            ;; Whether the choice of the instruction at PC would fail at
            ;; once, as its guard does not have the byte at POS.
            (ruled-out-p ()
              (let ((guard (svref (re-guards regexp) pc)))
                (declare (type (or null (simple-array (unsigned-byte 8) (256)))
                               guard))
                (and guard
                     (or (>= pos stop)
                         (zerop (aref guard (byte-at pos)))))))
            (counter-loop-target (number)
              (declare (type fixnum number))
              (let ((count (aref counters number))
                    (minimum (re-signed-32 (aref ops (+ pc 1))))
                    (maximum (re-signed-32 (aref ops (+ pc 2))))
                    (exit (+ pc (re-signed-32 (aref ops (+ pc 3))))))
                (declare (type fixnum count minimum maximum exit))
                (cond ((< count minimum) (+ pc 4))
                      ((and (>= maximum 0) (>= count maximum)) exit)
                      ((loop-found-p pc) exit)
                      (t (push-choice pc pos)
                         (+ pc 4))))))
     ,@body))

;; VM-DISPATCH is made from the functions below.  Each of those that end in
;; -CLAUSES returns clauses of the RE-CASE of the instructions, for the
;; instructions that are alike.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %vm-text-clauses ()
    "The clauses of the end of the regexp, and of the instructions that read
one character or a string."
    '((no-op (incf pc))
      ;; The end of the regexp.
      (succeed
       (let ((last (match-end-here)))
         (if last
             (return-from match last)
             (go fail))))
      ;; A string, which is in the constants.
      (exactn (take-to (literal-end (svref consts operand))))
      ;; A back-reference to the group OPERAND.
      (duplicate (take-to (group-end operand)))
      ;; Any one character.
      (anychar
       (when (>= pos stop) (go fail))
       (multiple-value-bind (cp next-pos) (decode-at pos)
         (when (< cp 0) (go fail))
         (setf pos next-pos))
       (incf pc))
      ;; One character of the set that is in the constants.
      (charset
       (when (>= pos stop) (go fail))
       (let ((charset (svref consts operand)))
         (multiple-value-bind (cp next-pos) (decode-at pos)
           (when (< cp 0) (go fail))
           (let ((folded (fold-code cp case-fold utf8)))
             (unless (vm-charset-matches charset folded cp case-fold utf8)
               (go fail)))
           (setf pos next-pos)
           (incf pc))))
      ;; One character in the syntax class OPERAND, such as \w, or
      ;; one that is not, for NOTSYNTAXSPEC.
      (syntaxspec
       (when (>= pos stop) (go fail))
       (multiple-value-bind (cp next-pos) (decode-at pos)
         (unless (and (>= cp 0) (syntax-match-p operand cp)) (go fail))
         (setf pos next-pos)
         (incf pc)))
      (notsyntaxspec
       (when (>= pos stop) (go fail))
       (multiple-value-bind (cp next-pos) (decode-at pos)
         (when (or (< cp 0) (syntax-match-p operand cp)) (go fail))
         (setf pos next-pos)
         (incf pc)))))

  (defun %vm-skip-charset-clause ()
    "The clause of SKIP-CHARSET, which takes the characters of a set."
    '(;; A set.  It looks for the first byte that is not in it with
      ;; SIMD, when the set is of a kind that can be done that way,
      ;; and else character by character.
      skip-charset
      (let* ((charset (the re-charset (svref consts operand)))
             (kind (cs-skip-kind charset)))
        (when (< pos stop)
          (case kind
            (:byte
             (let ((hit (simd-find-u8-sap-forward
                         sap pos stop (cs-skip-byte charset))))
               (declare (type fixnum hit))
               (setf pos (%valid-run-end utf8 sap pos
                                         (if (< hit 0) stop hit)))))
            (:lut
             (let ((hit (simd-find-ascii-lut-sap-forward
                         sap pos stop (cs-skip-lut-wide charset))))
               (declare (type fixnum hit))
               (setf pos (%valid-run-end utf8 sap pos
                                         (if (< hit 0) stop hit)))))
            (:lut-or-nonascii
             (let ((hit (simd-find-ascii-lut-or-nonascii-sap-forward
                         sap pos stop (cs-skip-lut-wide charset))))
               (declare (type fixnum hit))
               (setf pos (if (< hit 0) stop hit))))
            (t
             (loop while (< pos stop)
                   do (multiple-value-bind (cp next-pos) (decode-at pos)
                        (when (< cp 0) (return))
                        (let ((folded (fold-code cp case-fold utf8)))
                          (unless (vm-charset-matches
                                   charset folded cp case-fold utf8)
                            (return)))
                        (setf pos next-pos)))))))
      (incf pc)))

  (defun %vm-skip-syntax-clauses ()
    "The clauses of SKIP-SYNTAX and SKIP-NOTSYNTAX, which take the characters
of a syntax class, or those that are not in it."
    '(;; A syntax class, or what is not in it for SKIP-NOTSYNTAX.
      ;; SIMD finds the first ASCII byte outside of it, or the first
      ;; byte that is not ASCII, which has to be looked at.
      (skip-syntax
       (when (< pos stop)
         (let* ((lut (if (= operand +sword+)
                         *word-stop-lut-wide*
                         *space-stop-lut-wide*))
                (hit (simd-find-ascii-lut-or-nonascii-sap-forward
                      sap pos stop lut)))
           (declare (type fixnum hit))
           (setf pos (if (< hit 0) stop hit))
           (when utf8
             (loop while (< pos stop)
                   do (multiple-value-bind (cp next-pos) (decode-at pos)
                        (unless (syntax-match-p operand cp) (return))
                        (setf pos next-pos))))))
       (incf pc))
      (skip-notsyntax
       (when (< pos stop)
         (let ((lut (if (= operand +sword+)
                        *notword-stop-lut-wide*
                        *notspace-stop-lut-wide*)))
           (if utf8
               (let ((hit (simd-find-ascii-lut-or-nonascii-sap-forward
                           sap pos stop lut)))
                 (declare (type fixnum hit))
                 (setf pos (if (< hit 0) stop hit))
                 (loop while (< pos stop)
                       do (multiple-value-bind (cp next-pos) (decode-at pos)
                            (when (or (< cp 0) (syntax-match-p operand cp))
                              (return))
                            (setf pos next-pos))))
               (let ((hit (simd-find-ascii-lut-sap-forward sap pos stop lut)))
                 (declare (type fixnum hit))
                 (setf pos (if (< hit 0) stop hit))))))
       (incf pc))))

  (defun %vm-skip-clauses ()
    "The clauses of the four skip instructions.  They take as many characters
as they can in one go, and leave no choice behind.  They replace a loop over
one character, such as .* or [a-z]*, where what follows the loop can never
start with a character the loop could take, so giving characters back could
not help."
    `(;; This is .*, which reads up to STOP.
      (skip-anychar
       (setf pos (if utf8 (utf8-valid-end sap pos stop) stop))
       (incf pc))
      ,(%vm-skip-charset-clause)
      ,@(%vm-skip-syntax-clauses)))

  (defun %vm-group-and-assertion-clauses ()
    "The clauses of the instructions of a group, and of the assertions."
    '(;; The start and end of the group OPERAND.
      (start-memory
       (save-register operand)
       (setf (aref registers (* 2 operand)) pos)
       (incf pc))
      (stop-memory
       (setf (aref registers (1+ (* 2 operand))) pos)
       (incf pc))
      ;; Assertions.  They read nothing, and fail if they do not hold.
      (begline (require-that (line-start-p)))
      (endline (require-that (line-end-p)))
      (begbuf (require-that (= pos beg)))
      (endbuf (require-that (= pos end)))
      (wordbound (require-that (word-boundary-p)))
      (notwordbound (require-that (not (word-boundary-p))))
      (wordbeg (require-that (word-start-p)))
      (wordend (require-that (word-end-p)))))

  (defun %vm-choice-clauses ()
    "The clauses of the jumps, of the choices and of the counted loops."
    '(;; Go to the instruction OPERAND after this one.
      (jump (incf pc operand))
      ;; Go on with the next instruction, and leave the instruction
      ;; OPERAND after this one as a choice.  This is how an
      ;; alternative or a ? is run.
      (on-failure-jump
       (unless (ruled-out-p)
         (when (and memo (triedp))
           (go fail))
         (push-choice pc pos))
       (incf pc))
      ;; The same, for the start of a loop whose body may read
      ;; nothing.  If this instruction already made a choice at this
      ;; position, the loop has gone round without reading anything,
      ;; and it leaves by jumping instead of going round again.
      (on-failure-jump-loop
       (cond ((loop-found-p pc)
              (incf pc operand))
             ((and memo (triedp))
              (go fail))
             (t
              (push-choice pc pos)
              (incf pc))))
      (on-failure-jump-nastyloop
       (unless (loop-found-p (1- pc))
         (when (and memo (triedp))
           (go fail))
         (push-choice pc pos))
       (incf pc))
      ;; A counted loop such as a{2,5}.  A counter is set to zero,
      ;; and goes up by one in each round.  COUNTER-LOOP decides
      ;; whether to run another round.
      (counter-reset
       (save-counter operand)
       (setf (aref counters operand) 0)
       (incf pc))
      (counter-loop
       (setf pc (counter-loop-target operand)))
      (counter-next
       (save-counter operand)
       (incf (aref counters operand))
       (incf pc (re-signed-32 (aref ops (+ pc 1)))))))

  (defun %vm-fail-forms ()
    "The code after the tag FAIL, which backtracks."
    '(;; Backtrack.  There is a match to give back if the POSIX search
      ;; has kept one.
      (when (= (incf failures) +vm-memo-after+)
        (setf memo (make-choice-memo regexp)))
      (if (backtrack)
          (go next)
          (return-from match (if best-registers (best) -1))))))

(defmacro vm-dispatch ()
  "Run the instructions from PC until the match ends.  Return where it ends,
or -1.  The tag NEXT runs the next instruction, and the tag FAIL backtracks."
  `(block match
     (macrolet ((require-that (test)
                  `(progn (unless ,test (go fail))
                          (incf pc)))
                (take-to (end-form)
                  `(let ((to ,end-form))
                     (declare (type fixnum to))
                     (when (< to 0) (go fail))
                     (setf pos to)
                     (incf pc))))
       (tagbody
        next
          (let* ((word (aref ops pc))
                 (op (re-word-op word))
                 (operand (re-word-operand word)))
            (declare (type fixnum op operand))
            (re-case op
              ,@(%vm-text-clauses)
              ,@(%vm-skip-clauses)
              ,@(%vm-group-and-assertion-clauses)
              ,@(%vm-choice-clauses))
            (go next))
        fail
          ,@(%vm-fail-forms)))))

(defmacro vm-body ()
  "Run one match, where the macros above bind the variables and the functions."
  `(with-vm-state
     (with-vm-stack
       (with-vm-characters
         (with-vm-strings
           (with-vm-conditions
             (with-vm-results
               (vm-dispatch))))))))

;;; Entry points over SAP and UB8-VECTOR

(declaim (inline %match-in-sap-raw))
(defun %match-in-sap-raw (regexp sap start beg end stop registers)
  "Match REGEXP at START in SAP[BEG..END), bounded by STOP.  Return where the
match ends, -1 if there is none, or -(P + 3) if the JIT has found that there
is none, and that none begins at P or before it either.  The machine code of
the JIT runs the match if there is any, else the VM."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start beg end stop)
           (type fixnum-vector registers)
           (optimize (speed 3) (safety 0)))
  #+x86-64
  (let ((jit (re-jit-sap regexp)))
    (when jit
      (let ((res (sb-sys:with-pinned-objects (registers)
                   (%call-regex-jit jit sap start beg end stop
                                    (sb-sys:vector-sap registers)))))
        (declare (type fixnum res))
        (unless (= res -2)
          (when (>= res 0)
            (setf (aref registers 0) start
                  (aref registers 1) res))
          (return-from %match-in-sap-raw res)))))
  (vm-body))

(declaim (ftype (function (t t t t t t t) (values fixnum &optional))
                %match-sap))
(defun %match-sap (regexp sap start beg end stop registers)
  "Match REGEXP at START in SAP[BEG..END), bounded by STOP.  Return where the
match ends, or -1 if there is none.  MATCH-SAP returns nil instead of -1."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start beg end stop)
           (type fixnum-vector registers)
           (optimize (speed 3) (safety 0)))
  (let ((res (%match-in-sap-raw regexp sap start beg end stop registers)))
    (declare (type fixnum res))
    (if (>= res 0) res -1)))

(declaim (ftype (function (t t t t t t t) (values (or null fixnum) &optional))
                match-sap))
(defun match-sap (regexp sap start beg end stop registers)
  "Match REGEXP at START in SAP[BEG..END), bounded by STOP.  Return where the
match ends, or nil if there is none."
  (let ((end-of-match (%match-sap regexp sap start beg end stop registers)))
    (declare (type fixnum end-of-match))
    (and (>= end-of-match 0) end-of-match)))

(declaim (inline fastmap-has-p))
(defun fastmap-has-p (code lo hi others case-fold utf8)
  "True if a match may begin with the character CODE.  LO and HI have a bit
for each ASCII code, from 0 and from 64, and OTHERS says whether a character
that is not ASCII may."
  (declare (type fixnum code)
           (type (unsigned-byte 64) lo hi)
           (optimize (speed 3) (safety 0)))
  (when (and case-fold (>= code 128))
    (setf code (fold-code code t utf8)))
  (cond ((< code 0) nil)
        ((< code 64) (logbitp code lo))
        ((< code 128) (logbitp (- code 64) hi))
        (t others)))

(defconstant +required-least+ 256
  "The length of a search below which a required string is not looked for.")

(defun required-missing-p (regexp sap low stop)
  "True if the string every match of REGEXP has is not in SAP[LOW..STOP)."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum low stop))
  (let ((required (re-required regexp)))
    (and required
         (>= (- stop low) +required-least+)
         (let* ((literal (the ub8-vector (pf-lit required)))
                (to (- (1+ stop) (length literal))))
           (or (>= low to)
               (< (the fixnum
                       (simd-find-pf-literal-sap-forward
                        sap low to literal (pf-rare-a required)
                        (pf-rare-b required) (pf-case-fold required)))
                  0))))))

(defun plain-string-p (regexp)
  "True if REGEXP matches one string and nothing else."
  (declare (type compiled-regexp regexp))
  (let ((ops (loop with ops of-type u32-vector = (re-ops regexp)
                   with pc of-type fixnum = 0
                   while (< pc (length ops))
                   for op of-type fixnum = (re-word-op (aref ops pc))
                   unless (= op +re-no-op+)
                     collect op
                   do (incf pc (1+ (the fixnum (svref *re-opcode-extras* op)))))))
    (equal ops (list +re-exactn+ +re-succeed+))))

(declaim (inline required-string-p))
(defun required-string-p (regexp)
  "True if REGEXP has a string, or one of several, that every match has."
  (declare (type compiled-regexp regexp))
  (and (or (member (pf-kind (re-prefilter regexp))
                   '(:literal :lead-cs-literal :teddy))
           (re-required regexp))
       t))

(defun required-string-position (regexp sap from stop)
  "Return where the string, or one of the strings, that every match of REGEXP
has next begins in SAP[FROM..STOP), STOP if nowhere, or NIL if REGEXP has no
such string."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from stop))
  (let* ((prefilter (re-prefilter regexp))
         (kind (pf-kind prefilter))
         (pf (if (member kind '(:literal :lead-cs-literal :teddy))
                 prefilter
                 (re-required regexp))))
    (cond ((not pf) nil)
          ((eq kind :lead-cs-literal)
           (let ((found (if (< from stop)
                            (the fixnum
                                 (%candidate-lead-forward pf sap from (1- stop) stop))
                            -1)))
             (declare (type fixnum found))
             (if (< found 0) stop found)))
          ((eq kind :teddy)
           (let ((found (the fixnum
                             (simd-find-teddy-sap-forward
                              sap from stop (pf-lit pf) (pf-teddy-wide0 pf)
                              (pf-teddy-wide1 pf) (pf-teddy-min-len pf)
                              (pf-case-fold pf)
                              (pf-teddy-wide2 pf) (pf-teddy-by-first pf)))))
             (if (< found 0) stop found)))
          (t
           (let* ((literal (the ub8-vector (pf-lit pf)))
                  (to (- (1+ stop) (length literal)))
                  (found (if (< from to)
                             (the fixnum
                                  (simd-find-pf-literal-sap-forward
                                   sap from to literal (pf-rare-a pf)
                                   (pf-rare-b pf) (pf-case-fold pf)))
                             -1)))
             (declare (type fixnum to found))
             (if (< found 0) stop found))))))

(declaim (inline %past-run))
(defun %past-run (run sap position stop)
  "The next position to try after a match failed at POSITION: past the run of
bytes of RUN there, if it is in one."
  (declare (type (or null simple-bit-vector) run)
           (type sb-sys:system-area-pointer sap)
           (type fixnum position stop))
  (let ((next (1+ position)))
    (declare (type fixnum next))
    (when (and run
               (< position stop)
               (= 1 (sbit run (sb-sys:sap-ref-8 sap position))))
      (loop while (and (< next stop)
                       (= 1 (sbit run (sb-sys:sap-ref-8 sap next))))
            do (incf next)))
    next))

(declaim (inline %next-start))
(defun %next-start (run sap utf8 position stop)
  "The next position to try after POSITION: past its run of RUN, or else past
its character, as no match begins within one."
  (declare (type (or null simple-bit-vector) run)
           (type sb-sys:system-area-pointer sap)
           (type fixnum position stop))
  (if (and utf8
           (< position stop)
           (>= (sb-sys:sap-ref-8 sap position) 128))
      (nth-value 1 (utf8-decode-sap sap position stop))
      (%past-run run sap position stop)))

(declaim (inline %search-by-prefilter))
(defun %search-by-prefilter (regexp sap start limit beg end stop registers)
  "SEARCH-SAP for a regexp that has a string, or a few, that a match begins
with or contains.  A SIMD search for it gives the positions to try."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start limit beg end stop)
           (type fixnum-vector registers)
           (optimize (speed 3) (safety 0)))
  (let ((forward (<= start limit))
        (run (re-lead-run regexp))
        (utf8 (re-utf8 regexp))
        (position start))
    (declare (type fixnum position))
    (loop
      (let ((candidate (prefilter-candidate-sap
                        regexp sap position limit beg end stop)))
        (declare (type fixnum candidate))
        (when (< candidate 0)
          (return nil))
        (let ((m (%match-in-sap-raw regexp sap candidate beg end stop
                                    registers)))
          (declare (type fixnum m))
          (when (>= m 0)
            (return candidate))
          ;; Where to go on.  Backwards, one before.  Forwards, after the
          ;; run that the JIT found, or else after the character, or
          ;; the run of bytes the regexp starts with.
          (setf position (cond ((not forward) (1- candidate))
                               ((<= m -3) (- -2 m))
                               (t (%next-start run sap utf8
                                               candidate stop))))
          (when (if forward (> position limit) (= candidate limit))
            (return nil)))))))

(declaim (inline %search-by-fastmap))
(defun %search-by-fastmap (regexp sap start limit beg end stop registers)
  "SEARCH-SAP for a regexp that has no string to look for.  A table of the
characters that a match can begin with rules out the other positions."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start limit beg end stop)
           (type fixnum-vector registers)
           (optimize (speed 3) (safety 0)))
  (let ((forward (<= start limit))
        (run (re-lead-run regexp))
        (utf8 (re-utf8 regexp))
        (lo (re-fastmap-lo regexp))
        (hi (re-fastmap-hi regexp))
        (others (re-fastmap-non-ascii regexp))
        (case-fold (re-case-fold regexp))
        (anywhere (re-can-be-null regexp))
        (position start))
    (declare (type (unsigned-byte 64) lo hi)
             (type fixnum position))
    (loop
      (let ((tried (and (or anywhere
                            (= position end)
                            (let ((b (sb-sys:sap-ref-8 sap position)))
                              (if (or (not utf8) (< b 128))
                                  (fastmap-has-p b lo hi others
                                                 case-fold utf8)
                                  (multiple-value-bind (cp next)
                                      (utf8-decode-sap sap position stop)
                                    (declare (ignore next))
                                    (fastmap-has-p cp lo hi others
                                                   case-fold utf8)))))
                        t)))
        (when (and tried
                   (>= (%match-sap regexp sap position beg end stop
                                   registers)
                       0))
          (return position))
        (when (= position limit)
          (return nil))
        (setf position (cond ((not forward) (1- position))
                             (t (%next-start (and tried run) sap utf8
                                             position stop))))
        (when (and forward (> position limit))
          (return nil))))))

(defun search-sap (regexp sap start limit beg end stop registers)
  "Search SAP for a match of REGEXP, trying the positions from START to LIMIT,
and going backwards if LIMIT is before START.  Return where the match starts,
or nil if there is none.  BEG, END, STOP and REGISTERS are as for MATCH-SAP."
  (declare (type compiled-regexp regexp)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start limit beg end stop)
           (type fixnum-vector registers)
           (optimize (speed 3) (safety 0)))
  (when (required-missing-p regexp sap (min start limit) stop)
    (return-from search-sap nil))
  (let (;; the start positions share one stack and one record of choices
        (*kept-stack* (list #()))
        (*kept-memo* (cons nil -1)))
    (declare (dynamic-extent *kept-stack* *kept-memo*))
    (if (eq (pf-kind (re-prefilter regexp)) :none)
        (%search-by-fastmap regexp sap start limit beg end stop registers)
        (%search-by-prefilter regexp sap start limit beg end stop registers))))

(defun make-regexp-registers (regexp)
  "Allocate a register vector sized for REGEXP's capture groups."
  (declare (type compiled-regexp regexp))
  (let ((groups (min (re-group-count regexp) +re-max-regnum+)))
    (make-array (* 2 (1+ groups)) :element-type 'fixnum :initial-element -1)))

(defun match-ub8 (regexp octets start beg end stop registers)
  "Call MATCH-SAP on OCTETS, which are kept in place meanwhile."
  ;; The SAP is boxed to be passed to the matcher, which is a full call.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (declare (type compiled-regexp regexp)
           (type ub8-vector octets)
           (type fixnum start beg end stop)
           (type fixnum-vector registers))
  (sb-sys:with-pinned-objects (octets)
    (match-sap regexp (sb-sys:vector-sap octets) start beg end stop registers)))

(defun search-ub8 (regexp octets start limit beg end stop registers)
  "Call SEARCH-SAP on OCTETS, which are kept in place meanwhile."
  ;; The SAP is boxed to be passed to the matcher, which is a full call.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (declare (type compiled-regexp regexp)
           (type ub8-vector octets)
           (type fixnum start limit beg end stop)
           (type fixnum-vector registers))
  (sb-sys:with-pinned-objects (octets)
    (search-sap regexp (sb-sys:vector-sap octets) start limit beg end stop registers)))

;;; regex-vm.cl ends here
