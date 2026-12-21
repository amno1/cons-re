;;; regex-dfa.cl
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

;;; A lazy DFA that finds the next line a regexp may match.  States are made
;;; when the input first reaches them, and kept in a table of fixed size.
;;;
;;; The ideas come from GNU's dfa.c, which scans many lines at once and leaves
;;; what it cannot settle to another engine, and from the lazy DFA of Rust's
;;; regex-automata, which clears its states when they no longer fit and sees a
;;; match one byte late, so that the byte after it can decide $ and \b.

;;; Code:

(in-package #:cons-re)

(declaim (optimize (speed 3) (safety 1)))

(defconstant +dfa-table-size+ (ash 1 19) ;; 2 MiB
  "Max number of entries in a transition table.")

(defconstant +dfa-first-size+ 4096
  "The initial number of entries in a transition table.")

;; The DFA scans a long line in windows. The first window is 512 bytes. Each
;; window that finds no match doubles the next one, up to 64 KiB. When a window
;; finds a match, the size goes back to 512, because matches tend to come in
;; groups and a big window would waste work. So the constant is the starting
;; size, and also the size after a match.
(defconstant +dfa-first-window+ 512
  "Bytes in the first searh window, and in the one after a match.")

(defconstant +dfa-last-window+ (* 64 1024)
  "Bytes in the largest window; split into four parts scanned in turn.")

(defconstant +dfa-unknown+ 0)
(defconstant +dfa-match+ 1)

;; Offsets 0 and 1 are taken by the two special values in the table. 0 is
;; +dfa-unknown+, which means "this transition hasn't been computed yet". 1 is
;; +dfa-match+, which means "this transition finds a match". A transition holds
;; either one of those or the entry of the state it goes to. If the first row's
;; entry is 0, it is an uncomputed transition. The offset therefore starts at 2,
;; and %add-row makes each entry 2 + row number * width. %entry-row subtracts
;; the 2 again.
(defstruct (line-dfa (:conc-name dfa-) (:copier nil)
                     (:constructor %make-line-dfa))
  "The states made so far.  Each state is a row of TABLE, and is identified
by the offset of its row plus two."
  (nfa nil :type nfa)
  (start 0 :type fixnum)
  ;; a match found in an ASCII line is one the engine would find
  (exact nil :type boolean)
  ;; bytes that no state tells apart share a column
  (classes (make-array 256 :element-type '(unsigned-byte 8))
   :type (simple-array (unsigned-byte 8) (256)))
  (width 1 :type (integer 1 256))
  (table (make-array 0 :element-type '(unsigned-byte 32))
   :type u32-vector)
  (limit +dfa-table-size+ :type fixnum)
  ;; how far to look at a time, more the longer nothing has matched
  (window +dfa-first-window+ :type fixnum)
  ;; for each row: the context, then the automaton's states
  (rows (make-array 64 :adjustable t :fill-pointer 0) :type growable-vector)
  (numbers (make-hash-table :test 'equal) :type hash-table)
  ;; bytes scanned and states made since the table was last cleared
  (scanned 0 :type fixnum)
  (clears 0 :type fixnum)
  ;; immutable 64-bit Glushkov NFA used directly for exploding patterns or on overflow
  (glushkov nil :type (or null glushkov-nfa))
  (glushkov-active nil :type boolean))

;;; Byte classes

(declaim (inline %byte-context))
(defun %byte-context (byte)
  "Wheter BYTE is :newline, :high, :word or :other."
  (declare (type (unsigned-byte 8) byte))
  (cond ((= byte 10) :newline)
        ((>= byte 128) :high)
        ((word-code-p byte nil) :word)
        (t :other)))

;; The test has two parts:
;;
;; Context. Both bytes must have the same context: newline, high byte, word
;; character or other. The assertions \b, ^ and $ can see this.  Byte
;; sets. Every :byte state of the NFA must accept both bytes or reject both.
;;
;; With a|b, for example, a and b are different bytes, but the regexp can't tell
;; x from y. So x and y share a column in the DFA table, and the table stays
;; small. Here a and b get different columns, and so do x and y, because the
;; regexp treats them differently from a and b.
(defun %same-column-p (nfa byte other)
  "True if NFA cannot differentiate BYTE from OTHER."
  (declare (type nfa nfa)
           (type (unsigned-byte 8) byte other))
  (and (eq (%byte-context byte) (%byte-context other))
       (loop for kind across (nfa-kinds nfa)
             for arg across (nfa-args nfa)
             always (or (not (eq kind :byte))
                        (= (sbit (the simple-bit-vector arg) byte)
                           (sbit (the simple-bit-vector arg) other))))))

;; Two bytes share a column exactly when they are in the same class, so each
;; column consists of one class of bytes. That holds because the NFA's way of
;; telling bytes apart is an equivalence: if A looks like B and B looks like C,
;; then A looks like C. The code relies on this when it compares each byte with
;; only the first byte of each earlier class.
(defun %byte-classes (nfa classes)
  "Give each byte in CLASSES the number of its column in the table.  Bytes
that NFA cannot differentiate share a column.  Return the number of columns."
  (declare (type (simple-array (unsigned-byte 8) (256)) classes))
  (let ((firsts '())
        (count 0))
    (declare (type fixnum count))
    (dotimes (byte 256 count)
      (let ((same (find-if (lambda (first) (%same-column-p nfa byte first))
                           firsts)))
        (cond (same (setf (aref classes byte) (aref classes same)))
              (t (setf (aref classes byte) count)
                 (push byte firsts)
                 (incf count)))))))

(defun make-line-dfa (regexp &optional (size +dfa-table-size+) backward)
  "Make a DFA for REGEXP.  Return nil if it would be too large, or if REGEXP
ends lines with something other than a newline.  SIZE limits the table.  If
BACKWARD, the DFA reads from the end of a match.  Each thread needs its own."
  (declare (type compiled-regexp regexp)
           (type fixnum size))
  (when (/= (re-line-delim regexp) 10)
    (return-from make-line-dfa nil))
  (multiple-value-bind (nfa start)
      (build-nfa (re-ast regexp) (re-case-fold regexp) (re-utf8 regexp)
                 backward)
    (when nfa
      (let* ((gl (unless backward (make-glushkov-nfa regexp)))
             (prefer (and gl (glushkov-preferred-p (re-ast regexp)
                                                   (re-case-fold regexp)
                                                   (re-utf8 regexp))))
             (classes (make-array 256 :element-type '(unsigned-byte 8)))
             (dfa (%make-line-dfa
                   :nfa nfa
                   :start start
                   :exact (not (%has-backref-p (re-ast regexp)))
                   :classes classes
                   :width (%byte-classes nfa classes)
                   :table (make-array (min size +dfa-first-size+)
                                      :element-type '(unsigned-byte 32)
                                      :initial-element +dfa-unknown+)
                   :limit size
                   :glushkov gl
                   :glushkov-active (and prefer t))))
        ;; the rows a DFA begins with must fit, or its first step overruns
        (when (>= size (+ 2 (* (if backward 5 1) (dfa-width dfa))))
          (%clear-states dfa)
          (when prefer
            (setf (dfa-window dfa) 2048))
          dfa)))))

;;; States

(defun %holdsp (assertion before after)
  "True if ASSERTION holds between BEFORE and AFTER.  Each of them says what
is on that side: :newline for the edge of a line, :word, :other or :high."
  (let ((word-before (eq before :word))
        (word-after (eq after :word))
        ;; whether a high byte is part of a word is not looked into
        (unsure (or (eq before :high) (eq after :high))))
    (case assertion
      ((:bol :bos) (eq before :newline))
      ((:eol :eos) (eq after :newline))
      (:wordbound (or unsure (not (eq word-before word-after))))
      (:notwordbound (or unsure (eq word-before word-after)))
      (:wordbeg (or unsure (and word-after (not word-before))))
      (:wordend (or unsure (and word-before (not word-after))))
      (t t))))

(defun %closure (nfa states before after)
  "Return the states that take a byte, reached from STATES between BEFORE and
AFTER (see %HOLDSP).  The second value is true if the match state is reached."
  (declare (type nfa nfa)
           (type list states))
  (loop with seen = (make-hash-table)
        with found = '()
        with matched = nil
        while states
        do (let ((state (pop states)))
             (unless (gethash state seen)
               (setf (gethash state seen) t)
               (ecase (aref (nfa-kinds nfa) state)
                 (:byte (push state found))
                 (:match (setf matched t))
                 (:split (push (aref (nfa-next nfa) state) states)
                         (push (aref (nfa-other nfa) state) states))
                 (:assert (when (%holdsp (aref (nfa-args nfa) state)
                                         before after)
                            (push (aref (nfa-next nfa) state)
                                  states))))))
        finally (return (values found matched))))

(defun %state-key (context states)
  "Return a key for the set of STATES after a byte of CONTEXT."
  (declare (type symbol context)
           (type list states))
  (let ((key (make-string (1+ (length states)))))
    (setf (char key 0) (char (symbol-name context) 0))
    (loop for state of-type fixnum in (sort (copy-list states) #'<)
          for i fixnum from 1
          do (setf (char key i) (code-char state)))
    key))

(declaim (ftype (function (line-dfa symbol list)
                          (values (unsigned-byte 32) &optional))
                %add-row))
(defun %add-row (dfa context states)
  "Return the table entry of the state made of CONTEXT and STATES."
  (declare (type line-dfa dfa))
  (let ((key (%state-key context states)))
    (or (gethash key (dfa-numbers dfa))
        (let ((entry (+ 2 (* (length (dfa-rows dfa)) (dfa-width dfa)))))
          (vector-push-extend (cons context states) (dfa-rows dfa))
          (setf (gethash key (dfa-numbers dfa)) entry)))))

(defun %clear-states (dfa)
  "Forget all states but the one a line starts in, which is the first row."
  (declare (type line-dfa dfa))
  (fill (dfa-table dfa) +dfa-unknown+)
  (clrhash (dfa-numbers dfa))
  (setf (fill-pointer (dfa-rows dfa)) 0
        (dfa-scanned dfa) 0)
  (let ((start (list (dfa-start dfa))))
    (%add-row dfa :newline start)
    ;; reading backwards begins after a match, whatever follows it, and
    ;; ends in the state that has nowhere to go
    (when (nfa-backward (dfa-nfa dfa))
      (%add-row dfa :word start)
      (%add-row dfa :other start)
      (%add-row dfa :high start)
      (%add-row dfa :other '()))))

(declaim (inline %dead-entry))
(defun %dead-entry (dfa)
  "Return the entry of the state from which nothing matches when reading
backwards."
  (declare (type line-dfa dfa))
  (+ 2 (* 4 (dfa-width dfa))))

(declaim (ftype (function (line-dfa (unsigned-byte 32) (unsigned-byte 8))
                          (values (unsigned-byte 32) &optional))
                %next-entry))
(declaim (inline %entry-row))
(defun %entry-row (dfa entry)
  "Return the row of DFA for ENTRY."
  (declare (type line-dfa dfa)
           (type (integer 2 #xFFFFFFFF) entry))
  (aref (dfa-rows dfa) (floor (- entry 2) (dfa-width dfa))))

(defun %next-entry (dfa entry byte)
  "Return the state that ENTRY goes to on BYTE: another entry or +DFA-MATCH+."
  (declare (type line-dfa dfa)
           (type (unsigned-byte 32) entry)
           (type (unsigned-byte 8) byte))
  (let* ((nfa (dfa-nfa dfa))
         (row (%entry-row dfa entry))
         (after (%byte-context byte)))
    (multiple-value-bind (takers matched)
        (%closure nfa (cdr row) (car row) after)
      (cond (matched +dfa-match+)
            ((eq after :newline)
             (if (nfa-backward nfa) (%dead-entry dfa) 2))
            (t (let ((states
                       (loop for state in takers
                             when (= 1 (sbit (the simple-bit-vector
                                                  (aref (nfa-args nfa) state))
                                             byte))
                               collect (aref (nfa-next nfa) state))))
                 (cond ((not (nfa-backward nfa))
                        ;; a match may begin at any byte
                        (%add-row dfa after (adjoin (dfa-start dfa) states)))
                       (states (%add-row dfa after states))
                       (t (%dead-entry dfa)))))))))

(declaim (inline %fullp))
(defun %fullp (dfa)
  "True if the table of DFA may have no room for another state."
  (declare (type line-dfa dfa))
  (> (* (+ 2 (length (dfa-rows dfa))) (dfa-width dfa))
     (length (dfa-table dfa))))

(defun %grow-table (dfa)
  "Make the table of DFA twice as large."
  (declare (type line-dfa dfa))
  (let ((table (dfa-table dfa)))
    (setf (dfa-table dfa)
          (replace (make-array (min (dfa-limit dfa) (* 2 (length table)))
                               :element-type '(unsigned-byte 32)
                               :initial-element +dfa-unknown+)
                   table))))

(declaim (ftype (function (line-dfa (unsigned-byte 32) (unsigned-byte 8))
                          (values (or null (unsigned-byte 32)) &optional))
                %make-transition))
(defun %make-transition (dfa entry byte)
  "Fill in the transition of ENTRY on BYTE and return it.  Return nil if the
table had to be cleared so often that the DFA is not worth it."
  (declare (type line-dfa dfa)
           (type (unsigned-byte 32) entry)
           (type (unsigned-byte 8) byte))
  (when (and (%fullp dfa) (< (length (dfa-table dfa)) (dfa-limit dfa)))
    (%grow-table dfa))
  (when (%fullp dfa)
    ;; keep the state we are in
    (let ((row (%entry-row dfa entry)))
      (when (and (> (incf (dfa-clears dfa)) 3)
                 (< (dfa-scanned dfa) (* 10 (length (dfa-rows dfa)))))
        (return-from %make-transition nil))
      (%clear-states dfa)
      (setf entry (%add-row dfa (car row) (cdr row)))))
  (let ((column (aref (dfa-classes dfa) byte)))
    (setf (aref (dfa-table dfa) (+ entry -2 column))
          (%next-entry dfa entry byte))))

;;; A DFA for another thread

(defconstant +dfa-fork-rows+ 4096
  "Most states worth copying to a DFA for another thread.")

(defun fork-line-dfa (dfa)
  "Make a DFA of the same regexp as DFA, for another thread.  It starts with
the states DFA has made, unless there are so many that they are unlikely to be
needed again."
  (declare (type line-dfa dfa))
  (let* ((count (length (dfa-rows dfa)))
         (copy (%make-line-dfa
                :nfa (dfa-nfa dfa)
                :start (dfa-start dfa)
                :exact (dfa-exact dfa)
                :classes (dfa-classes dfa)
                :width (dfa-width dfa)
                :numbers (make-hash-table :test 'equal
                                          :size (max 32 (min count +dfa-fork-rows+)))
                :limit (dfa-limit dfa)
                :glushkov (dfa-glushkov dfa)
                :glushkov-active (dfa-glushkov-active dfa)
                :window (dfa-window dfa))))
    (cond ((> count +dfa-fork-rows+)
           (setf (dfa-table copy)
                 (make-array (min (dfa-limit dfa) +dfa-first-size+)
                             :element-type '(unsigned-byte 32)
                             :initial-element +dfa-unknown+))
           (%clear-states copy))
          (t
           (setf (dfa-table copy) (copy-seq (dfa-table dfa))
                 (dfa-rows copy) (make-array (max 64 count) :adjustable t
                                                            :fill-pointer count))
           (replace (dfa-rows copy) (dfa-rows dfa))
           (maphash (lambda (key entry)
                      (setf (gethash key (dfa-numbers copy)) entry))
                    (dfa-numbers dfa))))
    copy))

;;; Search

(defun %run-dfa (dfa sap start end &optional (entry 2))
  "Run DFA over SAP[START..END), beginning in the state ENTRY.  Return where it
stopped and the entry there.  The entry is +DFA-MATCH+ at a match, the entry of
a state if END was reached, or nil if the DFA gave up."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end entry))
  (loop with table = (dfa-table dfa)
        with classes = (dfa-classes dfa)
        with at of-type fixnum = start
        while (< at end)
        do (let* ((byte (sb-sys:sap-ref-8 sap at))
                  (next (aref table (+ entry -2 (aref classes byte)))))
             (when (= next +dfa-unknown+)
               (let ((made (%make-transition dfa entry byte)))
                 (unless made
                   (return-from %run-dfa (values at nil)))
                 ;; the table may have been replaced
                 (setf next made
                       table (dfa-table dfa))))
             (when (= next +dfa-match+)
               (return-from %run-dfa (values at +dfa-match+)))
             (setf entry next)
             (incf at))
        finally (return (values at entry))))

;;; Four parts side by side
;;;
;;; A DFA step needs the state from the step before it. Scanning one stretch of
;;; bytes is a chain of dependent table lookups, and the processor sits idle
;;; while it waits for each one. Four independent parts give it four chains to
;;; interleave, so it uses that idle time.
;;;
;;; The cuts are made at line ends (%cut looks for the next newline), so no line
;;; is split between parts. That keeps each part's result valid on its own. A
;;; match in an earlier part takes priority over one in a later part, which is
;;; why %finish-lanes and %step-lanes handle the earlier parts first.
(defstruct (lanes (:conc-name lane-) (:copier nil) (:predicate nil))
  "The position, end and state of each of the four parts."
  (at (make-array 4 :element-type 'fixnum) :type (simple-array fixnum (4)))
  (end (make-array 4 :element-type 'fixnum) :type (simple-array fixnum (4)))
  (entry (make-array 4 :element-type 'fixnum :initial-element 2)
   :type (simple-array fixnum (4))))

(defun %cut (sap start stop)
  "Cut the lines SAP[START..STOP) into four parts."
  (declare (type sb-sys:system-area-pointer sap)
           (type (unsigned-byte 48) start stop))
  (let ((lanes (make-lanes))
        (size (floor (the (unsigned-byte 48) (- stop start)) 4))
        (from start))
    (declare (type (unsigned-byte 48) size from))
    (dotimes (i 4 lanes)
      (let* ((aim (min stop (max from (+ start (* (1+ i) size)))))
             (newline (if (< i 3)
                          (simd-find-u8-sap-forward sap aim stop 10)
                          -1))
             (to (if (< newline 0) stop (1+ newline))))
        (declare (type (unsigned-byte 48) aim to)
                 (type fixnum newline))
        (setf (aref (lane-at lanes) i) from
              (aref (lane-end lanes) i) to
              from to)))))

(defun %steps-left (lanes)
  "Return the number of bytes that all four parts still have left."
  (declare (type lanes lanes))
  (loop for i of-type fixnum below 4
        minimize (the fixnum (- (aref (lane-end lanes) i)
                                (aref (lane-at lanes) i)))))

(defun %side-by-side (dfa sap lanes)
  "Step the four parts of LANES together, for as long as all are in states
that were made before and none has matched or ended."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type lanes lanes))
  (let* ((table (dfa-table dfa))
         (classes (dfa-classes dfa))
         (i (aref (lane-at lanes) 0))
         (j (aref (lane-at lanes) 1))
         (k (aref (lane-at lanes) 2))
         (l (aref (lane-at lanes) 3))
         (a (aref (lane-entry lanes) 0))
         (b (aref (lane-entry lanes) 1))
         (c (aref (lane-entry lanes) 2))
         (d (aref (lane-entry lanes) 3)))
    (declare (type fixnum i j k l a b c d))
    (macrolet ((next (entry at)
                 `(aref table (+ ,entry -2
                                 (aref classes (sb-sys:sap-ref-8 sap ,at))))))
      (loop repeat (the fixnum (%steps-left lanes))
            do (let ((w (next a i))
                     (x (next b j))
                     (y (next c k))
                     (z (next d l)))
                 (when (or (<= w +dfa-match+) (<= x +dfa-match+)
                           (<= y +dfa-match+) (<= z +dfa-match+))
                   (return))
                 (setf a w b x c y d z)
                 (incf i) (incf j) (incf k) (incf l))))
    (setf (aref (lane-at lanes) 0) i
          (aref (lane-at lanes) 1) j
          (aref (lane-at lanes) 2) k
          (aref (lane-at lanes) 3) l
          (aref (lane-entry lanes) 0) a
          (aref (lane-entry lanes) 1) b
          (aref (lane-entry lanes) 2) c
          (aref (lane-entry lanes) 3) d)))

(defun %finish-lanes (dfa sap lanes count)
  "Run the first COUNT parts of LANES to their ends, one after another.  Return
where the first of them matched and +DFA-MATCH+.  Otherwise return where the
last one ended and its state.  The state is nil if the DFA gave up, or :LOST if
the table was cleared, which loses the states of the parts."
  (declare (type line-dfa dfa)
           (type lanes lanes)
           (type (integer 0 4) count))
  (let ((at 0)
        (entry 2)
        (clears (dfa-clears dfa)))
    (declare (type fixnum at clears))
    (dotimes (i count (values at entry))
      ;; a cleared table has forgotten the states of the other parts
      (unless (= clears (dfa-clears dfa))
        (return (values (aref (lane-at lanes) i) :lost)))
      (multiple-value-setq (at entry)
        (%run-dfa dfa sap (aref (lane-at lanes) i) (aref (lane-end lanes) i)
                  (aref (lane-entry lanes) i)))
      ;; the parts after one that ends where the input does are empty, and
      ;; the state that counts at the end is its own
      (when (or (not entry)
                (= (the fixnum entry) +dfa-match+)
                (= (aref (lane-end lanes) i) (aref (lane-end lanes) 3)))
        (return (values at entry))))))

(defun %step-lanes (dfa sap lanes)
  "Take one byte from each part of LANES, making states as needed.  Return the
number of a part that matched, :LOST if the table was cleared so that the
states of the parts are gone, or nil."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type lanes lanes))
  (let ((clears (dfa-clears dfa)))
    (dotimes (i 4)
      (let* ((entry (aref (lane-entry lanes) i))
             (byte (sb-sys:sap-ref-8 sap (aref (lane-at lanes) i)))
             (next (aref (dfa-table dfa)
                         (+ entry -2 (aref (dfa-classes dfa) byte)))))
        (when (= next +dfa-unknown+)
          (setf next (%make-transition dfa entry byte))
          (unless (and next (= clears (dfa-clears dfa)))
            (return-from %step-lanes :lost)))
        (when (= next +dfa-match+)
          (return-from %step-lanes i))
        (setf (aref (lane-entry lanes) i) next)
        (incf (aref (lane-at lanes) i))))))

(defun %run-window (dfa sap start stop)
  "Do %RUN-DFA over the lines SAP[START..STOP), four parts at a time."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start stop))
  (let ((lanes (%cut sap start stop)))
    (declare (dynamic-extent lanes))
    (loop
      (%side-by-side dfa sap lanes)
      (when (zerop (the fixnum (%steps-left lanes)))
        (return (multiple-value-bind (at entry)
                    (%finish-lanes dfa sap lanes 4)
                  (if (eq entry :lost)
                      (%run-dfa dfa sap start stop)
                      (values at entry)))))
      (let ((event (%step-lanes dfa sap lanes)))
        (cond ((eq event :lost)
               (return (%run-dfa dfa sap start stop)))
              (event
               ;; only a match in an earlier part comes before this one
               (let ((match (aref (lane-at lanes) event)))
                 (multiple-value-bind (at entry)
                     (%finish-lanes dfa sap lanes event)
                   (when (eq entry :lost)
                     (return (%run-dfa dfa sap start stop)))
                   (return (if (and (plusp (the fixnum event))
                                    (or (not entry)
                                        (= (the fixnum entry) +dfa-match+)))
                               (values at entry)
                               (values match +dfa-match+)))))))))))

(defun %window-end (sap start end size)
  "Return where the line ends that is SIZE bytes or more past START, or END."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end size))
  (if (<= (- end start) size)
      end
      (let ((newline (simd-find-u8-sap-forward sap (the fixnum (+ start size))
                                                 end 10)))
        (declare (type fixnum newline))
        (if (< newline 0) end (1+ newline)))))

(defun dfa-search (dfa sap start end)
  "Look in SAP[START..END) for a line that the regexp of DFA may match.  The
lines end with newlines, except that the last may not.  START begins a line.

Return a position in the first such line, or END if there is none.  Return nil
if the DFA gave up and cannot tell."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (when (dfa-glushkov-active dfa)
    (multiple-value-bind (pos next-win)
        (glushkov-search (the glushkov-nfa (dfa-glushkov dfa))
                         sap start end (dfa-window dfa))
      (setf (dfa-window dfa) next-win)
      (return-from dfa-search pos)))
  (let ((from start))
    (declare (type fixnum from))
    (loop
      (let* ((size (dfa-window dfa))
             (stop (%window-end sap from end size)))
        (declare (type fixnum size stop))
        (multiple-value-bind (at entry)
            (if (> size +dfa-first-window+)
                (%run-window dfa sap from stop)
                (%run-dfa dfa sap from stop))
          (declare (type fixnum at))
          (incf (dfa-scanned dfa) (max 0 (- at from)))
          (unless entry
            (let ((gl (dfa-glushkov dfa)))
              (when gl
                (setf (dfa-glushkov-active dfa) t)
                (multiple-value-bind (pos next-win)
                    (glushkov-search gl sap from end (max 2048 size))
                  (setf (dfa-window dfa) next-win)
                  (return pos))))
            (return nil))
          (when (= (the fixnum entry) +dfa-match+)
            (setf (dfa-window dfa) +dfa-first-window+)
            (return at))
          (setf (dfa-window dfa) (min +dfa-last-window+ (* 2 size)))
          (when (= stop end)
            ;; the last line has no newline to show its end
            (return (if (and (> end start)
                             (/= (sb-sys:sap-ref-8 sap (1- end)) 10)
                             (= (%next-entry dfa entry 10) +dfa-match+))
                        (1- end)
                        end)))
          (setf from stop))))))

;;; Certainty

(defun %asciip (sap start end)
  "True if SAP[START..END) holds ASCII bytes only."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (let ((at start))
    (declare (type fixnum at))
    (loop while (<= (+ at 8) end)
          do (when (logtest (sb-sys:sap-ref-64 sap at) #x8080808080808080)
               (return-from %asciip nil))
             (incf at 8))
    (loop while (< at end)
          do (when (>= (sb-sys:sap-ref-8 sap at) 128)
               (return-from %asciip nil))
             (incf at))
    t))

(defun dfa-certain-p (dfa sap start end)
  "True if a match that DFA finds in the line SAP[START..END) is certain, so
the engine does not need to confirm it."
  (declare (type line-dfa dfa)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (and (dfa-exact dfa)
       (%asciip sap start end)))

;;; regex-dfa.cl ends here
