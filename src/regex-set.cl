;;;; regex-set.cl --- many strings searched for at once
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

;;; This is an Aho-Corasick automaton.  It finds the leftmost match, and the
;;; longest one at that position.  A state where a string ends has no failure
;;; link to another string.
;;;
;;; The states are numbered by depth and kept in one vector.  The first states
;;; have a full row: a transition for each byte class, and the length of the
;;; match that ends there.  The other states hold that length, the number of
;;; their children, the state to try next if no child fits, the byte classes of
;;; the children (four to a word) and the transitions to them.
;;;
;;; A transition is the offset of a state.  +SET-ACCEPT+ is added if a match
;;; ends in that state.  +SET-DEAD+ is a transition to nowhere.

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(defvar *set-row-limit* (ash 1 20)
  "Maximum number of entries in the full rows of a string set (4 MiB).")

(defconstant +set-max-states+ (ash 1 22)
  "Maximum number of states the strings of a set may need.")

(defconstant +set-accept+ (ash 1 31)
  "Bit added to a transition when a match ends in the state it leads to.")

(defconstant +set-dead+ (1- (ash 1 31))
  "Transition to a dead end: no match can continue from there.")

(defconstant +set-lanes+ 6
  "Number of parts a window is cut into and read side by side.")

(defconstant +set-prefix+ 256
  "Bytes at the start of a search that are read in one lane, before the six
lanes begin.")

(defconstant +set-first-window+ 4096
  "Size of the first window that is read in six lanes.")

(defconstant +set-last-window+ (ash 1 16)
  "Size of the largest window.  Each window is twice the one before it.")

(deftype set-index ()
  "A state, an offset in the table, or a position in a string."
  '(integer 0 #.(ash 1 30)))

(deftype set-entry ()
  "A transition: a set-index, maybe with +SET-ACCEPT+ added, or +SET-DEAD+."
  '(unsigned-byte 32))

(deftype set-vector ()
  "A vector of states or transitions."
  'u32-vector)

(deftype set-octets ()
  "A vector of byte classes."
  'ub8-vector)

(defstruct (string-set (:conc-name set-) (:constructor %make-set)
                       (:copier nil) (:predicate nil))
  "A table for finding any of many strings.  Threads can share it."
  (classes nil :type (simple-array (unsigned-byte 8) (256)))
  (table nil :type set-vector)
  ;; where the full rows end
  (rows-end 0 :type set-index)
  (width 1 :type (integer 1 256))
  ;; for a few dozen strings, which Fat Teddy finds faster than the table
  (fat nil :type (or null fat-teddy))
  ;; a prefilter for the bytes the strings begin with, if there are few enough
  (first nil :type (or null re-prefilter))
  ;; true if enough states have full rows for six lanes to pay off
  (shallow nil :type boolean)
  ;; length of the longest string
  (longest 1 :type set-index)
  ;; the strings as a trie, for matching at one position
  (start nil :type set-vector)
  (edges nil :type set-octets)
  (ends nil :type simple-bit-vector)
  ;; the child of the root for each byte class, or 0
  (root nil :type set-vector))

(defun %words (size)
  "Make a vector of SIZE zero 32-bit words."
  (declare (type set-index size))
  (make-array size :element-type '(unsigned-byte 32) :initial-element 0))

(defun %octets (size)
  "Make a vector of SIZE zero bytes."
  (declare (type set-index size))
  (make-array size :element-type '(unsigned-byte 8) :initial-element 0))

(defun %flags (size)
  "Make a bit vector of SIZE zeros."
  (declare (type set-index size))
  (make-array size :element-type 'bit :initial-element 0))

;;; The strings

(defun %set-literal (codes case-fold utf8)
  "Return the bytes of CODES, or nil if they cannot be a string of the set.
That is so if there are none, if one is a newline, or if case is ignored and
one is not ASCII."
  (when (and codes
             (not (member 10 codes))
             (or (not case-fold)
                 (every (lambda (code) (< (the fixnum code) 128)) codes)))
    (make-literal codes case-fold utf8)))

(defun %string-octets (string case-fold utf8)
  "Like %SET-LITERAL, but for the characters of STRING."
  (declare (type string string))
  (let* ((simple (coerce string 'simple-string))
         (bytes (make-array (length simple) :element-type '(unsigned-byte 8))))
    (dotimes (i (length simple) (and (plusp (length bytes)) bytes))
      (let ((code (char-code (char simple i))))
        ;; all but ASCII is made the long way
        (when (>= code 128)
          (return (%set-literal (map 'list #'char-code string) case-fold utf8)))
        (when (= code 10)
          (return nil))
        (setf (aref bytes i)
              (if (and case-fold (<= 65 code 90)) (+ code 32) code))))))

(defun %whole-literal (branch case-fold utf8)
  "Return the bytes of BRANCH if it is a single string and nothing else."
  (let ((items (flatten-node branch)))
    (when (every #'char-item-p items)
      (%set-literal (mapcar #'second items) case-fold utf8))))

;;; The trie of the strings as it is built: each state has a first child and
;;; a next sibling.

(defstruct (set-tree (:conc-name tree-) (:copier nil) (:predicate nil))
  (child nil :type set-vector)
  (sibling nil :type set-vector)
  (class nil :type (simple-array (unsigned-byte 8) (*)))
  (ends nil :type simple-bit-vector)
  (count 1 :type set-index))

(defun %tree-child (tree state class)
  "Return the child of STATE in TREE on CLASS.  Add it if there is none."
  (declare (type set-tree tree)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (loop with child = (tree-child tree)
        with sibling = (tree-sibling tree)
        for at of-type set-index = (aref child state) then (aref sibling at)
        until (zerop at)
        when (= (aref (tree-class tree) at) class)
          do (return at)
        finally (let ((new (tree-count tree)))
                  (setf (aref (tree-class tree) new) class
                        (aref sibling new) (aref child state)
                        (aref child state) new
                        (tree-count tree) (1+ new))
                  (return new))))

(defun %make-tree (strings classes size)
  "Build the trie of STRINGS.  It can have at most SIZE states."
  (declare (type (simple-array (unsigned-byte 8) (256)) classes)
           (type set-index size))
  (let ((tree (make-set-tree :child (%words size) :sibling (%words size)
                             :class (%octets size) :ends (%flags size)))
        ;; the root has too many children to look through each time
        (root (%words 256)))
    (dolist (string strings tree)
      (declare (type ub8-vector string))
      (let* ((class (aref classes (aref string 0)))
             (state (aref root class)))
        (when (zerop state)
          (setf state (%tree-child tree 0 class)
                (aref root class) state))
        (loop for i of-type set-index from 1 below (length string)
              do (setf state (%tree-child tree state
                                          (aref classes (aref string i)))))
        (setf (sbit (tree-ends tree) state) 1)))))

(defun %number-states (tree)
  "Renumber the states of TREE so the children of each state are together.
Return where the children of each state start, the byte class of each state,
and whether a string ends in it."
  (declare (type set-tree tree))
  (let* ((count (tree-count tree))
         (start (%words (1+ count)))
         (edges (%octets count))
         (ends (%flags count))
         (old (%words count))
         (tail 1))
    (declare (type set-index count tail))
    (dotimes (state count)
      (setf (aref start state) tail)
      (loop for at of-type set-index = (aref (tree-child tree) (aref old state))
              then (aref (tree-sibling tree) at)
            until (zerop at)
            do (setf (aref old tail) at
                     (aref edges tail) (aref (tree-class tree) at)
                     (sbit ends tail) (sbit (tree-ends tree) at))
               (incf tail)))
    (setf (aref start count) tail)
    (values start edges ends)))

;;; Where to go on a byte that none of the children takes

(defstruct (set-links (:conc-name links-) (:copier nil) (:predicate nil))
  "The renumbered trie, and where each state goes when no child fits."
  (start nil :type set-vector)
  (edges nil :type set-octets)
  (ends nil :type simple-bit-vector)
  (count 1 :type set-index)
  (root nil :type set-vector)
  ;; for each state: the state to try next, or COUNT for none, and the length
  ;; of the match that ends there, or 0
  (fail nil :type set-vector)
  (lengths nil :type set-vector))

(declaim (inline %child-of))
(defun %child-of (start edges state class)
  "Return the child of STATE on CLASS, or 0 if there is none."
  (declare (type set-vector start)
           (type set-octets edges)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (loop for at of-type set-index
          from (aref start state) below (aref start (1+ state))
        when (= (aref edges at) class)
          return at
        finally (return 0)))

(defun %root-table (start edges)
  "Return a table of the children of the root by byte class, 0 for none."
  (declare (type set-vector start)
           (type set-octets edges))
  (loop with root = (%words 256)
        for child of-type set-index from (aref start 0) below (aref start 1)
        do (setf (aref root (aref edges child)) child)
        finally (return root)))

(defun %next-state (links state class)
  "Return the state after STATE on CLASS, following failure links as needed.
The result is COUNT if there is none."
  (declare (type set-links links)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (loop
    (when (= state (links-count links))
      (return state))
    (when (zerop state)
      (return (aref (links-root links) class)))
    (let ((child (%child-of (links-start links) (links-edges links)
                            state class)))
      (when (plusp child)
        (return child)))
    (setf state (aref (links-fail links) state))))

(defun %link-children (links state depth)
  "Set the failure state and match length of each child of STATE.
DEPTH is the depth of the children."
  (declare (type set-links links)
           (type set-index state depth))
  (loop with fail = (links-fail links)
        with lengths = (links-lengths links)
        with count = (links-count links)
        for child of-type set-index
          from (aref (links-start links) state)
            below (aref (links-start links) (1+ state))
        do (cond ((= (sbit (links-ends links) child) 1)
                  ;; a string ends here, so a match that begins later must not
                  ;; be taken instead
                  (setf (aref fail child) count
                        (aref lengths child) depth))
                 ((plusp state)
                  (let ((next (%next-state links (aref fail state)
                                           (aref (links-edges links) child))))
                    (setf (aref fail child) next
                          (aref lengths child)
                          (if (< next count) (aref lengths next) 0)))))))

(defun %link (tree)
  "Number the states of TREE and give each its failure state and match length."
  (declare (type set-tree tree))
  (multiple-value-bind (start edges ends) (%number-states tree)
    (let* ((count (tree-count tree))
           (links (make-set-links :start start :edges edges :ends ends
                                  :root (%root-table start edges)
                                  :count count :fail (%words count)
                                  :lengths (%words count)))
           (depth 1)
           (last 0))
      (declare (type set-index count depth last)
               (type set-vector start))
      (dotimes (state count links)
        ;; the states are in order of depth
        (when (> state last)
          (incf depth)
          (setf last (1- (the set-index (aref start state)))))
        (%link-children links state depth)))))

;;; The table

(defstruct (set-layout (:conc-name layout-) (:copier nil) (:predicate nil))
  "Where each state goes in the table, and how big the table is."
  (links nil :type set-links)
  (width 1 :type (integer 1 256))
  (rows 1 :type set-index)
  (offsets nil :type set-vector)
  (size 0 :type set-index))

(defun %kids (links state)
  "Return the number of children of STATE."
  (declare (type set-links links)
           (type set-index state))
  (the set-index (- (the set-index (aref (links-start links) (1+ state)))
                    (the set-index (aref (links-start links) state)))))

(defun %layout (links width)
  "Lay out the table for LINKS, or return nil if it would be too big.  The
full rows have a transition for each of WIDTH byte classes."
  (declare (type set-links links)
           (type (integer 1 256) width))
  (let* ((count (links-count links))
         ;; the root and its children always have rows
         (rows (min count (max (1+ (%kids links 0))
                               (floor (the set-index *set-row-limit*)
                                      (1+ width)))))
         (offsets (%words count))
         (size 0))
    (declare (type set-index count rows size))
    (dotimes (state count)
      (setf (aref offsets state) size)
      (let ((kids (%kids links state)))
        (setf size (min (ash 1 30)
                        (+ size (if (< state rows)
                                    (1+ width)
                                    (+ 2 (ceiling kids 4) kids)))))))
    (when (< size (ash 1 30))
      (make-set-layout :links links :width width :rows rows
                       :offsets offsets :size size))))

(defun %entry (layout state)
  "Return the transition that leads to STATE, which can be none."
  (declare (type set-layout layout)
           (type set-index state))
  (let ((links (layout-links layout)))
    (cond ((= state (links-count links)) +set-dead+)
          ((plusp (aref (links-lengths links) state))
           (logior (aref (layout-offsets layout) state) +set-accept+))
          (t (aref (layout-offsets layout) state)))))

(defun %write-row (layout table state)
  "Write the full row of STATE into TABLE."
  (declare (type set-layout layout)
           (type set-vector table)
           (type set-index state))
  (let* ((links (layout-links layout))
         (offsets (layout-offsets layout))
         (row (aref offsets state))
         (end (+ row (layout-width layout)))
         (fail (aref (links-fail links) state)))
    (declare (type set-index row end fail))
    (cond ((= fail (links-count links))
           (fill table +set-dead+ :start row :end end))
          ((plusp state)
           (replace table table :start1 row :end1 end
                                :start2 (aref offsets fail))))
    (setf (aref table end) (ash (aref (links-lengths links) state) 8))
    (loop for child of-type set-index
            from (aref (links-start links) state)
              below (aref (links-start links) (1+ state))
          do (setf (aref table (+ row (aref (links-edges links) child)))
                   (%entry layout child)))))

(declaim (inline %packed-classes))
(defun %packed-classes (edges at last)
  "Pack four byte classes of EDGES, from AT on, into a word.  Positions past
LAST get the class at LAST."
  (declare (type set-octets edges)
           (type set-index at last))
  (let ((word 0))
    (declare (type (unsigned-byte 32) word))
    (dotimes (i 4 word)
      (setf word (logior word (ash (aref edges (min (+ at i) last))
                                   (* 8 i)))))))

(defun %write-list (layout table state)
  "Write STATE, which has no full row, into TABLE."
  (declare (type set-layout layout)
           (type set-vector table)
           (type set-index state))
  (let* ((links (layout-links layout))
         (at (aref (layout-offsets layout) state))
         (first (aref (links-start links) state))
         (kids (%kids links state))
         (words (ceiling kids 4))
         (fail (aref (links-fail links) state)))
    (declare (type set-index at first kids words fail))
    (setf (aref table at)
          (logior kids (ash (aref (links-lengths links) state) 9))
          (aref table (1+ at))
          (if (= fail (links-count links))
              +set-dead+
              (aref (layout-offsets layout) fail)))
    ;; the last class fills the last word
    (dotimes (i words)
      (setf (aref table (+ at 2 i))
            (%packed-classes (links-edges links) (+ first (* 4 i))
                             (+ first kids -1))))
    (dotimes (i kids)
      (setf (aref table (+ at 2 words i)) (%entry layout (+ first i))))))

;;; Building

(defun %set-classes (strings case-fold)
  "Give each byte that STRINGS use a class number.  Return the table of
classes and the number of classes.  Class 0 is for all the other bytes."
  (let ((classes (%octets 256))
        (count 1))
    (declare (type (integer 1 256) count))
    (dolist (string strings)
      (loop for byte across (the ub8-vector string)
            when (zerop (aref classes byte))
              do (setf (aref classes byte) count)
                 (incf count)))
    (when case-fold
      (loop for upper from 65 to 90
            do (setf (aref classes upper) (aref classes (+ upper 32)))))
    (values classes count)))

(defun %first-bytes (strings case-fold)
  "Return a prefilter for the first bytes of STRINGS, or nil if there are
more than four of them."
  (declare (type list strings))
  (let ((bits (make-ascii-set)))
    (dolist (string strings)
      (let ((byte (aref (the ub8-vector string) 0)))
        (when (>= byte 128)
          (return-from %first-bytes nil))
        (ascii-set-add bits byte)
        (when (and case-fold (<= 97 byte 122))
          (ascii-set-add bits (- byte 32))))
      ;; no prefilter looks for more than four bytes, counting both cases
      (when (> (ascii-set-count bits) 4)
        (return-from %first-bytes nil)))
    (let ((found (set-prefilter bits nil case-fold)))
      (and (member (pf-kind found) '(:byte :bytes2 :bytes4))
           found))))

(defun %longest (strings)
  "Return the length of the longest of STRINGS."
  (declare (type list strings))
  (let ((longest 1))
    (declare (type set-index longest))
    (dolist (string strings longest)
      (setf longest (max longest (length (the ub8-vector string)))))))

(defun %write-set (layout classes strings case-fold)
  "Make the set of STRINGS, with a table written from LAYOUT."
  (declare (type set-layout layout)
           (type list strings)
           (type (simple-array (unsigned-byte 8) (256)) classes))
  (let* ((links (layout-links layout))
         (table (%words (layout-size layout)))
         (rows (layout-rows layout)))
    (dotimes (state (links-count links))
      (if (< state rows)
          (%write-row layout table state)
          (%write-list layout table state)))
    (%make-set :classes classes :table table
               :first (%first-bytes strings case-fold)
               :longest (%longest strings)
               ;; with more lists the lanes keep stopping for one another
               :shallow (<= (links-count links) (* 8 rows))
               :width (layout-width layout)
               ;; each row is a length and WIDTH transitions
               :rows-end (* rows (1+ (layout-width layout)))
               :root (links-root links)
               :start (links-start links) :edges (links-edges links)
               :ends (links-ends links))))

(defun %scanned-set (tree classes fat)
  "Make a set that FAT scans for.  It needs TREE but no table."
  (declare (type set-tree tree)
           (type (simple-array (unsigned-byte 8) (256)) classes))
  (multiple-value-bind (start edges ends) (%number-states tree)
    (%make-set :classes classes :table (%words 0) :fat fat
               :root (%root-table start edges)
               :start start :edges edges :ends ends)))

(defun %build-set (strings case-fold)
  "Make a set of STRINGS, or return nil if they are too long together."
  (let ((size 1))
    (declare (type set-index size))
    (dolist (string strings)
      (setf size (min +set-max-states+
                      (+ size (length (the ub8-vector string))))))
    (when (< size +set-max-states+)
      (multiple-value-bind (classes width) (%set-classes strings case-fold)
        (let ((tree (%make-tree strings classes size))
              (fat (make-fat-teddy strings case-fold)))
          (if fat
              (%scanned-set tree classes fat)
              (let ((layout (%layout (%link tree) width)))
                (when layout
                  (%write-set layout classes strings case-fold)))))))))

(defun make-string-set (strings &key case-fold (utf8 t)
                                    (few +re-teddy-max-literals+))
  "Make a set of STRINGS.  Return nil if there are FEW or fewer of them, or if
one of them cannot be a string of the set."
  (when (nthcdr few strings)
    (let ((literals (loop for string in strings
                          for bytes = (%string-octets string case-fold utf8)
                          unless bytes do (return-from make-string-set nil)
                          collect bytes)))
      (%build-set literals case-fold))))

(defun make-regexp-string-set (regexp)
  "Make a string set for REGEXP if it is a choice among many strings, else
return nil."
  (declare (type compiled-regexp regexp))
  (unless (= (re-line-delim regexp) 10)
    (return-from make-regexp-string-set nil))
  (let ((branches (unwrap-top-alt (re-ast regexp)))
        (case-fold (re-case-fold regexp)))
    (when (nthcdr +re-teddy-max-literals+ branches)
      (let ((literals (loop for branch in branches
                            for bytes = (%whole-literal branch case-fold
                                                        (re-utf8 regexp))
                            unless bytes
                              do (return-from make-regexp-string-set nil)
                            collect bytes)))
        (%build-set literals case-fold)))))

;;; Searching

(defun %run-rows (set sap at end state)
  "Read on from AT in STATE while the states have full rows.  Return the
position where a transition leaves the rows, and that transition.  If the
input ends first, return END and the state there."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum at end)
           (type set-entry state))
  ;; no calls here, so that all of it stays in registers
  (loop with classes = (set-classes set)
        with table = (set-table set)
        with rows-end = (set-rows-end set)
        while (< at end)
        do (setf state (aref table (+ state
                                      (aref classes
                                            (sb-sys:sap-ref-8 sap at)))))
           (when (>= state rows-end)
             (return (values at state)))
           (incf at)
        finally (return (values at state))))

(declaim (inline %listed))
(defun %listed (table state class)
  "Return the transition from STATE to its child on CLASS, or nil if it has
none.  STATE has no full row."
  (declare (type set-vector table)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (let* ((kids (logand (aref table state) 511))
         (words (ash (+ kids 3) -2))
         (to (+ state 2 words)))
    (declare (type set-index words to))
    (if (= kids 1)
        (and (= (logand (aref table (+ state 2)) 255) class)
             (aref table to))
        (dotimes (i words nil)
          (let ((word (aref table (+ state 2 i)))
                (base (+ to (* 4 i))))
            (declare (type set-index base))
            (macrolet ((try (k)
                         `(when (= (ldb (byte 8 ,(* 8 k)) word) class)
                            (return-from %listed (aref table (+ base ,k))))))
              (try 0)
              (try 1)
              (try 2)
              (try 3)))))))

(defun %list-step (set state class)
  "Return the transition from STATE on CLASS.  STATE has no full row."
  (declare (type string-set set)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (loop
    with table = (set-table set)
    with rows-end = (set-rows-end set) do
      (let ((entry (%listed table state class)))
        (when entry
          (return entry)))
      (let ((next (aref table (1+ state))))
        (when (= next +set-dead+)
          (return next))
        (when (< next rows-end)
          (return (aref table (+ next class))))
        (setf state next))))

(defun %advance (set sap at end state)
  "Read on from AT in STATE until a transition accepts or is dead.  Return the
position and that transition.  If the input ends first, return END and the
state there."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum at end)
           (type set-entry state))
  (loop while (< at end)
        do (if (< state (set-rows-end set))
               (multiple-value-setq (at state)
                 (%run-rows set sap at end state))
               (setf state (%list-step
                            set state (aref (set-classes set)
                                            (sb-sys:sap-ref-8 sap at)))))
           (when (< at end)
             (when (>= state +set-dead+)
               (return))
             (incf at)))
  (values at state))

(declaim (inline %step))
(defun %step (set state class)
  "Return the transition from STATE on CLASS."
  (declare (type string-set set)
           (type set-index state)
           (type (unsigned-byte 8) class))
  (if (< state (set-rows-end set))
      (aref (set-table set) (+ state class))
      (%list-step set state class)))

;;; Six lanes: a window is cut into six parts that are read side by side, so
;;; the processor waits for the table in six places at once.  Each part starts
;;; at the root, as many bytes early as the longest string less one, so that no
;;; string is missed where two parts meet.

(deftype set-lanes ()
  '(simple-array (unsigned-byte 32) (#.+set-lanes+)))

(declaim (inline %lane-next))
(defun %lane-next (table classes sap state at)
  "Return the transition from STATE on the byte at offset AT from SAP, in
TABLE, where CLASSES says which class the byte is of."
  (declare (type set-vector table)
           (type (simple-array (unsigned-byte 8) (256)) classes)
           (type sb-sys:system-area-pointer sap)
           (type set-entry state)
           (type fixnum at)
           (optimize (speed 3) (safety 0)))
  (aref table (the fixnum (+ state (aref classes (sb-sys:sap-ref-8 sap at))))))

(defun %dense-lanes (set sap states from stride n length)
  "Read on in the six lanes, which have read N of their LENGTH bytes, while all
STATES have full rows.  Return the index of the byte it stopped at, and true if
the lanes have already read that byte."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type set-lanes states)
           (type set-index n length stride)
           (type fixnum from)
           ;; let the compiler use the registers of NIL and of the thread,
           ;; if it has a use for them
           #+#.(cl:if (cl:find-symbol "UNPIN-NIL" "SB-EXT") '(and) '(or))
           (sb-ext:unpin-nil)
           #+#.(cl:if (cl:find-symbol "UNPIN-THREAD" "SB-EXT") '(and) '(or))
           (sb-ext:unpin-thread)
           (optimize (speed 3) (safety 0)))
  ;; no calls here, so that all of it stays in registers
  (let ((classes (set-classes set))
        (table (set-table set))
        (rows-end (set-rows-end set))
        (a0 (aref states 0)) (a1 (aref states 1))
        (a2 (aref states 2)) (a3 (aref states 3))
        (a4 (aref states 4)) (a5 (aref states 5))
        (p (the fixnum (+ from n)))
        (p-end (the fixnum (+ from length)))
        (stepped nil))
    (declare (type set-entry a0 a1 a2 a3 a4 a5)
             (type fixnum p p-end))
    (macrolet ((step-all ()
                 ;; Each lane reads the byte that is STRIDE after the last.
                 `(let ((q p))
                    (declare (type fixnum q))
                    (setf a0 (%lane-next table classes sap a0 q)
                          q (the fixnum (+ q stride))
                          a1 (%lane-next table classes sap a1 q)
                          q (the fixnum (+ q stride))
                          a2 (%lane-next table classes sap a2 q)
                          q (the fixnum (+ q stride))
                          a3 (%lane-next table classes sap a3 q)
                          q (the fixnum (+ q stride))
                          a4 (%lane-next table classes sap a4 q)
                          q (the fixnum (+ q stride))
                          a5 (%lane-next table classes sap a5 q))))
               (read-while (in-rows)
                 ;; Read one byte in each lane at a time, until IN-ROWS is
                 ;; false or the lanes are done.  Then STEPPED says which.
                 `(when ,in-rows
                    (loop while (< p p-end)
                          do (step-all)
                             (unless ,in-rows
                               (setf stepped t)
                               (return))
                             (incf p)))))
      (if (= rows-end (length table))
          ;; every state has a full row, so a transition that leaves the rows
          ;; has the accept bit or is dead, and all others are below 2^30
          (read-while (not (logtest (logior a0 a1 a2 a3 a4 a5) #xc0000000)))
          (read-while (and (< a0 rows-end) (< a1 rows-end)
                           (< a2 rows-end) (< a3 rows-end)
                           (< a4 rows-end) (< a5 rows-end)))))
    (setf (aref states 0) a0 (aref states 1) a1
          (aref states 2) a2 (aref states 3) a3
          (aref states 4) a4 (aref states 5) a5)
    (values (the set-index (- p from)) stepped)))

(defun %lane-hit (set sap states from stride n length)
  "Look for a string that ends in a lane that has read N bytes.  Return the
position where the first one ends and the transition there, or nil if no lane
has found one."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type set-lanes states)
           (type fixnum from)
           (type set-index stride n length))
  (dotimes (lane +set-lanes+ nil)
    (when (>= (aref states lane) +set-accept+)
      ;; an earlier lane may still find one before this one
      (dotimes (earlier lane)
        (let* ((begin (the fixnum (+ from (the fixnum (* earlier stride)))))
               (end (the fixnum (+ begin length))))
          (declare (type fixnum begin end))
          (multiple-value-bind (at state)
              (%advance set sap (the fixnum (+ begin n 1)) end
                        (aref states earlier))
            (when (< (the fixnum at) end)
              (return-from %lane-hit (values at state))))))
      (return (values (the fixnum
                           (+ from (the fixnum (+ (the fixnum (* lane stride))
                                                  n))))
                      (aref states lane))))))

(defun %lanes (set sap from stop state)
  "Do %ADVANCE from FROM to STOP, but in six lanes.  STATE does not accept, and
the span is much longer than the longest string."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from stop)
           (type set-entry state))
  (let* ((overlap (1- (set-longest set)))
         (length (floor (the set-index (+ (the set-index (- stop from))
                                          (* (1- +set-lanes+) overlap)))
                        +set-lanes+))
         (stride (- length overlap))
         (states (make-array +set-lanes+ :element-type '(unsigned-byte 32)
                                         :initial-element 0))
         (n 0))
    (declare (type set-index overlap length stride n)
             (dynamic-extent states))
    (setf (aref states 0) state)
    (loop
      (multiple-value-bind (next stepped)
          (%dense-lanes set sap states from stride n length)
        (declare (type set-index next))
        (setf n next)
        (when (>= n length)
          (return))
        ;; a lane is in a state without a full row, or has found a match
        (unless stepped
          (dotimes (lane +set-lanes+)
            (setf (aref states lane)
                  (%step set (aref states lane)
                         (aref (set-classes set)
                               (sb-sys:sap-ref-8
                                sap (+ from n (* lane stride)))))))))
      (multiple-value-bind (at hit)
          (%lane-hit set sap states from stride n length)
        (when at
          (return-from %lanes (values at hit))))
      (incf n))
    ;; the last lane is short by the bytes left over from the division
    (%advance set sap (the fixnum (+ from (the set-index
                                              (+ (* (1- +set-lanes+) stride)
                                                 length))))
              stop (aref states (1- +set-lanes+)))))

(defun %windowed-search (set sap start end)
  "Do STRING-SET-SEARCH in windows of growing size, each read in six lanes."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (let ((least (max 768 (* 24 (set-longest set))))
        (size +set-first-window+)
        (from (min end (+ start +set-prefix+)))
        (state 0))
    (declare (type fixnum least size from)
             (type set-entry state))
    (multiple-value-bind (at next) (%advance set sap start from state)
      (when (< (the fixnum at) from)
        (return-from %windowed-search at))
      (setf state next))
    (loop while (< from end)
          do (let ((stop (min end (+ from size))))
               (multiple-value-bind (at next)
                   (if (>= (- stop from) least)
                       (%lanes set sap from stop state)
                       (%advance set sap from stop state))
                 (when (< (the fixnum at) stop)
                   (return-from %windowed-search at))
                 (setf state next
                       from stop
                       size (min +set-last-window+ (* 2 size))))))
    end))

(defun %first-search (set sap start end)
  "Do STRING-SET-SEARCH, skipping ahead from the root to a byte that a string
begins with."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (loop with kind = (pf-kind (set-first set))
        with bytes = (pf-lit (set-first set))
        with at of-type fixnum = start
        with state of-type set-entry = 0
        while (< at end)
        do (when (zerop state)
             (setf at (run-sap-byte-prefilter kind bytes sap at end t))
             (when (< at 0)
               (return end)))
           (setf state (%step set state (aref (set-classes set)
                                              (sb-sys:sap-ref-8 sap at))))
           (when (>= state +set-accept+)
             (return at))
           (incf at)
        finally (return end)))

(defun string-set-search (set sap start end)
  "Return the position of a byte of a string of SET in SAP[START..END), or END
if there is none.  No other string ends before that string begins."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end))
  (cond ((set-fat set)
         (fat-teddy-find (set-fat set) sap start end))
        ((set-first set)
         (%first-search set sap start end))
        ((and (set-shallow set) (> (- end start) (+ +set-prefix+ 768)))
         (%windowed-search set sap start end))
        ;; nothing is dead before a match
        (t (values (%advance set sap start end 0)))))

(declaim (inline %length-at))
(defun %length-at (set state)
  "Return the length of the match that ends in STATE."
  (declare (type string-set set)
           (type set-index state))
  (let ((table (set-table set)))
    (the set-index
         ;; a full row holds it after its transitions, shifted by 8 bits;
         ;; other states hold it in the first word, shifted by 9 bits
         (if (< state (set-rows-end set))
             (ash (aref table (+ state (set-width set))) -8)
             (ash (aref table state) -9)))))

(defun string-set-match (set sap at limit)
  "Return where the longest string of SET that begins at AT and ends by LIMIT
ends, or -1 if there is none."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum at limit))
  (loop with classes = (set-classes set)
        with state of-type set-index = 0
        with found of-type fixnum = -1
        for i of-type fixnum from at below limit
        for class of-type (unsigned-byte 8)
          = (aref classes (sb-sys:sap-ref-8 sap i))
        do (setf state (if (= i at)
                           (aref (set-root set) class)
                           (%child-of (set-start set) (set-edges set)
                                      state class)))
           (when (zerop state)
             (return found))
           (when (= (sbit (set-ends set) state) 1)
             (setf found (1+ i)))
        finally (return found)))

(defun %scanned-next (set sap from end)
  "Do STRING-SET-NEXT for a set that has a Fat Teddy scanner."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from end))
  (let ((at (fat-teddy-find (set-fat set) sap from end)))
    (declare (type fixnum at))
    (when (< at end)
      (values at (string-set-match set sap at end)))))

(defun %walked-next (set sap from end)
  "Do STRING-SET-NEXT for a set that is read through its table."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from end))
  (loop with at of-type fixnum = from
        with state of-type set-entry = 0
        with begins of-type fixnum = -1
        with ends of-type fixnum = -1
        do (multiple-value-setq (at state) (%advance set sap at end state))
           (when (or (>= at end) (= state +set-dead+))
             (return (unless (< begins 0)
                       (values begins ends))))
           (setf state (logand state +set-dead+))
           (setf ends (1+ at)
                 begins (- ends (%length-at set state)))
           (incf at)))

(defun string-set-next (set sap from end)
  "Return where the leftmost string of SET in SAP[FROM..END) begins and where
the longest string there ends.  Return nil if there is none."
  (declare (type string-set set)
           (type sb-sys:system-area-pointer sap)
           (type fixnum from end))
  (if (set-fat set)
      (%scanned-next set sap from end)
      (%walked-next set sap from end)))

;;; regex-set.cl ends here
