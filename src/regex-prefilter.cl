;;; regex-prefilter.cl --- fastmap and SIMD prefilter selection for regexps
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

;; Searching for a regexp at every position is slow, so before a regexp is
;; used we look at it for something that is cheap to look for, which a match
;; has to contain or begin with.  This file makes two things from it:
;;
;; The fastmap is the set of bytes that a match can begin with.  A position
;; where the byte is not in the set cannot begin a match, and can be skipped
;; without trying the regexp.  It has a bit for each ASCII byte, and one flag
;; that says whether a character that is not ASCII may begin a match.
;;
;; The prefilter is a way to find the positions to try with SIMD.  Its kind
;; says what it looks for:
;;
;;   :literal         a string that is a fixed number of bytes from the
;;                    start of every match
;;   :lead-cs-literal a run such as [a-z]+, then a string whose first byte
;;                    is not in the run, as in [a-z]+=
;;   :teddy           one of several strings, from 2 to 16 of them
;;   :bol             the match is at the start of a line
;;   :byte, :bytes2,
;;   :bytes4          one to four bytes that a match can begin with
;;   :ascii-lut       up to 48 bytes that a match can begin with, found
;;                    with a table of the two halves of a byte
;;   :none            nothing, so the fastmap is all there is
;;
;; We also look for a string that every match has somewhere in it, even when
;; the prefilter is of another kind.  A text without the string has no match.
;;
;; The last two parts of the file describe regexps that are so simple that
;; they need no matcher at all: one run of bytes from a set, such as [a-z]+,
;; and a string at the end of a line, such as foo$.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(defconstant +re-ascii-lut-limit+ 48
  "The most first bytes for which an :ascii-lut prefilter is made.")

(defconstant +re-teddy-max-literals+ 16
  "Maximum number of alternation branches handled by the :teddy prefilter.")

(defparameter *re-common-characters* " etaoinshrdlcumwfgypbvk
,.-_(){}[]\"'/:;="
  "ASCII characters ordered roughly from most to least common.")

(declaim (type (simple-array character (*)) *re-common-characters*))

(declaim (inline character-frequency))
(defun character-frequency (code)
  "Return how common byte CODE is; higher is more common, 0 is rare."
  (declare (type fixnum code))
  (let ((rank (and (< code 128)
                   (position (code-char code) *re-common-characters*))))
    (if rank (- 100 rank) 0)))

(defun rarest-two (bytes)
  "Return the indices of the two least common bytes of BYTES, a list or a byte
vector, preferring distinct bytes on frequency ties."
  (let ((index -1)
        (first -1)
        (first-code -1)
        (first-frequency most-positive-fixnum)
        (second -1)
        (second-code -1)
        (second-frequency most-positive-fixnum))
    (declare (type fixnum index first first-code first-frequency
                   second second-code second-frequency))
    (flet ((consider (item)
             (let* ((code (if (characterp item) (char-code item) item))
                    (frequency (character-frequency code)))
               (declare (type fixnum code frequency))
               (incf index)
               (cond ((< frequency first-frequency)
                      (when (or (< second 0) (/= code first-code))
                        (setf second first
                              second-code first-code
                              second-frequency first-frequency))
                      (setf first index
                            first-code code
                            first-frequency frequency))
                     ((or (< frequency second-frequency)
                          (and (= frequency second-frequency)
                               (= second-code first-code)
                               (/= code first-code)))
                      (setf second index
                            second-code code
                            second-frequency frequency))))))
      (declare (dynamic-extent #'consider))
      (map nil #'consider bytes))
    (values first (if (< second 0) first second))))

;;; Flattening & literal extraction

(declaim (inline alternativep char-item-p item-width))
(defun alternativep (node)
  (eq (first node) :alt))

(defun flatten-node (node)
  "Return the nodes that NODE matches in sequence, as a list.  A sequence and a
group without an alternative are opened up, so that a string that was written
in parts, such as a(bc)d, is seen as one."
  (case (first node)
    (:seq (mapcan #'flatten-node (rest node)))
    (:group (if (alternativep (third node))
                (list node)
                (flatten-node (third node))))
    (t (list node))))

(declaim (inline ast-flat-items))
(defun ast-flat-items (ast)
  (unless (alternativep ast)
    (flatten-node ast)))

(defun item-width (node &optional (utf8 t))
  "Fixed byte width of NODE when constant, or NIL."
  (case (first node)
    (:char (if (or (not utf8) (< (the fixnum (second node)) 128)) 1 nil))
    ((:any :set :syntax :not-syntax) (if utf8 nil 1))
    ((:assert :empty) 0)
    (t nil)))

(defun char-item-p (item)
  "True if ITEM is a single character."
  (eq (first item) :char))

(defun literal-prefilter (items case-fold utf8)
  "Return (BYTES . OFFSET) for the longest string of two bytes or more in ITEMS
that is OFFSET bytes from the start of every match, or nil."
  ;; We walk along the items.  A character adds to the string we are on, and
  ;; an item that always takes the same number of bytes adds to the offset.
  ;; At the first item that does not, the offsets are not known any more.
  (let ((offset 0)
        (best nil)
        (best-length 1)
        (best-offset 0))
    (declare (type fixnum offset best-length best-offset))
    (loop while items
          do (cond ((char-item-p (first items))
                    (let* ((codes (loop while (and items (char-item-p (first items)))
                                        collect (second (pop items))))
                           (vec (make-literal codes case-fold utf8))
                           (vlen (length vec)))
                      (declare (type ub8-vector vec)
                               (type fixnum vlen))
                      (when (> vlen best-length)
                        (setf best vec
                              best-length vlen
                              best-offset offset))
                      (incf offset vlen)))
                   ((item-width (first items) utf8)
                    (incf offset (item-width (pop items) utf8)))
                   (t
                    (return))))
    (when best
      (cons best best-offset))))

;;; A string that every match has

(defun required-codes (items)
  "Return the codes of the longest string of characters in ITEMS, or nil.
ITEMS are the nodes that the pattern matches in sequence.  Every match has the
string, wherever it is."
  (loop with best = '()
        while items
        do (if (char-item-p (first items))
               (let ((codes (loop while (and items (char-item-p (first items)))
                                  collect (second (pop items)))))
                 (when (> (length codes) (length best))
                   (setf best codes)))
               (pop items))
        finally (return best)))

;;; A choice between strings
;;
;; For a regexp such as foo|bar|baz we look for the beginning of any of the
;; strings with Teddy, a SIMD search.  We give each string one of eight
;; buckets, which are the bits of a byte.  Two tables, for the low half and
;; the high half of a byte, say which buckets a byte may be in at one place in
;; the string.  A byte of the text can begin a string if both its halves have
;; a bucket in common.  The tables for the first byte and for the second byte
;; of the strings are made, and used together.

(defun unwrap-top-alt (ast)
  "The branches of AST if it is an :alt node, in groups or not, else nil."
  (loop (case (first ast)
          (:group (setf ast (third ast)))
          (:seq (if (and (rest ast) (null (cddr ast)))
                    (setf ast (second ast))
                    (return)))
          (t (return))))
  (when (eq (first ast) :alt)
    (rest ast)))

(defun branch-leading-literal (branch case-fold utf8)
  "Return the string that BRANCH begins with, as a byte vector, or nil if it
begins with something else."
  (let* ((items (flatten-node branch))
         (codes (loop while (and items (char-item-p (first items)))
                      collect (second (pop items)))))
    (when codes
      (let ((vec (make-literal codes case-fold utf8)))
        (declare (type ub8-vector vec))
        (when (plusp (length vec))
          vec)))))

(defun teddy-fill-pos-tables (literals pos case-fold &optional runs)
  "Make the tables of the byte at POS of each of LITERALS.  The strings go to
the eight buckets in turn, or if RUNS, in runs of strings next to each other."
  (declare (type simple-vector literals)
           (type fixnum pos))
  (loop with count = (length literals)
        with lo = (make-array 16 :element-type '(unsigned-byte 8)
                                 :initial-element 0)
        with hi = (make-array 16 :element-type '(unsigned-byte 8)
                                 :initial-element 0)
        for lit across literals
        for idx of-type (unsigned-byte 24) from 0
        for bit of-type (unsigned-byte 8)
          = (ash 1 (the (integer 0 7)
                        (if runs (floor (* idx 8) count) (logand idx 7))))
        for b of-type (unsigned-byte 8) = (aref (the ub8-vector lit) pos)
        do (flet ((add-byte (byte)
                    (setf (aref lo (logand byte 15))
                          (logior (aref lo (logand byte 15)) bit)
                          (aref hi (ash byte -4))
                          (logior (aref hi (ash byte -4)) bit))))
             (add-byte b)
             (when (and case-fold (<= 97 b 122))
               (add-byte (- b 32))))
        finally (return (widen-nibble-luts lo hi))))

(defun teddy-by-first-table (literals case-fold)
  "Group LITERALS (sequence of UB8-VECTORs) by first byte."
  (let ((by-first (make-array 256 :initial-element nil)))
    (map nil
         (lambda (literal)
           (declare (type ub8-vector literal))
           (let ((byte (aref literal 0)))
             (push literal (svref by-first byte))
             (when (and case-fold (<= 97 byte 122))
               (push literal (svref by-first (- byte 32))))))
         literals)
    (dotimes (byte 256 by-first)
      (setf (svref by-first byte)
            (coerce (nreverse (the list (svref by-first byte)))
                    'simple-vector)))))

(defun teddy-prefilter (ast case-fold utf8)
  "Return a :teddy prefilter if AST is a choice between 2 to 16 strings, else
nil.  Every branch has to begin with a string."
  (let ((branches (unwrap-top-alt ast)))
    (declare (type list branches))
    (when (and branches (<= 2 (length branches) +re-teddy-max-literals+))
      (let ((lits (mapcar (lambda (b) (branch-leading-literal b case-fold utf8))
                          branches)))
        (when (and (every #'identity lits)
                   ;; Ignoring case, a string with a character that is not
                   ;; ASCII is left to the matcher.
                   (or (not case-fold)
                       (every (lambda (v)
                                (every (lambda (b) (< b 128))
                                       (the ub8-vector v)))
                              lits)))
          (let* ((vec (coerce lits 'simple-vector))
                 (min-len (the fixnum
                               (reduce #'min vec
                                       :key (lambda (v)
                                              (length (the ub8-vector v))))))
                 (wide0 (teddy-fill-pos-tables vec 0 case-fold))
                 (wide1 (when (>= min-len 2)
                          (teddy-fill-pos-tables vec 1 case-fold)))
                 (wide2 (when (>= min-len 3)
                          (teddy-fill-pos-tables vec 2 case-fold))))
            (make-re-prefilter :kind :teddy
                               :offset 0
                               :lit vec
                               :teddy-wide0 wide0
                               :teddy-wide1 wide1
                               :teddy-wide2 wide2
                               :teddy-by-first (teddy-by-first-table vec case-fold)
                               :teddy-min-len min-len
                               :case-fold case-fold)))))))

;;; The bytes a match can begin with
;;
;; FIRST-SET looks at a node of the regexp and returns three values.  The
;; first is the set of ASCII bytes that a match of the node can begin with,
;; as an integer with a bit for each of them.  The second is true if a
;; character that is not ASCII may begin a match.  The third is true if the
;; node may match without reading anything, in which case the node after it
;; can begin the match too.

(declaim (inline code-bits))
(defun code-bits (codes)
  "Return a new ASCII-SET of the ASCII CODES."
  (let ((set (make-ascii-set)))
    (dolist (code codes set)
      (ascii-set-add set code))))

(defun charset-matches-ascii-p (charset code case-fold utf8)
  "True if CHARSET holds the ASCII character CODE, not looking at negation."
  (let ((folded (fold-code code case-fold utf8))
        (mask (cs-class-mask charset)))
    (or (charset-ascii-bit-p charset folded)
        (and (not (zerop mask))
             (loop for class from 0 to 16
                   thereis (and (logbitp class mask)
                                (or (char-class-p code class utf8)
                                    (and case-fold
                                         (char-class-p folded class utf8)))))))))

(declaim (ftype (function (t t t) (values ascii-set t t &optional))
                charset-first-set char-first-set syntax-first-set
                seq-first-set alt-first-set)
         (ftype (function (cons t t)
                          (values ascii-set t t &optional))
                first-set))

(defun charset-first-set (charset case-fold utf8)
  "Return the values of FIRST-SET for a set of characters."
  (loop with set = (make-ascii-set)
        with mask = (cs-class-mask charset)
        with negated = (cs-negated charset)
        for code below 128
        for held = (charset-matches-ascii-p charset code case-fold utf8)
        when (if negated (not held) held)
          do (ascii-set-add set code)
        finally (return (values set
                                (or negated
                                    (plusp (length (cs-ranges charset)))
                                    (and utf8 (/= mask 0)))
                                nil))))

(defun char-first-set (code case-fold utf8)
  "Return the values of FIRST-SET for the character CODE."
  (declare (type fixnum code))
  (let ((folded (fold-code code case-fold utf8)))
    (cond (case-fold
           (let ((ascii (unfold-ascii-codes folded)))
             (values (code-bits ascii)
                     (or (>= code 128) (>= folded 128))
                     nil)))
          ((>= folded 128)
           (values (make-ascii-set) t nil))
          (t
           (values (code-bits (list folded)) nil nil)))))

(defun syntax-first-set (class negated utf8)
  "Return the values of FIRST-SET for a syntax class, such as \\w, or for what
is not in it if NEGATED."
  (declare (type fixnum class))
  (loop with set = (make-ascii-set)
        for code below 128
        for of-class = (if (= class +sword+)
                           (word-code-p code utf8)
                           (space-code-p code utf8))
        when (if negated (not of-class) of-class)
          do (ascii-set-add set code)
        finally (return (values set (or utf8 negated) nil))))

(defun seq-first-set (nodes case-fold utf8)
  "Return the values of FIRST-SET for NODES in sequence.  The first node
counts, and so does each one after a node that may read nothing."
  (let ((set (make-ascii-set))
        (others nil))
    (dolist (node nodes (values set others t))
      (multiple-value-bind (node-set node-others node-null)
          (first-set node case-fold utf8)
        (setf set (ascii-set-union set node-set)
              others (or others node-others))
        (unless node-null
          (return (values set others nil)))))))

(defun alt-first-set (nodes case-fold utf8)
  "Return the values of FIRST-SET for a choice between NODES.  A match can
begin as any of them does."
  (let ((set (make-ascii-set))
        (others nil)
        (nullable nil))
    (dolist (node nodes (values set others nullable))
      (multiple-value-bind (node-set node-others node-null)
          (first-set node case-fold utf8)
        (setf set (ascii-set-union set node-set)
              others (or others node-others)
              nullable (or nullable node-null))))))

(defun first-set (node case-fold utf8)
  "Return the set of bytes that a match of NODE can begin with, whether it may
begin with a character that is not ASCII, and whether it may be empty."
  (declare (type cons node))
  (ecase (first node)
    (:char (char-first-set (second node) case-fold utf8))
    (:any (values (ascii-set-all) t nil))
    (:set (charset-first-set (second node) case-fold utf8))
    (:syntax (syntax-first-set (second node) nil utf8))
    (:not-syntax (syntax-first-set (second node) t utf8))
    ((:assert :empty) (values (make-ascii-set) nil t))
    (:backref (values (ascii-set-all) t t))
    (:group (first-set (third node) case-fold utf8))
    (:seq (seq-first-set (rest node) case-fold utf8))
    (:alt (alt-first-set (rest node) case-fold utf8))
    ;; Repeating changes nothing about what a match begins with, but a node
    ;; that may be repeated no times may be empty.
    (:repeat
     (multiple-value-bind (set others nullable)
         (first-set (second node) case-fold utf8)
       (values set others (or nullable (eql (third node) 0)))))))

;;; Prefilter selection

(declaim (inline starts-line-p))
(defun starts-line-p (items)
  "True if ITEMS begin with ^."
  (let ((item (first items)))
    (and (eq (first item) :assert)
         (eq (second item) :bol))))

(defun literal-kind-prefilter (literal case-fold)
  "Return a :literal prefilter for LITERAL, which is (BYTES . OFFSET), or nil.
Two of its bytes that are rare in text are kept, to be checked first."
  (destructuring-bind (bytes . offset) literal
    (declare (type ub8-vector bytes))
    ;; If case-fold is enabled on non-ASCII literal, let fastmap/VM handle it.
    (when (and case-fold (some (lambda (b) (>= b 128)) bytes))
      (return-from literal-kind-prefilter nil))
    (multiple-value-bind (rare-a rare-b) (rarest-two bytes)
      (make-re-prefilter :kind :literal
                         :offset offset
                         :lit bytes
                         :rare-a rare-a
                         :rare-b rare-b
                         :case-fold case-fold))))

(defun set-prefilter (set others case-fold)
  "Return the prefilter for the bytes in SET, an ASCII-SET of the ASCII bytes
that a match can begin with.  OTHERS is true if a character that is not ASCII
can too, and then there is none.  Up to four bytes are looked for one by one,
and up to +RE-ASCII-LUT-LIMIT+ with a table."
  (declare (type ascii-set set))
  (flet ((made (&rest arguments)
           (apply #'make-re-prefilter :case-fold case-fold arguments)))
    (let ((count (ascii-set-count set)))
      (cond (others
             (made :kind :none))
            ((<= 1 count 4)
             (made :kind (case count (1 :byte) (2 :bytes2) (t :bytes4))
                   :lit (coerce (loop for code below 128
                                      when (ascii-set-member-p set code)
                                        collect code)
                                'ub8-vector)))
            ((<= count +re-ascii-lut-limit+)
             (multiple-value-bind (low high) (build-nibble-luts set)
               (made :kind :ascii-lut
                     :lut-wide (widen-nibble-luts low high))))
            (t
             (made :kind :none))))))

(defun %charset-equivalent-p (a b)
  "True if the sets A and B hold the same characters."
  (declare (type re-charset a b))
  (or (eq a b)
      (and (= (cs-lo a) (cs-lo b))
           (= (cs-hi a) (cs-hi b))
           (= (cs-class-mask a) (cs-class-mask b))
           (eq (cs-negated a) (cs-negated b))
           (equalp (cs-ranges a) (cs-ranges b)))))

(defun %ascii-only-charset-p (cs utf8)
  "True if the 128 bits of CS say all there is to say about it: it has no
ranges, and no class that has characters that are not ASCII."
  (declare (type re-charset cs))
  (and (zerop (length (cs-ranges cs)))
       (or (not utf8)
           ;; :digit (4), :xdigit (11) and :ascii (12) are ASCII-only even in
           ;; UTF-8.
           (zerop (logandc2 (cs-class-mask cs)
                            (logior (ash 1 4) (ash 1 11) (ash 1 12)))))))

(defun %set-node-bits (node case-fold utf8)
  "The ASCII-SET of NODE if it is one character of a set, or nil."
  (case (first node)
    (:char (let ((code (second node)))
             (and (typep code '(integer 0 127))
                  (%fold-ascii-bits (ascii-set-of code) case-fold))))
    (:set (let ((cs (second node)))
            (and (not (cs-negated cs))
                 (%ascii-only-charset-p cs utf8)
                 (%fold-ascii-bits (cs-bits cs)
                                   case-fold))))))

(defun %fold-ascii-bits (bits case-fold)
  "Return BITS, with the other case of each letter in it too if CASE-FOLD.
The result may be BITS itself, so do not change it."
  (declare (type ascii-set bits))
  (if (not case-fold)
      bits
      (let ((out (make-ascii-set (ascii-set-lo bits) (ascii-set-hi bits))))
        (dotimes (code 128 out)
          (when (ascii-set-member-p bits code)
            (dolist (twin (unfold-ascii-codes (fold-code code t nil)))
              (ascii-set-add out twin)))))))

(defun lead-cs-literal-prefilter (items case-fold utf8 delim)
  "Return a :lead-cs-literal prefilter if ITEMS are optional leading word
assertions, a run of one ASCII set (bounded or unbounded), a string, and then
more (e.g. [a-z]+= or \\b[a-z]+ing\\b or [a-z]{20}x).  Else return nil."
  ;; A match has the string, and before it a run of the set that is at least
  ;; LEAD-MIN long (and at most LEAD-MAX when non-negative).  So we look for
  ;; the string, and see how far the run goes back from it.  That is cheaper
  ;; than looking for the run, which most text has a lot of.  The set must not
  ;; take the line delimiter, so that the run stays in one line.
  (loop while (and (consp items)
                   (consp (first items))
                   (or (eq (first (first items)) :empty)
                       (and (eq (first (first items)) :assert)
                            (member (second (first items))
                                    '(:wordbound :wordbeg)))))
        do (pop items))
  (let ((cs nil)
        (lead-min 0)
        (lead-max -1)
        (rest nil))
    (cond
      ;; [cs]+, [cs]*, [cs]{k}, [cs]{m,n}, [cs]{k,}
      ((and (consp items)
            (consp (first items))
            (eq (first (first items)) :repeat)
            (consp (second (first items)))
            (eq (first (second (first items))) :set)
            (>= (repeat-min (first items)) 0)
            (or (< (repeat-max (first items)) 0)
                (and (>= (repeat-max (first items)) (repeat-min (first items)))
                     (plusp (repeat-max (first items))))))
       (setf cs (second (second (first items)))
             lead-min (repeat-min (first items))
             lead-max (repeat-max (first items))
             rest (rest items)))
      ;; BRE [cs][cs]*
      ((and (consp items) (consp (cdr items))
            (eq (first (first items)) :set)
            (eq (first (second items)) :repeat)
            (consp (second (second items)))
            (eq (first (second (second items))) :set)
            (zerop (repeat-min (second items)))
            (< (repeat-max (second items)) 0)
            (%charset-equivalent-p (second (first items))
                                   (second (second (second items)))))
       (setf cs (second (first items))
             lead-min 1
             lead-max -1
             rest (cddr items))))
    (when (and cs rest (char-item-p (first rest))
               (not (cs-negated cs))
               (%ascii-only-charset-p cs utf8))
      (let* ((codes (loop while (and rest (char-item-p (first rest)))
                          collect (second (pop rest))))
             (vec (the ub8-vector (make-literal codes case-fold utf8))))
        (when (and (plusp (length vec))
                   (not (and case-fold
                             (some (lambda (b)
                                     (>= (the (unsigned-byte 8) b) 128))
                                   vec))))
          (let* ((raw-bits (cs-bits cs))
                 (bits (%fold-ascii-bits raw-bits case-fold))
                 (b0 (aref vec 0)))
            (when (and (not (ascii-set-empty-p bits))
                       (not (ascii-set-member-p bits delim))
                       (or (not (ascii-set-member-p bits b0))
                           (>= (length vec) 2)
                           (> (ascii-set-count bits) 4)))
              (multiple-value-bind (rare-a rare-b) (rarest-two vec)
                (let ((pf (make-re-prefilter :kind :lead-cs-literal
                                             :offset 0
                                             :lit vec
                                             :rare-a rare-a
                                             :rare-b rare-b
                                             :lead-min lead-min
                                             :lead-max lead-max
                                             :lead-cr (%positive-run bits delim)
                                             :case-fold case-fold)))
                  (setf (pf-lead-lo pf) (ascii-set-lo bits)
                        (pf-lead-hi pf) (ascii-set-hi bits))
                  pf)))))))))

(defun make-prefilter (regexp set others nullable)
  "Return the prefilter of REGEXP.  SET, OTHERS and NULLABLE are what FIRST-SET
says about it.  We choose the first of these that can be made, which is the
one that rules out the most: a string, a run and a string, the start of a
line, a choice between strings, and last the first bytes.  A regexp that may
match the empty string can have no prefilter, as every position is a match."
  (let* ((case-fold (re-case-fold regexp))
         (utf8 (re-utf8 regexp))
         (delim (re-line-delim regexp))
         (ast (re-ast regexp))
         (items (ast-flat-items ast))
         (usable (not nullable))
         (literal (and usable items (literal-prefilter items case-fold utf8)))
         (lit-pf (and literal (literal-kind-prefilter literal case-fold)))
         (lead-cs-pf (and usable (not lit-pf) items
                          (lead-cs-literal-prefilter items case-fold utf8 delim))))
    (cond ((not usable)
           (make-re-prefilter :kind :none :case-fold case-fold))
          (lit-pf
           lit-pf)
          (lead-cs-pf
           lead-cs-pf)
          ((and items (starts-line-p items))
           (make-re-prefilter :kind :bol :case-fold case-fold))
          ((teddy-prefilter ast case-fold utf8))
          (t
           (set-prefilter set others case-fold)))))

(declaim (inline set-fastmap))
(defun set-fastmap (regexp set others nullable)
  "Keep what FIRST-SET says about REGEXP in its slots, with the set as two
64 bit halves."
  (declare (type ascii-set set))
  (setf (re-fastmap-lo regexp) (ascii-set-lo set)
        (re-fastmap-hi regexp) (ascii-set-hi set)
        (re-fastmap-non-ascii regexp) (and others t)
        (re-can-be-null regexp) (and nullable t)))

(declaim (inline required-prefilter))
(defun required-prefilter (regexp)
  "Return a prefilter for a string that every match of REGEXP has, or nil.

It is nil also where the prefilter of REGEXP already looks for a string."
  (unless (member (pf-kind (re-prefilter regexp))
                  '(:literal :teddy :lead-cs-literal))
    (let ((codes (required-codes (ast-flat-items (re-ast regexp))))
          (case-fold (re-case-fold regexp)))
      (and codes
           (literal-kind-prefilter
            (cons (make-literal codes case-fold (re-utf8 regexp)) 0)
            case-fold)))))

(defun analyze-regexp (regexp)
  "Work out the fastmap, the prefilter and the required string of REGEXP, and
keep them in it.  Return REGEXP."
  (multiple-value-bind (set others nullable)
      (first-set (re-ast regexp) (re-case-fold regexp) (re-utf8 regexp))
    (set-fastmap regexp set others nullable)
    (setf (re-prefilter regexp) (make-prefilter regexp set others nullable)
          (re-required regexp) (required-prefilter regexp))
    regexp))

;;; A regexp that is one run of a set
;;
;; Some regexps, such as [a-z]+, \w+ and [^,]+, match a run of bytes of one
;; set and nothing else.  For those no matcher is needed.  A match is found by
;; looking for the first byte of the set, and then for the first byte after it
;; that is not.  A CHARSET-RUN says how to do that with SIMD.  Its KIND
;; chooses the cheapest way for the set:
;;
;;   :range       the set is one range of ASCII bytes, such as [0-9]
;;   :range2      two ranges, such as [a-zA-Z]
;;   :pos-lut     any other set, with a table of the two halves of a byte
;;   :neg-bytes2  a set with a ^ where the run stops at one or two bytes
;;   :neg-range   a set with a ^ where the run stops at one range of bytes
;;   :neg-lut     any other set with a ^
;;   :utf8-syntax a run of letters, or of \w, \W, \s or \S, where characters
;;                that are not ASCII are decided one by one
;;
;; A run never goes over the line delimiter, so that a match stays in one line.

;; The 64-bit slots are boxed when read through their accessors.
(declaim (inline make-charset-run))
(declaim (sb-ext:muffle-conditions sb-ext:compiler-note))
(defstruct (charset-run (:conc-name cr-) (:copier nil))
  ;; :range, :range2, :pos-lut, :neg-bytes2, :neg-range, :neg-lut, or :utf8-syntax
  (kind :pos-lut :type keyword)
  (lo0 0 :type (unsigned-byte 8))
  (span0 0 :type (unsigned-byte 8))
  (lo1 0 :type (unsigned-byte 8))
  (span1 0 :type (unsigned-byte 8))
  (b0 0 :type (unsigned-byte 8))
  (b1 0 :type (unsigned-byte 8))
  (delim 10 :type (unsigned-byte 8))
  (lut-wide nil :type (or null (simple-array (unsigned-byte 8) (128))))
  ;; Non-NIL when an ASCII-only :pos-lut / :neg-lut matches a SWAR syntax mask
  ;; (:word, :not-word, :space, :not-space).
  (swar-syntax nil :type (member nil :word :not-word :space :not-space))
  ;; Non-NIL for UTF-8 \w+, \W+, \s+, \S+: :word, :not-word, :space, :not-space
  (utf8-syntax nil :type (member nil :word :not-word :space :not-space
                                 :classes :not-classes))
  ;; For :classes and :not-classes: the character classes of the set, which
  ;; decide the characters above 127.
  (class-mask 0 :type fixnum)
  (ascii-lo 0 :type (unsigned-byte 64))
  (ascii-hi 0 :type (unsigned-byte 64)))
(declaim (sb-ext:unmuffle-conditions sb-ext:compiler-note))

(defun %build-utf8-classes-run (regexp line-delim)
  "Return a CHARSET-RUN for UTF-8 [[:alpha:]]+, [[:alnum:]]+ and any other set
of classes and ASCII characters, or its negation, with no ranges and no
groups.  Return nil if REGEXP is not such a run.  ASCII bytes are decided
with a table, and other characters one by one, by their class."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) line-delim))
  (let ((ops (re-ops regexp))
        (consts (re-consts regexp)))
    (when (and (re-utf8 regexp)
               (not (re-case-fold regexp))
               (zerop (re-group-count regexp))
               (= (length ops) 3)
               (= (re-word-op (aref ops 2)) +re-succeed+)
               (= (re-word-op (aref ops 0)) +re-charset+)
               (= (re-word-op (aref ops 1)) +re-skip-charset+))
      (let ((cs (svref consts (re-word-operand (aref ops 0)))))
        (when (and (%charset-equivalent-p
                    cs (svref consts (re-word-operand (aref ops 1))))
                   (zerop (length (cs-ranges cs)))
                   (plusp (cs-class-mask cs)))
          (let* ((neg (cs-negated cs))
                 (bits (ascii-set-without
                        (if neg
                            (ascii-set-complement (cs-bits cs))
                            (cs-bits cs))
                        line-delim)))
            (multiple-value-bind (low high) (build-nibble-luts bits)
              (make-charset-run :kind :utf8-syntax
                                :delim line-delim
                                :lut-wide (widen-nibble-luts low high)
                                :utf8-syntax (if neg :not-classes :classes)
                                :class-mask (cs-class-mask cs)
                                :ascii-lo (ascii-set-lo bits)
                                :ascii-hi (ascii-set-hi bits)))))))))

(defun %build-utf8-syntax-run (regexp line-delim)
  "Return a CHARSET-RUN for UTF-8 \\w+, \\W+, \\s+ and \\S+ with no groups, or
nil if REGEXP is not one of those.  ASCII bytes are decided with a table, and
other characters one by one."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) line-delim))
  (let ((ops (re-ops regexp)))
    (when (and (re-utf8 regexp)
               (zerop (re-group-count regexp))
               (= (length ops) 3)
               (= (re-word-op (aref ops 2)) +re-succeed+))
      (let* ((w0 (aref ops 0))
             (w1 (aref ops 1))
             (op0 (re-word-op w0))
             (op1 (re-word-op w1))
             (a0 (re-word-operand w0))
             (a1 (re-word-operand w1)))
        (when (and (= a0 a1)
                   (or (and (= op0 +re-syntaxspec+) (= op1 +re-skip-syntax+))
                       (and (= op0 +re-notsyntaxspec+) (= op1 +re-skip-notsyntax+))))
          (let* ((neg (= op0 +re-notsyntaxspec+))
                 (word-p (= a0 +sword+))
                 (mode (if word-p
                           (if neg :not-word :word)
                           (if neg :not-space :space)))
                 (bits (make-ascii-set)))
            (dotimes (code 128)
              (let ((in-class (if word-p
                                  (word-code-p code nil)
                                  (space-code-p code nil))))
                (when (if neg (not in-class) in-class)
                  (ascii-set-add bits code))))
            ;; Never consume LINE-DELIM across record boundaries.
            (setf bits (ascii-set-without bits line-delim))
            (multiple-value-bind (low high) (build-nibble-luts bits)
              (make-charset-run :kind :utf8-syntax
                                :delim line-delim
                                :lut-wide (widen-nibble-luts low high)
                                :utf8-syntax mode
                                :ascii-lo (ascii-set-lo bits)
                                :ascii-hi (ascii-set-hi bits)))))))))

(defun extract-charset-run-spec (regexp)
  "If REGEXP is a run of ASCII characters of one set with no groups, return the
bits of the set and whether it is negated.  Else return nil.  The set may be
[cs]+, [cs][cs]*, a single byte repeated such as a+, or \\w+, \\W+, \\s+ or
\\S+ when bytes are not read as UTF-8."
  (declare (type compiled-regexp regexp))
  (let ((ops (re-ops regexp))
        (consts (re-consts regexp))
        (utf8 (re-utf8 regexp))
        (case-fold (re-case-fold regexp)))
    (unless (and (zerop (re-group-count regexp))
                 (= (length ops) 3)
                 (= (re-word-op (aref ops 2)) +re-succeed+))
      (return-from extract-charset-run-spec (values nil nil)))
    (let* ((w0 (aref ops 0))
           (w1 (aref ops 1))
           (op0 (re-word-op w0))
           (op1 (re-word-op w1))
           (a0 (re-word-operand w0))
           (a1 (re-word-operand w1)))
      (cond
        ;; [cs]+ (ERE / GNU BRE) or [cs][cs]* (POSIX BRE)
        ((and (= op0 +re-charset+) (= op1 +re-skip-charset+))
         (let ((cs0 (the re-charset (svref consts a0)))
               (cs1 (the re-charset (svref consts a1))))
           (when (and (%charset-equivalent-p cs0 cs1)
                      (%ascii-only-charset-p cs0 utf8))
             (let ((bits (cs-bits cs0)))
               (values (%fold-ascii-bits bits case-fold) (cs-negated cs0))))))
        ;; Single ASCII byte repetition: a+, ` +`
        ((and (= op0 +re-exactn+) (= op1 +re-skip-charset+))
         (let ((lit (the ub8-vector (svref consts a0)))
               (cs1 (the re-charset (svref consts a1))))
           (when (and (= (length lit) 1)
                      (< (aref lit 0) 128)
                      (not (cs-negated cs1))
                      (zerop (length (cs-ranges cs1)))
                      (zerop (cs-class-mask cs1))
                      (ascii-set= (cs-bits cs1) (ascii-set-of (aref lit 0))))
             (values (%fold-ascii-bits (ascii-set-of (aref lit 0)) case-fold)
                     nil))))
        ;; C-locale \w+, \W+, \s+, \S+
        ((and (not utf8)
              (= a0 a1)
              (or (and (= op0 +re-syntaxspec+) (= op1 +re-skip-syntax+))
                  (and (= op0 +re-notsyntaxspec+) (= op1 +re-skip-notsyntax+))))
         (let ((bits (make-ascii-set))
               (neg (= op0 +re-notsyntaxspec+)))
           (dotimes (code 128)
             (when (if (= a0 +sword+)
                       (word-code-p code nil)
                       (space-code-p code nil))
               (ascii-set-add bits code)))
           (values bits neg)))
        (t
         (values nil nil))))))

(defun %single-ascii-range (bits)
  "If BITS is one range of bytes with none left out, return where it begins
and how many bytes after the first it has."
  (declare (type ascii-set bits))
  (unless (ascii-set-empty-p bits)
    (let* ((lo (ascii-set-first bits))
           (span (- (ascii-set-last bits) lo)))
      (when (= (ascii-set-count bits) (1+ span))
        (values lo span)))))

(defun %two-ascii-ranges (bits)
  "If BITS is two ranges of bytes, return where each begins and how many bytes
after the first it has."
  (declare (type ascii-set bits))
  (unless (ascii-set-empty-p bits)
    (loop with lo0 = (ascii-set-first bits)
          with rem = (make-ascii-set (ascii-set-lo bits) (ascii-set-hi bits))
          for k from lo0 below 128
          while (ascii-set-member-p bits k)
          do (ascii-set-remove rem k)
          finally (let ((span0 (- k lo0 1)))
                    (multiple-value-bind (lo1 span1) (%single-ascii-range rem)
                      (when lo1
                        (return (values lo0 span0 lo1 span1))))))))

(defun build-charset-run (regexp line-delim)
  "Return a CHARSET-RUN for REGEXP if it is one run of a set, else nil.  A run
does not go over the line delimiter LINE-DELIM."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) line-delim))
  (multiple-value-bind (bits negated-p) (extract-charset-run-spec regexp)
    (if bits
        (%charset-run-from-bits bits negated-p line-delim)
        (or (%build-utf8-syntax-run regexp line-delim)
            (%build-utf8-classes-run regexp line-delim)))))

(defun %ascii-word-set ()
  (let ((set (make-ascii-set)))
    (dotimes (code 128 set)
      (when (word-code-p code nil)
        (ascii-set-add set code)))))

(defun %ascii-space-set ()
  (let ((set (make-ascii-set)))
    (dotimes (code 128 set)
      (when (space-code-p code nil)
        (ascii-set-add set code)))))

(defun %detect-swar-syntax (bits negated-p line-delim)
  "Return :WORD, :NOT-WORD, :SPACE, or :NOT-SPACE if the ASCII-only run defined
by BITS and NEGATED-P (stopping at LINE-DELIM) matches a SWAR syntax mask."
  (declare (type ascii-set bits)
           (type (unsigned-byte 8) line-delim))
  (if negated-p
      (let ((stops (ascii-set-with bits line-delim)))
        (cond ((ascii-set= stops (ascii-set-with (%ascii-word-set) line-delim))
               :not-word)
              ((ascii-set= stops (ascii-set-with (%ascii-space-set) line-delim))
               :not-space)
              (t nil)))
      (let ((match (ascii-set-without bits line-delim)))
        (cond ((ascii-set= match (ascii-set-without (%ascii-word-set) line-delim))
               :word)
              ((ascii-set= match (ascii-set-without (%ascii-space-set) line-delim))
               :space)
              (t nil)))))

(defun %lut-run (kind set line-delim &optional swar-syntax)
  "Return a CHARSET-RUN of KIND that tells the bytes of the ASCII-SET SET with
a table."
  (declare (type ascii-set set)
           (type (unsigned-byte 8) line-delim))
  (multiple-value-bind (low high) (build-nibble-luts set)
    (make-charset-run :kind kind
                      :delim line-delim
                      :lut-wide (widen-nibble-luts low high)
                      :swar-syntax swar-syntax)))

(defun %positive-run (bits line-delim)
  "Return the CHARSET-RUN of the ASCII bytes BITS, or nil if there are none
other than LINE-DELIM.  It is one range or two if the set is that, else a
table."
  (declare (type ascii-set bits)
           (type (unsigned-byte 8) line-delim))
  (let ((match-bits (ascii-set-without bits line-delim)))
    (unless (ascii-set-empty-p match-bits)
      (or (multiple-value-bind (lo0 span0) (%single-ascii-range match-bits)
            (and lo0
                 (make-charset-run :kind :range :lo0 lo0 :span0 span0
                                   :delim line-delim)))
          (multiple-value-bind (lo0 span0 lo1 span1)
              (%two-ascii-ranges match-bits)
            (and lo0
                 (make-charset-run :kind :range2
                                   :lo0 lo0 :span0 span0 :lo1 lo1 :span1 span1
                                   :delim line-delim)))
          (%lut-run :pos-lut match-bits line-delim
                    (%detect-swar-syntax bits nil line-delim))))))

(defun %stop-bytes (bits line-delim)
  "Return the bytes of BITS and LINE-DELIM, least first."
  (declare (type ascii-set bits)
           (type (unsigned-byte 8) line-delim))
  (sort (adjoin line-delim
                (loop for code below 128
                      when (ascii-set-member-p bits code)
                        collect code))
        #'<))

(defun %negated-run (bits line-delim)
  "Return the CHARSET-RUN of the bytes that are not in the ASCII bytes BITS.
A run stops at a byte of BITS, and at LINE-DELIM.  It is two bytes to stop at
if there are no more, or one range, else a table."
  (declare (type ascii-set bits)
           (type (unsigned-byte 8) line-delim))
  (let ((stops (%stop-bytes bits line-delim)))
    (or (and (<= (length stops) 2)
             (make-charset-run :kind :neg-bytes2
                               :b0 (first stops)
                               :b1 (or (second stops) (first stops))
                               :delim line-delim))
        (multiple-value-bind (lo0 span0)
            (%single-ascii-range (ascii-set-without bits line-delim))
          (and lo0
               (make-charset-run :kind :neg-range :lo0 lo0 :span0 span0
                                 :delim line-delim)))
        (%lut-run :neg-lut (ascii-set-with bits line-delim) line-delim
                  (%detect-swar-syntax bits t line-delim)))))

(defun %charset-run-from-bits (bits negated-p line-delim)
  "Return the CHARSET-RUN of the ASCII BITS, or of the bytes that are not in
them if NEGATED-P, or nil if the run would be empty."
  (declare (type ascii-set bits)
           (type (unsigned-byte 8) line-delim))
  (if negated-p
      (%negated-run bits line-delim)
      (%positive-run bits line-delim)))

(defun %build-syntax-stop-lut (pred)
  "Return a table of the ASCII bytes for which PRED is false, which are the
ones that end a run of \\w, \\s and the like."
  (declare (type function pred))
  (let ((stop-bits (make-ascii-set)))
    (dotimes (code 128)
      (unless (funcall pred code nil)
        (ascii-set-add stop-bits code)))
    (multiple-value-bind (lo hi) (build-nibble-luts stop-bits)
      (widen-nibble-luts lo hi))))

(eval-when (:load-toplevel :execute)
  (setf *word-stop-lut-wide*     (%build-syntax-stop-lut #'word-code-p)
        *notword-stop-lut-wide*  (%build-syntax-stop-lut (lambda (c u) (not (word-code-p c u))))
        *space-stop-lut-wide*    (%build-syntax-stop-lut #'space-code-p)
        *notspace-stop-lut-wide* (%build-syntax-stop-lut (lambda (c u) (not (space-code-p c u))))))

;;; A regexp that is a string at the end of a line
;;
;; A regexp such as foo$, [a-z]*foo$ or [a-z]+$ needs no matcher either.  An
;; EOL-SUFFIX holds the string LIT, and the set of bytes that may come before
;; it, if any, as two 64 bit halves.  A line matches if it ends in the
;; string, and, when there is a set, the bytes before the string are of it, at
;; least MIN-PREFIX of them.

;; The 64-bit slots are boxed when read through their accessors.
(declaim (inline make-eol-suffix))
(declaim (sb-ext:muffle-conditions sb-ext:compiler-note))
(defstruct (eol-suffix (:conc-name es-) (:copier nil))
  (lit (make-array 0 :element-type '(unsigned-byte 8)) :type ub8-vector)
  (case-fold nil :type boolean)
  (has-prefix nil :type boolean)
  (cs-lo 0 :type (unsigned-byte 64))
  (cs-hi 0 :type (unsigned-byte 64))
  (min-prefix 0 :type fixnum)
  (delim 10 :type (unsigned-byte 8)))

(declaim (sb-ext:unmuffle-conditions sb-ext:compiler-note))

(defun %extract-eol-prefix-bits (node case-fold utf8 delim)
  "Return the bits of the ASCII bytes that the node NODE takes, or nil if it
may take others, or the line delimiter DELIM.  NODE is a character, a set that
is not negated, or in the C locale a syntax class."
  (let ((raw-bits
          (case (first node)
            (:set
             (let ((cs (second node)))
               (when (and (not (cs-negated cs)) (%ascii-only-charset-p cs utf8))
                 (cs-bits cs))))
            (:char
             (let ((code (the fixnum (second node))))
               (when (< code 128)
                 (ascii-set-of code))))
            (:syntax
             (when (not utf8)
               (let ((bits (make-ascii-set)) (cls (the fixnum (second node))))
                 (dotimes (c 128 bits)
                   (when (if (= cls +sword+) (word-code-p c nil) (space-code-p c nil))
                     (ascii-set-add bits c))))))
            (t nil))))
    (when raw-bits
      (let ((folded (%fold-ascii-bits raw-bits case-fold)))
        (when (and (not (ascii-set-empty-p folded))
                   (not (ascii-set-member-p folded delim)))
          folded)))))

(defun %eol-parts (items)
  "If ITEMS end with $, return true, the items before the string that comes
before the $, and the codes of that string.  Else return nil."
  (declare (type list items))
  (let ((tail (first (last items))))
    (when (and (consp tail)
               (eq (first tail) :assert)
               (member (second tail) '(:eol :eos)))
      (let* ((rev (rest (reverse items)))
             (count (or (position-if-not #'char-item-p rev) (length rev))))
        (declare (type list rev))
        (values t
                (reverse (nthcdr count rev))
                (reverse (mapcar #'second (subseq rev 0 count))))))))

(defun %eol-prefix-run (prefix case-fold utf8 delim)
  "If PREFIX is a run of ASCII characters of one set, as in [cs]*, [cs]+,
[cs]{m,} or the [cs][cs]* of a basic regexp, return the bits of the set and
the least number of characters in the run.  Else return nil."
  (declare (type list prefix))
  (cond ((and (null (rest prefix))
              (eq (first (first prefix)) :repeat)
              (>= (repeat-min (first prefix)) 0)
              (< (repeat-max (first prefix)) 0))
         (values (%extract-eol-prefix-bits (second (first prefix))
                                           case-fold utf8 delim)
                 (repeat-min (first prefix))))
        ((and (= (length prefix) 2)
              (eq (first (first prefix)) :set)
              (eq (first (second prefix)) :repeat)
              (consp (second (second prefix)))
              (eq (first (second (second prefix))) :set)
              (zerop (repeat-min (second prefix)))
              (< (repeat-max (second prefix)) 0)
              (%charset-equivalent-p (second (first prefix))
                                     (second (second (second prefix)))))
         (values (%extract-eol-prefix-bits (first prefix)
                                           case-fold utf8 delim)
                 1))))

(defun build-eol-suffix (regexp line-delim)
  "Return an EOL-SUFFIX for REGEXP if it is $, a string and $, or a run of a
set before them, as in [cs]*lit$, [cs]+$ or [cs][cs]*lit$, and has no groups.
Else return nil."
  (declare (type compiled-regexp regexp)
           (type (unsigned-byte 8) line-delim))
  (let ((items (ast-flat-items (re-ast regexp)))
        (case-fold (re-case-fold regexp))
        (utf8 (re-utf8 regexp)))
    (when (and items
               (zerop (re-group-count regexp))
               (not (re-multiline regexp)))
      (multiple-value-bind (found prefix codes) (%eol-parts items)
        (let ((lit (the ub8-vector
                        (if codes
                            (make-literal codes case-fold utf8)
                            (make-array 0 :element-type '(unsigned-byte 8))))))
          (cond ((or (not found)
                     (find line-delim lit)
                     (and case-fold
                          (some (lambda (b)
                                  (>= (the (unsigned-byte 8) b) 128))
                                lit)))
                 nil)
                ((null prefix)
                 (make-eol-suffix :lit lit :case-fold case-fold
                                  :has-prefix nil :delim line-delim))
                (t
                 (multiple-value-bind (bits min-prefix)
                     (%eol-prefix-run prefix case-fold utf8 line-delim)
                   (when bits
                     (make-eol-suffix :lit lit
                                      :case-fold case-fold
                                      :has-prefix t
                                      :cs-lo (ascii-set-lo bits)
                                      :cs-hi (ascii-set-hi bits)
                                      :min-prefix min-prefix
                                      :delim line-delim))))))))))

;;; regex-prefilter.cl ends here
