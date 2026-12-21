;;; regex-glushkov.cl --- 64-bit bit-parallel Glushkov (LimEx) NFA line scanner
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

;;; A 64-bit bit-parallel Glushkov (position) NFA for line-oriented boolean
;;; search, designed for DFA-exploding bounded repeats (such as `a.{0,30}x' or
;;; `(foo|bar).{0,20}(baz|qux)') and literal-free patterns up to 63 positions.
;;;
;;; Positions occupy bits 0..62; bit 63 (+GLUSHKOV-BAIL-BIT+) is reserved as a
;;; zero-overhead UTF-8 bail sentinel.  When a high byte (>= 128) arrives while
;;; any multi-byte-capable position is armed, bit 63 fires in the same check as
;;; acceptance, returning the line to the caller so DFA-CERTAIN-P delegates
;;; that non-ASCII line to the exact UTF-8 engine.
;;;
;;; Bounded optional repeats {low,high} are unrolled right-nested so sequential
;;; advances stay on SHIFT1-MASK and all optional exits collapse into a single
;;; exceptional transition group.  The struct is immutable after construction
;;; and may be shared freely across worker threads.

;;; Code:

(in-package #:cons-re)

(declaim (optimize (speed 3) (safety 1)))

(deftype u64-vector () '(simple-array (unsigned-byte 64) (*)))

(defconstant +glushkov-max-positions+ 63
  "Maximum number of character positions (bits 0..62; bit 63 is UTF-8 bail).")

(defconstant +glushkov-bail-bit+ (ash 1 63)
  "Bit 63 sentinel fired when a high byte hits an armed multi-byte position.")

(defconstant +glushkov-first-window+ 512
  "Smallest search window; switches to 4-lane lockstep above this size.")

(defconstant +glushkov-last-window+ (* 64 1024)
  "Largest search window for 4-lane lockstep scanning.")

(defconstant +glushkov-blowup-min-repeat+ 10
  "Minimum bounded repeat length after an overlapping prefix to prefer Glushkov.")

;; The 64-bit slots are boxed when read through out-of-line accessors.
(declaim (sb-ext:muffle-conditions sb-ext:compiler-note))
(defstruct (glushkov-nfa (:conc-name gl-) (:copier nil)
                         (:constructor %make-glushkov-nfa))
  "Immutable 64-bit Glushkov NFA over single-byte transitions."
  (reach (make-array 256 :element-type '(unsigned-byte 64) :initial-element 0)
   :type (simple-array (unsigned-byte 64) (256)))
  (init 0 :type (unsigned-byte 64))
  (accept 0 :type (unsigned-byte 64))
  (done 0 :type (unsigned-byte 64))
  (self 0 :type (unsigned-byte 64))
  (shift1 0 :type (unsigned-byte 64))
  (exc-count 0 :type (integer 0 64))
  (exc-all-src 0 :type (unsigned-byte 64))
  (exc-src0 0 :type (unsigned-byte 64))
  (exc-dst0 0 :type (unsigned-byte 64))
  (exc-src1 0 :type (unsigned-byte 64))
  (exc-dst1 0 :type (unsigned-byte 64))
  (exc-srcs (make-array 0 :element-type '(unsigned-byte 64)) :type u64-vector)
  (exc-dsts (make-array 0 :element-type '(unsigned-byte 64)) :type u64-vector)
  ;; Dispatch shape: :shift-pure, :shift, :exc1-pure, :exc1, :exc2, or :general
  (shape :general :type keyword)
  ;; True when a terminal $ position may fire on virtual newline at EOF
  (has-eol nil :type boolean)
  ;; Optional ASCII prefilter for state == 0 skipping
  (first-pf nil :type (or null re-prefilter))
  (first-sparse-p nil :type boolean))
(declaim (sb-ext:unmuffle-conditions sb-ext:compiler-note))

;;; Berry-Sethi AST compilation

(declaim (sb-ext:muffle-conditions sb-ext:compiler-note))
(defstruct (gl-builder (:conc-name glb-) (:copier nil))
  (case-fold nil :type boolean)
  (utf8 t :type boolean)
  (delim 10 :type (unsigned-byte 8))
  (count 0 :type fixnum)
  (reach (make-array 256 :element-type '(unsigned-byte 64) :initial-element 0)
   :type (simple-array (unsigned-byte 64) (256)))
  (follow (make-array +glushkov-max-positions+
                      :element-type '(unsigned-byte 64) :initial-element 0)
   :type (simple-array (unsigned-byte 64) (#.+glushkov-max-positions+)))
  (mb-mask 0 :type (unsigned-byte 64))
  (eol-mask 0 :type (unsigned-byte 64)))
(declaim (sb-ext:unmuffle-conditions sb-ext:compiler-note))

(defun %gl-alloc-pos (b)
  (declare (type gl-builder b))
  (let ((p (glb-count b)))
    (declare (type fixnum p))
    (when (>= p +glushkov-max-positions+)
      (throw 'glushkov-too-large nil))
    (setf (glb-count b) (1+ p))
    p))

(defun %gl-add-follow (b src-mask dst-mask)
  "Add DST-MASK to FOLLOW[q] for every set position bit q in SRC-MASK."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) src-mask dst-mask))
  (when (and (plusp src-mask) (plusp dst-mask))
    (let ((follow (glb-follow b))
          (m src-mask))
      (declare (type (unsigned-byte 64) m))
      (loop while (plusp m)
            do (let ((q (the (mod 64) (ftzcnt m))))
                 (setf (aref follow q) (logior (aref follow q) dst-mask))
                 (setf m (logand m (1- m))))))))

(defun %gl-mark-byte (b pos byte)
  (declare (type gl-builder b)
           (type (integer 0 62) pos)
           (type (unsigned-byte 8) byte))
  (unless (= byte (glb-delim b))
    (let ((reach (glb-reach b)))
      (setf (aref reach byte) (logior (aref reach byte) (ash 1 pos))))))

(defun %gl-mark-mb (b pos)
  (declare (type gl-builder b)
           (type (integer 0 62) pos))
  (setf (glb-mb-mask b) (logior (glb-mb-mask b) (ash 1 pos))))

(defun %gl-compile-char (b code)
  (declare (type gl-builder b)
           (type fixnum code))
  (let ((utf8 (glb-utf8 b))
        (fold (glb-case-fold b)))
    (cond
      ((< code 128)
       (let ((p (%gl-alloc-pos b)))
         (if fold
             (progn
               (dolist (c (unfold-ascii-codes (fold-code code t nil)))
                 (%gl-mark-byte b p c))
               (when (and utf8 (alpha-char-p (code-char code)))
                 (%gl-mark-mb b p)))
             (%gl-mark-byte b p code))
         (let ((bit (ash 1 p)))
           (values bit bit nil))))
      ((not utf8)
       (let ((p (%gl-alloc-pos b)))
         (%gl-mark-byte b p (logand code 255))
         (let ((bit (ash 1 p)))
           (values bit bit nil))))
      (fold
       ;; Case-folded non-ASCII literal: leave to lazy DFA / exact engine.
       (throw 'glushkov-too-large nil))
      (t
       ;; Exact UTF-8 byte sequence for a non-ASCII literal.
       (let* ((bytes (code-to-utf8-bytes code t))
              (first-p (%gl-alloc-pos b))
              (prev-p first-p))
         (%gl-mark-byte b first-p (first bytes))
         (dolist (byte (rest bytes))
           (let ((p (%gl-alloc-pos b)))
             (%gl-mark-byte b p byte)
             (%gl-add-follow b (ash 1 prev-p) (ash 1 p))
             (setf prev-p p)))
         (values (ash 1 first-p) (ash 1 prev-p) nil))))))

(defun %gl-compile-any (b)
  (declare (type gl-builder b))
  (let ((p (%gl-alloc-pos b))
        (utf8 (glb-utf8 b)))
    (dotimes (byte (if utf8 128 256))
      (%gl-mark-byte b p byte))
    (when utf8
      (%gl-mark-mb b p))
    (let ((bit (ash 1 p)))
      (values bit bit nil))))

(defun %gl-compile-set (b charset)
  (declare (type gl-builder b)
           (type re-charset charset))
  (let ((p (%gl-alloc-pos b))
        (utf8 (glb-utf8 b))
        (fold (glb-case-fold b)))
    (dotimes (byte 128)
      (when (eq (charset-member charset (fold-code byte fold utf8) utf8) :yes)
        (%gl-mark-byte b p byte)))
    (if utf8
        (when (or (cs-negated charset)
                  (plusp (length (cs-ranges charset)))
                  (logtest (cs-class-mask charset) (lognot +ascii-classes+))
                  fold)
          (%gl-mark-mb b p))
        (loop for byte from 128 below 256
              when (eq (charset-member charset byte nil) :yes)
                do (%gl-mark-byte b p byte)))
    (let ((bit (ash 1 p)))
      (values bit bit nil))))

(defun %gl-compile-syntax (b class wanted)
  (declare (type gl-builder b)
           (type fixnum class))
  (let ((p (%gl-alloc-pos b))
        (utf8 (glb-utf8 b)))
    (dotimes (byte 128)
      (let ((in (if (= class +sword+)
                    (word-code-p byte nil)
                    (space-code-p byte nil))))
        (when (eq wanted (not (not in)))
          (%gl-mark-byte b p byte))))
    (if utf8
        (%gl-mark-mb b p)
        (unless wanted
          (loop for byte from 128 below 256
                do (%gl-mark-byte b p byte))))
    (let ((bit (ash 1 p)))
      (values bit bit nil))))

(declaim (inline %gl-concat))
(defun %gl-concat (b first last nullable pf pl pn)
  "Put the fragment PF, PL, PN after the fragment FIRST, LAST, NULLABLE.  A
fragment is its first positions, its last positions and whether it can match the
empty string.  Returns the three values of the joined fragment."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) first last pf pl)
           (type boolean nullable pn))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (%gl-add-follow b last pf)
  (values (if nullable (logior first pf) first)
          (if pn (logior last pl) pl)
          (and nullable pn)))

(defun %gl-compile-seq (b parts)
  (declare (type gl-builder b)
           (type list parts))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((acc-f 0)
        (acc-l 0)
        (acc-n t))
    (declare (type (unsigned-byte 64) acc-f acc-l))
    (dolist (part parts (values acc-f acc-l acc-n))
      (multiple-value-bind (pf pl pn) (%gl-compile-node b part)
        (multiple-value-setq (acc-f acc-l acc-n)
          (%gl-concat b acc-f acc-l acc-n pf pl pn))))))

(defun %gl-compile-alt (b branches)
  (declare (type gl-builder b)
           (type list branches))
  (when (null branches)
    (return-from %gl-compile-alt (values 0 0 t)))
  (let ((acc-f 0)
        (acc-l 0)
        (acc-n nil))
    (declare (type (unsigned-byte 64) acc-f acc-l))
    (dolist (br branches (values acc-f acc-l acc-n))
      (multiple-value-bind (bf bl bn) (%gl-compile-node b br)
        (declare (type (unsigned-byte 64) bf bl))
        (setf acc-f (logior acc-f bf)
              acc-l (logior acc-l bl)
              acc-n (or acc-n bn))))))

(defun %gl-compile-star (b body)
  "Compile BODY repeated zero or more times."
  (declare (type gl-builder b))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (multiple-value-bind (first last) (%gl-compile-node b body)
    (declare (type (unsigned-byte 64) first last))
    (%gl-add-follow b last first)
    (values first last t)))

(defun %gl-compile-copies (b body count)
  "Compile COUNT copies of BODY one after the other."
  (declare (type gl-builder b)
           (type fixnum count))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((acc-f 0)
        (acc-l 0)
        (acc-n t))
    (declare (type (unsigned-byte 64) acc-f acc-l))
    (loop repeat count
          do (multiple-value-bind (pf pl pn) (%gl-compile-node b body)
               (multiple-value-setq (acc-f acc-l acc-n)
                 (%gl-concat b acc-f acc-l acc-n pf pl pn))))
    (values acc-f acc-l acc-n)))

(defun %gl-compile-at-least (b body low)
  "Compile BODY repeated LOW or more times, LOW being at least one: LOW copies,
the last of which may repeat."
  (declare (type gl-builder b)
           (type fixnum low))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (multiple-value-bind (first last nullable)
      (%gl-compile-copies b body (1- low))
    (multiple-value-bind (pf pl pn) (%gl-compile-node b body)
      (declare (type (unsigned-byte 64) pf pl))
      (%gl-add-follow b pl pf)
      (%gl-concat b first last nullable pf pl pn))))

(defun %gl-compile-optionals (b body count)
  "Compile COUNT optional copies of BODY nested to the right, as in
(B (B (B)?)?)?, COUNT being at least one.  Returns the first and last
positions; the whole can always match the empty string."
  (declare (type gl-builder b)
           (type fixnum count))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  ;; The copies are made left to right so that sequential edges sit on the
  ;; shift-by-one mask.
  (let ((fs (make-array count :element-type '(unsigned-byte 64)))
        (ls (make-array count :element-type '(unsigned-byte 64)))
        (ns (make-array count :initial-element nil)))
    (loop for k of-type fixnum from 0 below count
          do (multiple-value-bind (pf pl pn) (%gl-compile-node b body)
               (setf (aref fs k) pf
                     (aref ls k) pl
                     (aref ns k) pn)))
    (loop with first of-type (unsigned-byte 64) = (aref fs (1- count))
          with last of-type (unsigned-byte 64) = (aref ls (1- count))
          for k of-type fixnum from (- count 2) downto 0
          do (%gl-add-follow b (aref ls k) first)
             (setf first (if (aref ns k)
                             (logior (aref fs k) first)
                             (aref fs k))
                   last (logior (aref ls k) last))
          finally (return (values first last)))))

(defun %gl-compile-repeat (b body low high)
  "Compile BODY repeated LOW to HIGH times; a negative HIGH means no limit."
  (declare (type gl-builder b)
           (type fixnum low high))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (cond
    ((= high 0) (values 0 0 t))
    ((and (< high 0) (= low 0)) (%gl-compile-star b body))
    ((< high 0) (%gl-compile-at-least b body low))
    (t
     ;; LOW copies that must match, then HIGH - LOW optional ones.
     (multiple-value-bind (first last nullable)
         (%gl-compile-copies b body low)
       (if (> high low)
           (multiple-value-bind (opt-f opt-l)
               (%gl-compile-optionals b body (- high low))
             (%gl-concat b first last nullable opt-f opt-l t))
           (values first last nullable))))))

(defun %gl-compile-node (b node)
  (declare (type gl-builder b)
           (type list node))
  (ecase (first node)
    (:char (%gl-compile-char b (second node)))
    (:any (%gl-compile-any b))
    (:set (%gl-compile-set b (second node)))
    (:syntax (%gl-compile-syntax b (second node) t))
    (:not-syntax (%gl-compile-syntax b (second node) nil))
    (:empty (values 0 0 t))
    (:group (%gl-compile-node b (third node)))
    (:seq (%gl-compile-seq b (rest node)))
    (:alt (%gl-compile-alt b (rest node)))
    (:repeat (%gl-compile-repeat b (second node) (third node) (fourth node)))
    (:assert
     (if (member (second node) '(:eol :eos))
         (let* ((p (%gl-alloc-pos b))
                (bit (ash 1 p))
                (reach (glb-reach b))
                (delim (glb-delim b)))
           (setf (aref reach delim) (logior (aref reach delim) bit)
                 (glb-eol-mask b) (logior (glb-eol-mask b) bit))
           (values bit bit nil))
         (throw 'glushkov-too-large nil)))
    (:backref (throw 'glushkov-too-large nil))))

(defun %gl-build-first-pf (reach init-mask eol-mask)
  "Build an ASCII prefilter for bytes activating INIT-MASK, or NIL."
  (declare (type (simple-array (unsigned-byte 64) (256)) reach)
           (type (unsigned-byte 64) init-mask eol-mask))
  (when (or (logtest init-mask +glushkov-bail-bit+)
            (logtest init-mask eol-mask))
    (return-from %gl-build-first-pf (values nil nil)))
  (let ((set (make-ascii-set))
        (others nil))
    (dotimes (b 128)
      (when (logtest (aref reach b) init-mask)
        (ascii-set-add set b)))
    (loop for b from 128 below 256
          when (logtest (aref reach b) init-mask)
            do (setf others t)
               (return))
    (let* ((pf (set-prefilter set others nil))
           (kind (pf-kind pf)))
      (if (member kind '(:byte :bytes2 :bytes4 :ascii-lut))
          (values pf (and (member kind '(:byte :bytes2 :bytes4)) t))
          (values nil nil)))))

(defun %gl-searchable-p (b init accept nullable)
  "True if the positions in B make an automaton that can search for lines, given
its INIT and ACCEPT masks and whether the pattern is NULLABLE."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) init accept)
           (type boolean nullable))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((eol-mask (glb-eol-mask b))
        (follow (glb-follow b)))
    (not (or nullable
             (zerop (glb-count b))
             (zerop init)
             (zerop accept)
             (logtest init eol-mask)
             ;; A $ position must be the end of the match.
             (loop for q of-type fixnum from 0 below (glb-count b)
                   thereis (and (logbitp q eol-mask)
                                (plusp (aref follow q))))))))

(defun %gl-prune-accept (b accept)
  "Remove the edges leaving the ACCEPT positions, as a search stops there."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) accept))
  (let ((follow (glb-follow b)))
    (loop for q of-type fixnum from 0 below (glb-count b)
          when (logbitp q accept)
            do (setf (aref follow q) 0))))

(defun %gl-wire-bail (b init)
  "If some position of B can match multi-byte UTF-8, add the bail bit 63 to the
high bytes, to INIT and to the edges leading to such a position.  Returns the
new INIT and whether the bail bit is in use."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) init))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((mb-mask (glb-mb-mask b))
        (reach (glb-reach b))
        (follow (glb-follow b)))
    (unless (and (glb-utf8 b) (plusp mb-mask))
      (return-from %gl-wire-bail (values init nil)))
    (loop for byte from 128 below 256
          do (setf (aref reach byte)
                   (logior (aref reach byte) +glushkov-bail-bit+)))
    (loop for q of-type fixnum from 0 below (glb-count b)
          when (logtest (aref follow q) mb-mask)
            do (setf (aref follow q)
                     (logior (aref follow q) +glushkov-bail-bit+)))
    (values (if (logtest init mb-mask)
                (logior init +glushkov-bail-bit+)
                init)
            t)))

(defun %gl-add-exception (groups dst src-bit)
  "Add SRC-BIT to the sources in GROUPS that share the targets DST.  GROUPS is
an alist of (DST . SRC), newest first.  Returns the alist."
  (declare (type list groups)
           (type (unsigned-byte 64) dst src-bit))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((cell (assoc dst groups)))
    (cond
      (cell
       (setf (cdr cell) (logior (cdr cell) src-bit))
       groups)
      (t (acons dst src-bit groups)))))

(defun %gl-decompose (b)
  "Split the edges of B into the positions with an edge to themselves, those
with an edge to the next one, and the rest.  Returns the two masks and the rest
as an alist of (DST . SRC)."
  (declare (type gl-builder b))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (loop with follow = (glb-follow b)
        with self of-type (unsigned-byte 64) = 0
        with shift1 of-type (unsigned-byte 64) = 0
        with groups = nil
        for q of-type fixnum from 0 below (glb-count b)
        for f of-type (unsigned-byte 64) = (aref follow q)
        for bit-q of-type (unsigned-byte 64) = (ash 1 q)
        for bit-next of-type (unsigned-byte 64) = (if (< q 62) (ash 1 (1+ q)) 0)
        when (plusp f)
          do (when (logtest f bit-q)
               (setf self (logior self bit-q)
                     f (logandc2 f bit-q)))
             (when (and (plusp bit-next) (logtest f bit-next))
               (setf shift1 (logior shift1 bit-q)
                     f (logandc2 f bit-next)))
             (when (plusp f)
               (setf groups (%gl-add-exception groups f bit-q)))
        finally (return (values self shift1 (nreverse groups)))))

(defun %gl-choose-shape (self shift1 exc-count count accept)
  "Name the step kernel for an automaton of COUNT positions with the SELF,
SHIFT1 and ACCEPT masks and EXC-COUNT groups of other edges."
  (declare (type (unsigned-byte 64) self shift1 accept)
           (type fixnum exc-count count))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((pure-shift (and (zerop self)
                         (< count 63)
                         (= shift1 (logandc2 (1- (ash 1 count)) accept)))))
    (case exc-count
      (0 (if pure-shift :shift-pure :shift))
      (1 (if pure-shift :exc1-pure :exc1))
      (2 :exc2)
      (t :general))))

(defun %gl-finish (b init accept has-bail self shift1 groups)
  "Build the GLUSHKOV-NFA from the parts made by the functions above."
  (declare (type gl-builder b)
           (type (unsigned-byte 64) init accept self shift1)
           (type boolean has-bail)
           (type list groups))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let* ((exc-count (length groups))
         (srcs (make-array exc-count :element-type '(unsigned-byte 64)))
         (dsts (make-array exc-count :element-type '(unsigned-byte 64)))
         (exc-all 0)
         (reach (glb-reach b))
         (eol-mask (glb-eol-mask b)))
    (declare (type (unsigned-byte 64) exc-all eol-mask))
    (loop for (dst . src) in groups
          for idx of-type fixnum from 0
          do (setf (aref srcs idx) src
                   (aref dsts idx) dst
                   exc-all (logior exc-all src)))
    (multiple-value-bind (pf sparse-p)
        (%gl-build-first-pf reach init eol-mask)
      (%make-glushkov-nfa
       :reach reach
       :init init
       :accept accept
       :done (logior accept (if has-bail +glushkov-bail-bit+ 0))
       :self self
       :shift1 shift1
       :exc-count exc-count
       :exc-all-src exc-all
       :exc-src0 (if (>= exc-count 1) (aref srcs 0) 0)
       :exc-dst0 (if (>= exc-count 1) (aref dsts 0) 0)
       :exc-src1 (if (>= exc-count 2) (aref srcs 1) 0)
       :exc-dst1 (if (>= exc-count 2) (aref dsts 1) 0)
       :exc-srcs srcs
       :exc-dsts dsts
       :shape (%gl-choose-shape self shift1 exc-count (glb-count b) accept)
       :has-eol (plusp eol-mask)
       :first-pf pf
       :first-sparse-p sparse-p))))

(defun make-glushkov-nfa (regexp)
  "Build an immutable 64-bit GLUSHKOV-NFA for REGEXP, or return NIL if REGEXP
exceeds 63 positions, is nullable, or uses unsupported assertions/backrefs."
  (declare (type compiled-regexp regexp))
  ;; Patterns are compiled once, so boxed position masks do not matter.
  (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
  (when (/= (re-line-delim regexp) 10)
    (return-from make-glushkov-nfa nil))
  (catch 'glushkov-too-large
    (let ((b (make-gl-builder :case-fold (re-case-fold regexp)
                              :utf8 (re-utf8 regexp)
                              :delim (re-line-delim regexp))))
      (multiple-value-bind (init accept nullable)
          (%gl-compile-node b (re-ast regexp))
        (declare (type (unsigned-byte 64) init accept))
        (when (%gl-searchable-p b init accept nullable)
          (%gl-prune-accept b accept)
          (multiple-value-bind (init has-bail) (%gl-wire-bail b init)
            (multiple-value-bind (self shift1 groups) (%gl-decompose b)
              (%gl-finish b init accept has-bail self shift1 groups))))))))

;;; Static DFA-explosion detection

(defun %gl-sets-overlap-p (set-a others-a set-b others-b)
  (declare (type ascii-set set-a set-b))
  (or (and others-a others-b)
      (not (ascii-set-empty-p (ascii-set-intersection set-a set-b)))))

(defun %gl-seq-explodes-p (items case-fold utf8)
  "True if sequence ITEMS has an overlapping bounded repeat of length >=
+GLUSHKOV-BLOWUP-MIN-REPEAT+ after a non-empty prefix (exponential DFA blowup)."
  (declare (type list items))
  (let ((prefix-seen nil)
        (pfx-set (make-ascii-set))
        (pfx-others nil))
    (dolist (item items nil)
      (when (and (eq (first item) :repeat)
                 prefix-seen)
        (let ((low (repeat-min item))
              (high (repeat-max item)))
          (declare (type fixnum low high))
          (when (and (>= high 0)
                     (>= (max low high) +glushkov-blowup-min-repeat+))
            (multiple-value-bind (bset bothers bnull)
                (first-set (second item) case-fold utf8)
              (declare (ignore bnull))
              (when (%gl-sets-overlap-p pfx-set pfx-others bset bothers)
                (return t))))))
      (when (glushkov-preferred-p item case-fold utf8)
        (return t))
      (multiple-value-bind (iset iothers inull)
          (first-set item case-fold utf8)
        (declare (ignore inull))
        (when (or iothers (not (ascii-set-empty-p iset)))
          (setf prefix-seen t
                pfx-set (ascii-set-union pfx-set iset)
                pfx-others (or pfx-others iothers)))))))

(defun glushkov-preferred-p (ast case-fold utf8)
  "True if AST exhibits bounded-repeat subset-construction blowup and should
route directly to the 64-bit Glushkov NFA without thrashing the lazy DFA."
  (declare (type list ast))
  (case (first ast)
    (:group (glushkov-preferred-p (third ast) case-fold utf8))
    (:alt (some (lambda (br) (glushkov-preferred-p br case-fold utf8))
                (rest ast)))
    (:seq (%gl-seq-explodes-p (flatten-node ast) case-fold utf8))
    (:repeat (glushkov-preferred-p (second ast) case-fold utf8))
    (t nil)))

;;; Bit-parallel execution kernels

(defmacro %nonzero-mask-63 (x)
  "Return #xFFFFFFFFFFFFFFFF if X (an unsigned-byte 63 in a u64) is nonzero,
else 0.  Compiles branchlessly to NEG + SHR 63 + NEG."
  (let ((v (gensym "V")))
    `(let ((,v ,x))
       (declare (type (unsigned-byte 64) ,v))
       (ldb (byte 64 0) (- (ash (ldb (byte 64 0) (- ,v)) -63))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %gl-step-form (shape state-var byte-form)
    "Expand one Glushkov NFA transition of STATE-VAR on BYTE-FORM for SHAPE."
    (let ((armed-form
            (ecase shape
              (:shift-pure
               `(logior init (ldb (byte 64 0) (ash ,state-var 1))))
              (:shift
               `(logior init
                        (logand ,state-var self)
                        (ldb (byte 64 0) (ash (logand ,state-var shift1) 1))))
              (:exc1-pure
               `(logior init
                        (ldb (byte 64 0) (ash ,state-var 1))
                        (logand (%nonzero-mask-63 (logand ,state-var src0))
                                dst0)))
              (:exc1
               `(logior init
                        (logand ,state-var self)
                        (ldb (byte 64 0) (ash (logand ,state-var shift1) 1))
                        (logand (%nonzero-mask-63 (logand ,state-var src0))
                                dst0)))
              (:exc2
               `(logior init
                        (logand ,state-var self)
                        (ldb (byte 64 0) (ash (logand ,state-var shift1) 1))
                        (logand (%nonzero-mask-63 (logand ,state-var src0))
                                dst0)
                        (logand (%nonzero-mask-63 (logand ,state-var src1))
                                dst1)))
              (:general
               `(let ((a (logior init
                                 (logand ,state-var self)
                                 (ldb (byte 64 0)
                                      (ash (logand ,state-var shift1) 1)))))
                  (declare (type (unsigned-byte 64) a))
                  (when (logtest ,state-var exc-all-src)
                    (loop for ek of-type fixnum from 0 below exc-count
                          when (logtest ,state-var (aref exc-srcs ek))
                            do (setf a (logior a (aref exc-dsts ek)))))
                  a)))))
      `(setf ,state-var (logand ,armed-form (aref reach ,byte-form)))))

  (defun %gl-shape-bindings (shape)
    `((reach (gl-reach g))
      (init (gl-init g))
      (done (gl-done g))
      ,@(when (member shape '(:shift :exc1 :exc2 :general))
          '((self (gl-self g))
            (shift1 (gl-shift1 g))))
      ,@(when (member shape '(:exc1-pure :exc1 :exc2))
          '((src0 (gl-exc-src0 g))
            (dst0 (gl-exc-dst0 g))))
      ,@(when (eq shape :exc2)
          '((src1 (gl-exc-src1 g))
            (dst1 (gl-exc-dst1 g))))
      ,@(when (eq shape :general)
          '((exc-count (gl-exc-count g))
            (exc-all-src (gl-exc-all-src g))
            (exc-srcs (gl-exc-srcs g))
            (exc-dsts (gl-exc-dsts g))))))

  (defun %gl-shape-declarations (shape)
    `((declare (type (simple-array (unsigned-byte 64) (256)) reach)
               (type (unsigned-byte 64) init done
                     ,@(when (member shape '(:shift :exc1 :exc2 :general))
                         '(self shift1))
                     ,@(when (member shape '(:exc1-pure :exc1 :exc2))
                         '(src0 dst0))
                     ,@(when (eq shape :exc2)
                         '(src1 dst1))
                     ,@(when (eq shape :general)
                         '(exc-all-src)))
               ,@(when (eq shape :general)
                   '((type fixnum exc-count)
                     (type u64-vector exc-srcs exc-dsts)))))))

(eval-when (:compile-toplevel :load-toplevel :execute)
  (defun %gl-skip-form (name shape)
    "Forms for the one-lane runner NAME of SHAPE to skip ahead while no position
is active: 16 bytes by stepping, then by the prefilter."
    ;; Probe 16 bytes inline before paying SIMD call overhead.
    `((let ((probe-end (min end (+ at 16))))
        (declare (type fixnum probe-end))
        (loop while (< at probe-end)
              do ,(%gl-step-form shape 's '(sb-sys:sap-ref-8 sap at))
                 (when (logtest s done)
                   (return-from ,name (values at s)))
                 (incf at)
                 (when (plusp s)
                   (return)))
        (when (and (zerop s) (< at end))
          (let ((hit (run-sap-byte-prefilter pf-kind pf-data sap at end t)))
            (declare (type fixnum hit))
            (when (< hit 0)
              (return-from ,name (values end 0)))
            (setf at hit))))))

  (defun %gl-scan-form (name shape)
    "The loop of the one-lane runner NAME of SHAPE."
    `(loop while (< at end)
           do (when (and pf (zerop s))
                ,@(%gl-skip-form name shape))
              (loop while (< at end)
                    do ,(%gl-step-form shape 's '(sb-sys:sap-ref-8 sap at))
                       (when (logtest s done)
                         (return-from ,name (values at s)))
                       (incf at)
                       (when (and pf (zerop s))
                         (return)))))

  (defun %gl-single-form (name shape)
    "The definition of the one-lane runner NAME for SHAPE."
    `(defun ,name (g sap start end init-s)
       "Run G over SAP[START..END) in one lane from INIT-S.
Returns (VALUES POS FINAL-STATE); POS < END means match/bail at POS."
       (declare (type glushkov-nfa g)
                (type sb-sys:system-area-pointer sap)
                (type fixnum start end)
                (type (unsigned-byte 64) init-s)
                (optimize (speed 3) (safety 0) (debug 0))
                ;; SAP is boxed only when calling the optional prefilter.
                (sb-ext:muffle-conditions sb-ext:compiler-note))
       (let* (,@(%gl-shape-bindings shape)
              (pf (gl-first-pf g))
              (pf-kind (and pf (pf-kind pf)))
              (pf-data (and pf (if (eq pf-kind :ascii-lut)
                                   (pf-lut-wide pf)
                                   (pf-lit pf))))
              (at start)
              (s init-s))
         ,@(%gl-shape-declarations shape)
         (declare (type fixnum at)
                  (type (unsigned-byte 64) s))
         ,(%gl-scan-form name shape)
         (values end s))))

  (defun %gl-four-form (name shape)
    "The definition of the four-lane runner NAME for SHAPE."
    `(defun ,name (g sap0 sap1 sap2 sap3 steps states)
       "Step 4 independent line-aligned lanes for STEPS bytes.
Stores final lane states in STATES and returns STOPPED-K."
       (declare (type glushkov-nfa g)
                (type sb-sys:system-area-pointer sap0 sap1 sap2 sap3)
                (type fixnum steps)
                (type (simple-array (unsigned-byte 64) (4)) states)
                #+#.(cl:if (cl:find-symbol "UNPIN-NIL" "SB-EXT") '(and) '(or))
                (sb-ext:unpin-nil)
                #+#.(cl:if (cl:find-symbol "UNPIN-THREAD" "SB-EXT") '(and) '(or))
                (sb-ext:unpin-thread)
                (optimize (speed 3) (safety 0) (debug 0)))
       (let (,@(%gl-shape-bindings shape)
             (s0 0) (s1 0) (s2 0) (s3 0)
             (k 0))
         ,@(%gl-shape-declarations shape)
         (declare (type (unsigned-byte 64) s0 s1 s2 s3)
                  (type fixnum k))
         (loop while (< k steps)
               do ,(%gl-step-form shape 's0 '(sb-sys:sap-ref-8 sap0 k))
                  ,(%gl-step-form shape 's1 '(sb-sys:sap-ref-8 sap1 k))
                  ,(%gl-step-form shape 's2 '(sb-sys:sap-ref-8 sap2 k))
                  ,(%gl-step-form shape 's3 '(sb-sys:sap-ref-8 sap3 k))
                  (when (logtest (logior s0 s1 s2 s3) done)
                    (return))
                  (incf k))
         (setf (aref states 0) s0
               (aref states 1) s1
               (aref states 2) s2
               (aref states 3) s3)
         k))))

(defmacro %define-glushkov-runners ()
  `(progn
     ,@(loop for shape in '(:shift-pure :shift :exc1-pure :exc1 :exc2 :general)
             for single-fn = (intern (format nil "%GL-SINGLE/~A" shape))
             for four-fn = (intern (format nil "%GL-FOUR/~A" shape))
             collect (%gl-single-form single-fn shape)
             collect (%gl-four-form four-fn shape))))

(%define-glushkov-runners)

(defun %gl-run-single (g sap start end init-s)
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end)
           (type (unsigned-byte 64) init-s))
  (ecase (gl-shape g)
    (:shift-pure (%gl-single/shift-pure g sap start end init-s))
    (:shift      (%gl-single/shift      g sap start end init-s))
    (:exc1-pure  (%gl-single/exc1-pure  g sap start end init-s))
    (:exc1       (%gl-single/exc1       g sap start end init-s))
    (:exc2       (%gl-single/exc2       g sap start end init-s))
    (:general    (%gl-single/general    g sap start end init-s))))

(defun %gl-run-four (g sap0 sap1 sap2 sap3 steps states)
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap0 sap1 sap2 sap3)
           (type fixnum steps)
           (type (simple-array (unsigned-byte 64) (4)) states))
  (ecase (gl-shape g)
    (:shift-pure (%gl-four/shift-pure g sap0 sap1 sap2 sap3 steps states))
    (:shift      (%gl-four/shift      g sap0 sap1 sap2 sap3 steps states))
    (:exc1-pure  (%gl-four/exc1-pure  g sap0 sap1 sap2 sap3 steps states))
    (:exc1       (%gl-four/exc1       g sap0 sap1 sap2 sap3 steps states))
    (:exc2       (%gl-four/exc2       g sap0 sap1 sap2 sap3 steps states))
    (:general    (%gl-four/general    g sap0 sap1 sap2 sap3 steps states))))

(defun %gl-step-eol-p (g state)
  "True if stepping STATE on virtual byte 10 (newline) triggers DONE."
  (declare (type glushkov-nfa g)
           (type (unsigned-byte 64) state))
  (let* ((reach (gl-reach g))
         (init (gl-init g))
         (self (gl-self g))
         (shift1 (gl-shift1 g))
         (armed (logior init
                        (logand state self)
                        (ldb (byte 64 0) (ash (logand state shift1) 1)))))
    (declare (type (unsigned-byte 64) init self shift1 armed))
    (when (logtest state (gl-exc-all-src g))
      (loop with srcs = (gl-exc-srcs g)
            with dsts = (gl-exc-dsts g)
            for k of-type fixnum from 0 below (gl-exc-count g)
            when (logtest state (aref srcs k))
              do (setf armed (logior armed (aref dsts k)))))
    (logtest (logand armed (aref reach 10)) (gl-done g))))

(defun %gl-cut (sap start stop ats ends)
  "Partition SAP[START..STOP) into 4 newline-aligned lanes in ATS and ENDS."
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start stop)
           (type (simple-array fixnum (4)) ats ends)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((size (ash (- stop start) -2))
        (from start))
    (declare (type fixnum size from))
    (dotimes (i 4)
      (let* ((aim (min stop (max from (+ start (* (1+ i) size)))))
             (nl (if (< i 3)
                     (simd-find-u8-sap-forward sap aim stop 10)
                     -1))
             (to (if (< nl 0) stop (1+ nl))))
        (declare (type fixnum aim nl to))
        (setf (aref ats i) from
              (aref ends i) to
              from to)))))

(declaim (inline %gl-lane-steps))
(defun %gl-lane-steps (ats ends)
  "The length of the shortest of the four lanes from ATS to ENDS."
  (declare (type (simple-array fixnum (4)) ats ends))
  (min (the fixnum (- (aref ends 0) (aref ats 0)))
       (the fixnum (- (aref ends 1) (aref ats 1)))
       (the fixnum (- (aref ends 2) (aref ats 2)))
       (the fixnum (- (aref ends 3) (aref ats 3)))))

(declaim (inline %gl-run-lockstep))
(defun %gl-run-lockstep (g sap ats steps states)
  "Step the four lanes of SAP starting at ATS together for STEPS bytes, leaving
their states in STATES.  Returns the step at which some lane hit, or STEPS."
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type (simple-array fixnum (4)) ats)
           (type fixnum steps)
           (type (simple-array (unsigned-byte 64) (4)) states)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (if (plusp steps)
      (%gl-run-four g
                    (sb-sys:sap+ sap (aref ats 0))
                    (sb-sys:sap+ sap (aref ats 1))
                    (sb-sys:sap+ sap (aref ats 2))
                    (sb-sys:sap+ sap (aref ats 3))
                    steps
                    states)
      0))

(declaim (inline %gl-hit-lane))
(defun %gl-hit-lane (g states)
  "The first of the four lanes whose state in STATES is done."
  (declare (type glushkov-nfa g)
           (type (simple-array (unsigned-byte 64) (4)) states)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((done (gl-done g)))
    (declare (type (unsigned-byte 64) done))
    (dotimes (i 4 0)
      (when (logtest (aref states i) done)
        (return i)))))

(defun %gl-first-hit (g sap ats ends states k)
  "Some lane hit at step K of the lockstep run.  An earlier lane has priority,
so run the rest of each lane before it first.  Returns the position of the hit."
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type (simple-array fixnum (4)) ats ends)
           (type (simple-array (unsigned-byte 64) (4)) states)
           (type fixnum k)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((hit-lane (%gl-hit-lane g states)))
    (declare (type fixnum hit-lane))
    (dotimes (j hit-lane)
      (let ((from (+ (aref ats j) k 1))
            (end (aref ends j)))
        (declare (type fixnum from end))
        (when (< from end)
          (let ((hit (%gl-run-single g sap from end (aref states j))))
            (declare (type fixnum hit))
            (when (< hit end)
              (return-from %gl-first-hit hit))))))
    (+ (aref ats hit-lane) k)))

(defun %gl-run-tails (g sap stop ats ends states steps)
  "Finish, in order, the lanes that are longer than the STEPS run in lockstep.
Returns (VALUES POS FINAL-STATE), with POS being STOP if nothing hit."
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type fixnum stop steps)
           (type (simple-array fixnum (4)) ats ends)
           (type (simple-array (unsigned-byte 64) (4)) states)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((last-s 0))
    (declare (type (unsigned-byte 64) last-s))
    (dotimes (j 4 (values stop last-s))
      (let ((from (+ (aref ats j) steps))
            (end (aref ends j)))
        (declare (type fixnum from end))
        (cond
          ((< from end)
           (multiple-value-bind (hit fs)
               (%gl-run-single g sap from end (aref states j))
             (declare (type fixnum hit)
                      (type (unsigned-byte 64) fs))
             (when (< hit end)
               (return-from %gl-run-tails (values hit fs)))
             (setf last-s fs)))
          ((< (aref ats j) end)
           (setf last-s (aref states j))))))))

(defun %gl-run-window (g sap start stop)
  "Run G over SAP[START..STOP) in 4 newline-aligned lanes.
Returns (VALUES POS FINAL-STATE)."
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start stop)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (let ((ats (make-array 4 :element-type 'fixnum))
        (ends (make-array 4 :element-type 'fixnum))
        (states (make-array 4 :element-type '(unsigned-byte 64)
                              :initial-element 0)))
    (declare (dynamic-extent ats ends states))
    (%gl-cut sap start stop ats ends)
    (let* ((steps (%gl-lane-steps ats ends))
           (k (%gl-run-lockstep g sap ats steps states)))
      (declare (type fixnum steps k))
      (if (< k steps)
          (values (%gl-first-hit g sap ats ends states k) 0)
          (%gl-run-tails g sap stop ats ends states steps)))))

(defun %gl-window-end (sap start end size)
  (declare (type sb-sys:system-area-pointer sap)
           (type fixnum start end size)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (if (<= (- end start) size)
      end
      (let ((nl (simd-find-u8-sap-forward sap (the fixnum (+ start size))
                                          end 10)))
        (declare (type fixnum nl))
        (if (< nl 0) end (1+ nl)))))

(defun glushkov-search (g sap start end &optional (window +glushkov-first-window+))
  "Search SAP[START..END) for the first line that G may match.  START begins a
line.  Returns (VALUES POS NEXT-WINDOW), where POS < END is a position in the
first matching line, or END if no line matches."
  (declare (type glushkov-nfa g)
           (type sb-sys:system-area-pointer sap)
           (type fixnum start end window)
           (sb-ext:muffle-conditions sb-ext:compiler-note))
  (loop
    with from of-type fixnum = start
    with size of-type fixnum = (max +glushkov-first-window+ window)
    with sparse-pf = (and (gl-first-sparse-p g) (gl-first-pf g))
    do
       (when (>= from end)
         (return (values end size)))
       ;; Fast SIMD jump over dead stretches when the initial byte set is small.
       (when sparse-pf
         (let ((h (run-sap-byte-prefilter (pf-kind sparse-pf) (pf-lit sparse-pf)
                                          sap from end t)))
           (declare (type fixnum h))
           (when (< h 0)
             (return (values end (min +glushkov-last-window+ (* 2 size)))))
           (setf from h)))
       (let ((stop (%gl-window-end sap from end size)))
         (declare (type fixnum stop))
         (multiple-value-bind (hit final-s)
             (if (and (> size +glushkov-first-window+) (>= (- stop from) 512))
                 (%gl-run-window g sap from stop)
                 (%gl-run-single g sap from stop 0))
           (declare (type fixnum hit)
                    (type (unsigned-byte 64) final-s))
           (when (< hit stop)
             (let* ((dist (- hit from))
                    (next-win (if (< dist 128)
                                  +glushkov-first-window+
                                  (min +glushkov-last-window+
                                       (max 1024 (* 4 dist))))))
               (declare (type fixnum dist next-win))
               (return (values hit next-win))))
           (setf size (min +glushkov-last-window+ (* 2 size)))
           (when (= stop end)
             (return
               (if (and (gl-has-eol g)
                        (> end start)
                        (/= (sb-sys:sap-ref-8 sap (1- end)) 10)
                        (%gl-step-eol-p g final-s))
                   (values (1- end) +glushkov-first-window+)
                   (values end size))))
           (setf from stop)))))

;;; regex-glushkov.cl ends here
