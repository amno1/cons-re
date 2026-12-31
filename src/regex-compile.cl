;;; regex-compile.cl --- compile a regexp AST to bytecode and skip loops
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

;; Compiles a parsed regexp AST into 32-bit VM instructions, collapsing
;; mutually-exclusive greedy single-item loops into non-backtracking `skip-*'
;; instructions and precomputing SIMD skip tables on charsets.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

(declaim (inline insn))
(defstruct (insn (:conc-name insn-)
                 (:constructor make-insn (op &optional (a 0) (b 0) (c 0) target))
                 (:copier nil))
  (op 0 :type (or fixnum keyword))
  (a 0 :type fixnum)
  (b 0 :type fixnum)
  (c 0 :type fixnum)
  target
  (guard nil :type (or null (simple-array (unsigned-byte 8) (256)))))

(declaim (inline re-label))
(defstruct (re-label (:conc-name label-)
                     (:constructor make-label ())
                     (:copier nil))
  (pos nil))

(deftype adjustable-vector ()
  "A vector of any objects that can grow."
  'growable-vector)

(declaim (inline const-at))
(defun const-at (consts index)
  "The constant INDEX of CONSTS, a vector made with a fill pointer."
  (declare (type adjustable-vector consts)
           (type fixnum index))
  (aref consts index))

(declaim (inline repeat-min repeat-max))
(defun repeat-min (node)
  "The least count of the :REPEAT syntax NODE."
  (declare (type cons node))
  (the (integer 0 #.+re-dup-max+) (third node)))

(defun repeat-max (node)
  "The greatest count of the :REPEAT syntax NODE, or -1 when it has none."
  (declare (type cons node))
  (the (integer -1 #.+re-dup-max+) (fourth node)))

(declaim (inline insn-size))
(defun insn-size (insn)
  (1+ (the fixnum (svref *re-opcode-extras* (insn-op insn)))))

;;; AST properties

(defun ast-nullable-p (node)
  "Return true if the syntax tree NODE can match the empty string."
  (ecase (first node)
    ((:char :any :set :syntax :not-syntax) nil)
    ((:assert :backref :empty) t)
    (:group (ast-nullable-p (third node)))
    (:seq (every #'ast-nullable-p (rest node)))
    (:alt (some #'ast-nullable-p (rest node)))
    (:repeat (or (eql (third node) 0) (ast-nullable-p (second node))))))

(defun simple-node-p (node &optional (utf8 t))
  "Return true if NODE matches exactly one single-byte/simple character instruction."
  (declare (type list node))
  (case (first node)
    (:char (or (not utf8) (< (the fixnum (second node)) 128)))
    ((:any :set :syntax :not-syntax) t)
    (:seq (and (cdr node) (null (cddr node))
         (simple-node-p (second node) utf8)))
    (t nil)))

;;; Nibble LUT helpers (shared with regex-prefilter.cl and regex-simd.cl)

(defun build-nibble-luts (set)
  "Return two 16-byte tables, LOW and HIGH, that tell if an ASCII byte is in
the ASCII-SET SET."
  (declare (type ascii-set set))
  (let ((low (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0))
        (high (make-array 16 :element-type '(unsigned-byte 8) :initial-element 0)))
    (dotimes (nibble 8)
      (setf (aref high nibble) (ash 1 nibble)))
    (dotimes (code 128)
      (when (ascii-set-member-p set code)
        (setf (aref low (logand code 15))
              (logior (aref low (logand code 15)) (ash 1 (ash code -4))))))
    (values low high)))

(defun widen-nibble-luts (low high)
  "Combine 16-byte LOW and HIGH into a 128-byte kernel table (LOW x4, HIGH x4)."
  (declare (type ub8-vector low high))
  (let ((wide (make-array 128 :element-type '(unsigned-byte 8) :initial-element 0)))
    (dotimes (i 64 wide)
      (setf (aref wide i) (aref low (logand i 15))
            (aref wide (+ 64 i)) (aref high (logand i 15))))))

;;; Charsets

(defun cs-bits (charset)
  "Return a new ASCII-SET of the ASCII members of CHARSET."
  (declare (type re-charset charset))
  (make-ascii-set (cs-lo charset) (cs-hi charset)))

(declaim (inline charset-ascii-bit-p))
(defun charset-ascii-bit-p (charset code)
  (declare (type re-charset charset)
           (type (integer 0 127) code))
  (if (< code 64)
      (logbitp code (cs-lo charset))
      (logbitp (- code 64) (cs-hi charset))))

(defun charset-in-ranges-p (charset code)
  (declare (type re-charset charset)
           (type fixnum code))
  (loop with ranges = (cs-ranges charset)
        for i from 0 below (length ranges) by 2
        thereis (<= (aref ranges i) code (aref ranges (1+ i)))))

(declaim (inline charset-in-classes-p))
(defun charset-in-classes-p (mask code &optional (utf8-p t))
  "True if CODE is in one of the classes whose bits are set in MASK."
  (declare (type (unsigned-byte 17) mask)
           (type fixnum code))
  (flet ((in-class-p (class)
           (declare (type (integer 0 16) class))
           (if (and utf8-p (> code 127) (< class +table-classes+))
               (wide-class-p code class)
               (char-class-p code class utf8-p))))
    (declare (inline in-class-p))
    (loop with rest of-type (unsigned-byte 17) = mask
          while (plusp rest)
          ;; the lowest class that is left
          thereis (in-class-p (1- (integer-length (logand rest (- rest)))))
          do (setf rest (logand rest (1- rest))))))

(defun charset-holds (charset code &optional (utf8-p t))
  "Return true if character CODE is listed in CHARSET, ignoring negation."
  (declare (type re-charset charset)
           (type fixnum code))
  (let ((mask (cs-class-mask charset)))
    (cond ((< code 128)
           (charset-ascii-bit-p charset code))
          ((charset-in-ranges-p charset code) t)
          ((not (zerop mask))
           (charset-in-classes-p mask code utf8-p))
          (t nil))))

(declaim (inline charset-member))
(defun charset-member (charset code &optional (utf8-p t))
  "Return :YES or :NO for whether CHARSET matches CODE."
  (declare (type re-charset charset)
           (type fixnum code))
  (let ((held (charset-holds charset code utf8-p)))
    (if (if (cs-negated charset) (not held) held)
        :yes
        :no)))

(defun make-single-charset (code)
  "Return a charset that matches only character CODE."
  (declare (type (unsigned-byte 32) code))
  (let ((charset (make-re-charset)))
    (cond ((< code 64) (setf (cs-lo charset) (ash 1 code)))
          ((< code 128) (setf (cs-hi charset) (ash 1 (- code 64))))
          (t (setf (cs-ranges charset)
                   (make-array 2 :element-type 'fixnum
                                 :initial-contents (list code code)))))
    charset))

(declaim (inline charset-only-bits-p))
(defun charset-only-bits-p (charset)
  "Return true if CHARSET lists only ASCII characters and no non-ASCII ranges/classes."
  (declare (type re-charset charset))
  (and (zerop (length (cs-ranges charset)))
       (zerop (cs-class-mask charset))))

(declaim (inline charset-bits-disjoint-p charset-bits-within-p))
(defun charset-bits-disjoint-p (one other)
  (declare (type re-charset one other))
  (and (zerop (logand (cs-lo one) (cs-lo other)))
       (zerop (logand (cs-hi one) (cs-hi other)))))

(defun charset-bits-within-p (one other)
  "Return true if all ASCII characters of charset ONE are also in OTHER."
  (declare (type re-charset one other))
  (and (zerop (logandc2 (cs-lo one) (cs-lo other)))
       (zerop (logandc2 (cs-hi one) (cs-hi other)))))

(defun charsets-exclusive-p (body following)
  "Return true if two charsets are known to have no character in common."
  (declare (type re-charset body following))
  (let ((body-negated (cs-negated body))
        (following-negated (cs-negated following)))
    (cond ((and body-negated following-negated)
           nil)
          (following-negated
           (and (charset-only-bits-p body)
                (charset-bits-within-p body following)))
          ((not (charset-only-bits-p following))
           nil)
          (body-negated
           (charset-bits-within-p following body))
          (t
           (charset-bits-disjoint-p body following)))))

(defun prepare-charset-skip (charset case-fold utf8)
  "Precompute SIMD skip metadata on CHARSET when its stop condition is ASCII-only."
  (declare (type re-charset charset))
  (when (and (zerop (length (cs-ranges charset)))
             (or (not utf8) (zerop (cs-class-mask charset))))
    (let ((set (cs-bits charset)))
      (when case-fold
        (dotimes (code 128)
          (when (ascii-set-member-p set code)
            (dolist (twin (unfold-ascii-codes (fold-code code t utf8)))
              (ascii-set-add set twin)))))
      (if (cs-negated charset)
          ;; Negated ASCII-only set: stop on any byte in SET (non-ASCII bytes >= 128 never stop).
          (let ((cnt (ascii-set-count set)))
            (cond
              ((= cnt 1)
               (setf (cs-skip-kind charset) :byte
                     (cs-skip-byte charset) (ascii-set-last set)))
              ((> cnt 1)
               (multiple-value-bind (low high) (build-nibble-luts set)
                 (setf (cs-skip-kind charset) :lut
                       (cs-skip-lut-wide charset) (widen-nibble-luts low high))))))
          ;; Positive ASCII-only set: stop on any ASCII byte NOT in SET, or any byte >= 128.
          (let ((inv (ascii-set-complement set)))
            (multiple-value-bind (low high) (build-nibble-luts inv)
              (setf (cs-skip-kind charset) :lut-or-nonascii
                    (cs-skip-lut-wide charset) (widen-nibble-luts low high)))))))
  charset)

;;; Literals
(declaim (inline fold-codes))
(defun fold-codes (codes case-fold &optional (utf8 t))
  "Return the character CODES in lower case, if ignoring case."
  (if case-fold
      (mapcar (lambda (code) (fold-code code t utf8)) codes)
      codes))

(defun make-literal (codes case-fold &optional (utf8 t))
  "Encode CODES into a UB8-VECTOR literal (UTF-8 when UTF8 is true)."
  (let ((translated (fold-codes codes case-fold utf8)))
    (codes-to-utf8-vector translated utf8)))

;;; Code walking for mutually-exclusive loop elimination

(declaim (inline failure-jump-op-p consuming-op-p condition-op-p
                 jump-back-op-p fork-op-p insn-target-pos op-at))
(defun failure-jump-op-p (op)
  (or (eql op +re-on-failure-jump+)
      (eql op +re-on-failure-jump-loop+)
      (eql op +re-on-failure-jump-nastyloop+)
      (eq op :smart)
      (eq op :ofks)))

(defun consuming-op-p (op)
  (or (eql op +re-succeed+) (eql op +re-exactn+) (eql op +re-charset+)
      (eql op +re-anychar+) (eql op +re-syntaxspec+) (eql op +re-notsyntaxspec+)))

(defun condition-op-p (op)
  (or (eql op +re-begbuf+) (eql op +re-wordbound+) (eql op +re-notwordbound+)
      (eql op +re-begline+) (eql op +re-endline+) (eql op +re-endbuf+)
      (eql op +re-wordbeg+) (eql op +re-wordend+)))

(defun jump-back-op-p (op)
  (or (eql op +re-jump+) (eql op +re-counter-next+)))

(defun fork-op-p (op)
  (or (failure-jump-op-p op) (eql op +re-counter-loop+)))

(defun insn-target-pos (insn)
  (declare (type insn insn))
  (the fixnum (label-pos (insn-target insn))))

(defun op-at (insns index)
  (declare (type simple-vector insns)
           (type fixnum index))
  (insn-op (the insn (aref insns index))))

(defun follow-targets (insns function first second from loop-beg loop-end two-way)
  (declare (type simple-vector insns)
           (type function function)
           (type fixnum first second from loop-beg loop-end))
  (when two-way
    (when (> first second)
      (rotatef first second))
    (when (or (<= second from)
              (not (walk-firstchars insns function second loop-beg loop-end)))
      (return-from follow-targets :fail)))
  (cond ((> first from) (values first loop-beg loop-end))
        ((< first loop-beg) :fail)
        ((= first loop-beg) :true)
        (t (values first first second))))

(defun step-jump (insns function p loop-beg loop-end)
  (declare (type simple-vector insns)
           (type function function)
           (type fixnum p loop-beg loop-end))
  (let ((target (insn-target-pos (aref insns p))))
    (cond ((> target p)
           (values target loop-beg loop-end))
          ((fork-op-p (op-at insns target))
           (follow-targets insns function target (insn-target-pos (aref insns target))
                           p loop-beg loop-end t))
          (t
           (follow-targets insns function target loop-end p loop-beg loop-end nil)))))

(defun fork-other-way (insns p target)
  (declare (type simple-vector insns)
           (type fixnum p target))
  (let ((next (1+ p)))
    (if (and (failure-jump-op-p (op-at insns p))
             (< next (length insns))
             (eql (op-at insns next) +re-jump+))
        (let ((start (insn-target-pos (aref insns next))))
          (if (or (> start p) (> target p))
              start
              next))
        next)))

(defun step-fork (insns function p loop-beg loop-end)
  (declare (type simple-vector insns)
           (type function function)
           (type fixnum p loop-beg loop-end))
  (let ((target (insn-target-pos (aref insns p))))
    (follow-targets insns function target (fork-other-way insns p target)
                    p loop-beg loop-end t)))

(defun after-counter-reset (insns p)
  (declare (type simple-vector insns)
           (type fixnum p))
  (let ((reset (aref insns p))
        (next (and (< (1+ p) (length insns)) (aref insns (1+ p)))))
    (if (and next
             (eql (insn-op next) +re-counter-loop+)
             (= (insn-a next) (insn-a reset))
             (> (insn-b next) 0))
        (+ p 2)
        (1+ p))))

(defun walk-step (insns function p loop-beg loop-end)
  (declare (type simple-vector insns)
           (type function function)
           (type fixnum p loop-beg loop-end))
  (let ((op (op-at insns p)))
    (cond ((consuming-op-p op)
           (if (funcall function p) :true :fail))
          ((condition-op-p op)
           (if (funcall function p)
               :true
               (values (1+ p) loop-beg loop-end)))
          ((eql op +re-duplicate+)
           (if (funcall function p)
               (values (1+ p) loop-beg loop-end)
               :fail))
          ((jump-back-op-p op)
           (step-jump insns function p loop-beg loop-end))
          ((fork-op-p op)
           (step-fork insns function p loop-beg loop-end))
          ((eql op +re-counter-reset+)
           (values (after-counter-reset insns p) loop-beg loop-end))
          ((or (eql op +re-no-op+)
               (eql op +re-start-memory+)
               (eql op +re-stop-memory+))
           (values (1+ p) loop-beg loop-end))
          (t
           (error "Impossible instruction in a regexp: ~S" op)))))

(defun walk-firstchars (insns function p loop-beg loop-end)
  (declare (type simple-vector insns)
           (type function function)
           (type fixnum p loop-beg loop-end))
  (loop
    (cond ((= p (length insns)) (return nil))
          ((= p loop-end) (return t))
          ((> p loop-end) (return nil)))
    (multiple-value-bind (next next-beg next-end)
        (walk-step insns function p loop-beg loop-end)
      (case next
        (:true (return t))
        (:fail (return nil))
        (t (setf p next
                 loop-beg next-beg
                 loop-end next-end))))))

(declaim (inline forall-firstchar))
(defun forall-firstchar (insns start function)
  (declare (type simple-vector insns)
           (type fixnum start))
  (walk-firstchars insns function start -1 (1+ (length insns))))

;;; Non-backtracking loop elimination

(defstruct (loop-body (:conc-name body-)
                      (:constructor make-loop-body (op a char set))
                      (:copier nil))
  (op 0 :type (or fixnum keyword))
  (a 0 :type fixnum)
  (char nil :type (or null (unsigned-byte 8)))
  (set nil :type (or null re-charset))
  (unconstrained t))

(defun describe-loop-body (insn consts)
  (declare (type insn insn)
           (type adjustable-vector consts))
  (let ((op (insn-op insn))
        (a (insn-a insn)))
    (make-loop-body op a
                    (and (eql op +re-exactn+)
                         (= (length (the ub8-vector (const-at consts a))) 1)
                         (aref (the ub8-vector (const-at consts a)) 0))
                    (and (eql op +re-charset+) (const-at consts a)))))

(declaim (inline constrain syntax-body-p))
(defun constrain (body excluded)
  (unless excluded
    (setf (body-unconstrained body) nil))
  excluded)

(defun syntax-body-p (body op class)
  (declare (type loop-body body)
           (type fixnum class))
  (and (eql (body-op body) op)
       (= (body-a body) class)))

(declaim (inline excludes-char-p))
(defun excludes-char-p (body code)
  (declare (type loop-body body)
           (type fixnum code))
  (cond ((body-char body) (/= code (body-char body)))
        ((body-set body) (eq (charset-member (body-set body) code) :no))
        (t nil)))

(declaim (inline excludes-charset-p))
(defun excludes-charset-p (body following)
  (declare (type loop-body body)
           (type re-charset following))
  (cond ((body-char body) (eq (charset-member following (body-char body)) :no))
        ((body-set body) (charsets-exclusive-p (body-set body) following))
        (t nil)))

(declaim (inline excludes-word-edge-p))
(defun excludes-word-edge-p (body op)
  (declare (type loop-body body))
  (cond ((eql op +re-wordbeg+)
         (syntax-body-p body +re-notsyntaxspec+ +sword+))
        ((eql op +re-wordend+)
         (syntax-body-p body +re-syntaxspec+ +sword+))
        (t nil)))

(defun excludes-insn-p (body insn consts &optional multiline (delim 10))
  (declare (type loop-body body)
           (type insn insn)
           (type adjustable-vector consts))
  (let ((op (insn-op insn))
        (a (insn-a insn)))
    (cond ((eql op +re-succeed+) (body-unconstrained body))
          ((eql op +re-exactn+)
           (let ((lit (the ub8-vector (const-at consts a))))
             (and (plusp (length lit))
                  (< (aref lit 0) 128)
                  (excludes-char-p body (aref lit 0)))))
          ((eql op +re-charset+) (excludes-charset-p body (const-at consts a)))
          ((eql op +re-syntaxspec+) (syntax-body-p body +re-notsyntaxspec+ a))
          ((eql op +re-notsyntaxspec+) (syntax-body-p body +re-syntaxspec+ a))
          ((eql op +re-endline+)
           (if multiline
               (constrain body (excludes-char-p body delim))
               t))
          ((eql op +re-endbuf+) t)
          ((or (eql op +re-wordbeg+) (eql op +re-wordend+))
           (constrain body (excludes-word-edge-p body op)))
          ((condition-op-p op) (constrain body nil))
          (t nil))))

(defun mutually-exclusive-p (insns body-index exit-pos consts
                             &optional multiline (delim 10))
  (declare (type simple-vector insns)
           (type adjustable-vector consts)
           (type fixnum body-index exit-pos))
  (let ((body (describe-loop-body (aref insns body-index) consts)))
    (forall-firstchar insns exit-pos
                      (lambda (index)
                        (excludes-insn-p body (aref insns index) consts multiline delim)))))

;;; Code emission

(defstruct (code-builder (:conc-name builder-)
                         (:constructor make-code-builder (case-fold utf8))
                         (:copier nil))
  (case-fold nil :type boolean)
  (utf8 t :type boolean)
  (insns (make-array 64 :adjustable t :fill-pointer 0)
   :type adjustable-vector)
  (consts (make-array 16 :adjustable t :fill-pointer 0)
   :type adjustable-vector)
  (counters 0 :type fixnum)
  (smart '()))

(declaim (inline emit emit-jump place-label place-here add-const))
(defun emit (builder op &optional (a 0) (b 0) (c 0) target)
  (vector-push-extend (make-insn op a b c target) (builder-insns builder)))

(defun emit-jump (builder op label)
  (emit builder op 0 0 0 label))

(defun place-label (builder label)
  (setf (label-pos label) (fill-pointer (builder-insns builder)))
  label)

(defun place-here (builder)
  (place-label builder (make-label)))

(defun add-const (builder object)
  (vector-push-extend object (builder-consts builder)))

(defun emit-literal (builder codes)
  (emit builder +re-exactn+
        (add-const builder (make-literal codes
                                         (builder-case-fold builder)
                                         (builder-utf8 builder)))))

(defun emit-seq (builder nodes)
  (loop while nodes
        do (if (eq (first (first nodes)) :char)
               (emit-literal builder
                             (loop while (and nodes (eq (first (first nodes)) :char))
                                   collect (second (pop nodes))))
               (emit-node builder (pop nodes)))))

(defun emit-alternatives (builder alternatives)
  (loop with exit = (make-label)
        for (alternative . more) on alternatives
        do (if more
               (let ((next (make-label)))
                 (emit-jump builder +re-on-failure-jump+ next)
                 (emit-node builder alternative)
                 (emit-jump builder +re-jump+ exit)
                 (place-label builder next))
               (emit-node builder alternative))
        finally (return (place-label builder exit))))

(defun emit-group (builder number body)
  (declare (type fixnum number))
  (let ((kept (<= number +re-max-regnum+)))
    (when kept
      (emit builder +re-start-memory+ number))
    (emit-node builder body)
    (when kept
      (emit builder +re-stop-memory+ number))))

;;; Loops

(defun emit-optional (builder op body)
  (let ((exit (make-label)))
    (emit-jump builder op exit)
    (emit-node builder body)
    (place-label builder exit)))

(defun emit-star (builder op body)
  (let ((start (place-here builder))
        (exit (make-label)))
    (emit-jump builder op exit)
    (emit-node builder body)
    (emit-jump builder +re-jump+ start)
    (place-label builder exit)))

(defun emit-smart-star (builder body)
  (push (fill-pointer (builder-insns builder)) (builder-smart builder))
  (emit-star builder :smart body))

(defun emit-plus (builder op body)
  (let ((start (place-here builder))
        (exit (make-label)))
    (emit-node builder body)
    (emit-jump builder op exit)
    (emit-jump builder +re-jump+ start)
    (place-label builder exit)))

(defun emit-greedy-loop (builder body zero)
  (let* ((simple (simple-node-p body (builder-utf8 builder)))
         (op (if (or simple (not (ast-nullable-p body)))
                 +re-on-failure-jump+
                 +re-on-failure-jump-loop+)))
    (cond ((not simple)
           (if zero
               (emit-star builder op body)
               (emit-plus builder op body)))
          (t
           (unless zero
             (emit-node builder body))
           (emit-smart-star builder body)))))

(defun emit-simple-repeat (builder body zero many greedy)
  (declare (ignore greedy))
  (if many
      (emit-greedy-loop builder body zero)
      (emit-optional builder +re-on-failure-jump+ body)))

(defun emit-counted-loop (builder body minimum maximum)
  (let ((counter (builder-counters builder))
        (head (make-label))
        (exit (make-label)))
    (incf (builder-counters builder))
    (emit builder +re-counter-reset+ counter)
    (place-label builder head)
    (emit builder +re-counter-loop+ counter minimum maximum exit)
    (emit-node builder body)
    (emit builder +re-counter-next+ counter 0 0 head)
    (place-label builder exit)))

(defun emit-interval (builder body minimum maximum)
  (declare (type (integer 0 #.+re-dup-max+) minimum)
           (type (integer -1 #.+re-dup-max+) maximum))
  (cond ((and (= minimum 0) (= maximum -1))
         (emit-star builder +re-on-failure-jump-loop+ body))
        ((and (= minimum 0) (= maximum 1))
         (emit-optional builder +re-on-failure-jump-loop+ body))
        (t
         (emit-counted-loop builder body minimum maximum))))

(defun emit-repeat (builder body minimum maximum greedy style)
  (declare (type (integer 0 #.+re-dup-max+) minimum)
           (type (integer -1 #.+re-dup-max+) maximum))
  (ecase style
    (:simple (emit-simple-repeat builder body (= minimum 0) (= maximum -1) greedy))
    (:interval (emit-interval builder body minimum maximum))))

(defun assertion-op (kind)
  (ecase kind
    (:bol +re-begline+)
    (:eol +re-endline+)
    (:bos +re-begbuf+)
    (:eos +re-endbuf+)
    (:wordbound +re-wordbound+)
    (:notwordbound +re-notwordbound+)
    (:wordbeg +re-wordbeg+)
    (:wordend +re-wordend+)))

(defun emit-node (builder node)
  (ecase (first node)
    (:seq (emit-seq builder (rest node)))
    (:alt (emit-alternatives builder (rest node)))
    (:group (emit-group builder (second node) (third node)))
    (:repeat (apply #'emit-repeat builder (rest node)))
    (:empty nil)
    (:char (emit-literal builder (list (second node))))
    (:any (emit builder +re-anychar+))
    (:set
     (let ((cs (second node)))
       (prepare-charset-skip cs (builder-case-fold builder) (builder-utf8 builder))
       (emit builder +re-charset+ (add-const builder cs))))
    (:syntax (emit builder +re-syntaxspec+ (second node)))
    (:not-syntax (emit builder +re-notsyntaxspec+ (second node)))
    (:backref (emit builder +re-duplicate+ (second node)))
    (:assert (emit builder (assertion-op (second node))))))

;;; Smart loop resolution

(defun decide-smart-loop (insns index consts &optional multiline (delim 10))
  (declare (type simple-vector insns)
           (type fixnum index)
           (type adjustable-vector consts))
  (let ((insn (aref insns index)))
    (setf (insn-op insn)
          (if (mutually-exclusive-p insns (1+ index) (insn-target-pos insn) consts
                                multiline delim)
              :ofks
              +re-on-failure-jump+))))

(defun skip-instruction (body consts case-fold utf8)
  (declare (type insn body)
           (type adjustable-vector consts))
  (let ((op (insn-op body))
        (a (insn-a body)))
    (cond ((eql op +re-anychar+) (values +re-skip-anychar+ 0))
          ((eql op +re-charset+) (values +re-skip-charset+ a))
          ((eql op +re-exactn+)
           (let* ((lit (the ub8-vector (const-at consts a)))
                  (cs (make-single-charset (aref lit 0))))
             (prepare-charset-skip cs case-fold utf8)
             (values +re-skip-charset+ (vector-push-extend cs consts))))
          ((eql op +re-syntaxspec+) (values +re-skip-syntax+ a))
          ((eql op +re-notsyntaxspec+) (values +re-skip-notsyntax+ a))
          (t (error "A loop over what is no character: ~S" op)))))

(defun make-skip-loop (insns index consts case-fold utf8)
  (declare (type simple-vector insns)
           (type fixnum index)
           (type adjustable-vector consts))
  (let ((insn (aref insns index))
        (body (aref insns (1+ index)))
        (jump (aref insns (+ index 2))))
    (multiple-value-bind (op a) (skip-instruction body consts case-fold utf8)
      (setf (insn-op insn) op
            (insn-a insn) a
            (insn-target insn) nil
            (insn-op body) :deleted
            (insn-op jump) :deleted))))

;;; Choices that the next byte rules out
;;;
;;; An on-failure-jump leaves a choice to go on at its target.  Where every way
;;; on from the target begins by reading a byte, a choice made when the next
;;; byte is none of those would fail at once, so the matcher does not make it.
;;; The guard of the instruction is a table with a 1 for each byte that the
;;; way may begin with.

(defconstant +re-guard-limit+ 1000
  "A longer program gets no guards, as finding them takes time that grows with
the square of its length.")

(defvar *regex-guards-enabled* t
  "When nil, no regexp gets guards, so that every choice is made.")

(defun %add-bytes (table predicate)
  "Put a 1 in TABLE for each ASCII byte that PREDICATE is true of, and for each
byte that is not ASCII.  Return true."
  (declare (type (simple-array (unsigned-byte 8) (256)) table)
           (type function predicate))
  (dotimes (byte 256 t)
    (when (or (>= byte 128) (funcall predicate byte))
      (setf (aref table byte) 1))))

(defun %add-literal-bytes (table literal case-fold utf8)
  "Put a 1 in TABLE for each byte that a match of the string LITERAL may begin
with.  Return false if they are not known."
  (declare (type (simple-array (unsigned-byte 8) (256)) table)
           (type ub8-vector literal))
  (cond ((zerop (length literal)) nil)
        ((not case-fold) (setf (aref table (aref literal 0)) 1))
        ;; The literal is in lower case here.
        ((< (aref literal 0) 128)
         (%add-bytes table (lambda (byte)
                             (= (fold-code byte t utf8) (aref literal 0)))))
        (t nil)))

(defun %add-first-bytes (table insn consts case-fold utf8)
  "Put a 1 in TABLE for each byte that the instruction INSN may read first.
Return false if it is not one that has to read, or the bytes are not known."
  (declare (type (simple-array (unsigned-byte 8) (256)) table)
           (type insn insn)
           (type adjustable-vector consts))
  (let ((op (insn-op insn))
        (a (insn-a insn)))
    (flet ((in-set (byte)
             (eq (charset-member (const-at consts a)
                                 (fold-code byte case-fold utf8) utf8)
                 :yes))
           (in-class (byte)
             (if (eql a +sword+)
                 (word-code-p byte nil)
                 (space-code-p byte nil))))
      (cond ((eql op +re-exactn+)
             (%add-literal-bytes table (const-at consts a) case-fold utf8))
            ((eql op +re-charset+)
             (%add-bytes table #'in-set))
            ((eql op +re-syntaxspec+)
             (%add-bytes table #'in-class))
            ((eql op +re-notsyntaxspec+)
             (%add-bytes table (lambda (byte) (not (in-class byte)))))))))

(defun %next-insns (insns index)
  "The indices of the instructions that may run after the one at INDEX, which
reads nothing.  An assertion is passed as if it held."
  (declare (type simple-vector insns)
           (type fixnum index))
  (let* ((insn (aref insns index))
         (op (insn-op insn)))
    (cond ((jump-back-op-p op) (list (insn-target-pos insn)))
          ((fork-op-p op) (list (1+ index) (insn-target-pos insn)))
          (t (list (1+ index))))))

(defun %choice-guard (insns start consts case-fold utf8)
  "Return the guard for going on at the instruction START, or nil if that way
may read nothing, or may begin with any byte."
  (declare (type simple-vector insns)
           (type fixnum start)
           (type adjustable-vector consts))
  (loop with table = (make-array 256 :element-type '(unsigned-byte 8)
                                     :initial-element 0)
        with seen = (make-array (length insns) :element-type 'bit
                                               :initial-element 0)
        with todo = (list start)
        while todo
        do (let* ((index (pop todo))
                  (insn (aref insns index)))
             (cond ((= (sbit seen index) 1))
                   ((not (or (consuming-op-p (insn-op insn))
                             (eql (insn-op insn) +re-duplicate+)))
                    (setf todo (nconc (%next-insns insns index) todo)))
                   ((not (%add-first-bytes table insn consts case-fold utf8))
                    (return nil)))
             (setf (sbit seen index) 1))
        ;; A table with no 0 rules nothing out.
        finally (return (and (find 0 table) table))))

(defun guard-choices (insns consts case-fold utf8)
  "Give each on-failure-jump of INSNS its guard, if it can have one."
  (declare (type simple-vector insns)
           (type adjustable-vector consts))
  (when (and *regex-guards-enabled* (<= (length insns) +re-guard-limit+))
    (loop for insn across insns
          when (eql (insn-op insn) +re-on-failure-jump+)
            do (setf (insn-guard insn)
                     (%choice-guard insns (insn-target-pos insn)
                                    consts case-fold utf8)))))

(defun resolve-smart-loops (insns consts smart case-fold utf8
                             &optional multiline (delim 10))
  (declare (type simple-vector insns)
           (type adjustable-vector consts)
           (type list smart))
  (dolist (index smart)
    (decide-smart-loop insns index consts multiline delim))
  ;; This has to come before the simple loops become skip instructions.
  (guard-choices insns consts case-fold utf8)
  (dolist (index smart)
    (when (eq (op-at insns index) :ofks)
      (make-skip-loop insns index consts case-fold utf8))))

(defun generate-code (ast case-fold utf8 &optional multiline (delim 10))
  (let ((builder (make-code-builder case-fold utf8)))
    (emit-node builder ast)
    (emit builder +re-succeed+)
    (let ((insns (coerce (builder-insns builder) 'simple-vector)))
      (resolve-smart-loops insns
                           (builder-consts builder)
                           (builder-smart builder)
                           case-fold
                           utf8
                           multiline
                           delim)
      (values insns
              (builder-consts builder)
              (builder-counters builder)))))

;;; Word assembly

(defun instruction-addresses (insns)
  (declare (type simple-vector insns))
  (let ((addresses (make-array (1+ (length insns)) :element-type 'fixnum))
        (total 0))
    (dotimes (i (length insns))
      (setf (aref addresses i) total)
      (unless (eq (op-at insns i) :deleted)
        (incf total (insn-size (aref insns i)))))
    (setf (aref addresses (length insns)) total)
    addresses))

(declaim (inline jump-distance u32))
(defun jump-distance (insn at addresses)
  (declare (type insn insn)
           (type fixnum at)
           (type fixnum-vector addresses))
  (the fixnum (- (aref addresses (insn-target-pos insn)) at)))

(defun u32 (number)
  (declare (type (signed-byte 64) number))
  (logand number #xffffffff))

(defun write-insn (insn words at addresses)
  (declare (type insn insn)
           (type u32-vector words)
           (type fixnum at)
           (type fixnum-vector addresses))
  (let ((op (insn-op insn)))
    (setf (aref words at)
          (re-word op (if (eq (svref *re-opcode-kinds* op) :jump)
                          (jump-distance insn at addresses)
                          (insn-a insn))))
    (cond ((eql op +re-counter-loop+)
           (setf (aref words (+ at 1)) (u32 (insn-b insn))
                 (aref words (+ at 2)) (u32 (insn-c insn))
                 (aref words (+ at 3)) (u32 (jump-distance insn at addresses))))
          ((eql op +re-counter-next+)
           (setf (aref words (+ at 1)) (u32 (jump-distance insn at addresses)))))))

(defun assemble-code (insns)
  (declare (type simple-vector insns))
  (let* ((addresses (instruction-addresses insns))
         (words (make-array (aref addresses (length insns))
                            :element-type '(unsigned-byte 32) :initial-element 0)))
    (dotimes (i (length insns) words)
      (unless (eq (op-at insns i) :deleted)
        (write-insn (aref insns i) words (aref addresses i) addresses)))))

(defun assemble-guards (insns)
  "Return a vector with the guard of each instruction of INSNS where the words
of the instruction begin, and nil elsewhere."
  (declare (type simple-vector insns))
  (loop with addresses of-type fixnum-vector = (instruction-addresses insns)
        with guards = (make-array (aref addresses (length insns))
                                  :initial-element nil)
        for insn across insns
        for at across addresses
        when (insn-guard insn)
          do (setf (svref guards at) (insn-guard insn))
        finally (return guards)))

;;; The leading repetition
;;;
;;; If every match begins with a repetition without bound of one character,
;;; and the regexp fails at some position, then it also fails at the later
;;; positions of the run of such characters there: whatever matches from one of
;;; them matches from the first, the repetition eating the bytes in between.

(defun %atom-byte-p (node byte case-fold utf8)
  "True if the one-character NODE takes the ASCII BYTE."
  (declare (type list node)
           (type (unsigned-byte 8) byte))
  (let ((code (fold-code byte case-fold utf8)))
    (case (first node)
      (:char (= code (fold-code (the fixnum (second node)) case-fold utf8)))
      (:any (/= byte 10))
      (:set (eq (charset-member (second node) code utf8) :yes))
      (:syntax (if (eql (second node) +sword+)
                   (word-code-p byte nil)
                   (space-code-p byte nil))))))

(defun %one-char-node (node)
  "The one-character node that is all of NODE, or nil."
  (declare (type list node))
  (case (first node)
    ((:char :any :set :syntax) node)
    (:group (%one-char-node (third node)))
    (:seq (and (null (cddr node)) (second node)
               (%one-char-node (second node))))))

(defun %leading-atom (node)
  "The character that every match of NODE begins by repeating, or nil."
  (declare (type list node))
  (case (first node)
    (:group (%leading-atom (third node)))
    (:seq (let* ((items (rest node))
                 (first (find :empty (the list items)
                              :key #'first :test-not #'eq)))
            (and first (%leading-atom first))))
    (:repeat (destructuring-bind (body low high &rest more) (rest node)
               (declare (ignore more)
                        (type fixnum low high))
               (cond ((and (< high 0) (%one-char-node body)))
                     ((plusp low) (%leading-atom body)))))))

(defun %has-backref-p (node)
  (declare (type list node))
  (case (first node)
    (:backref t)
    (:group (%has-backref-p (third node)))
    ((:seq :alt) (some #'%has-backref-p (rest node)))
    (:repeat (%has-backref-p (second node)))))

(defun %lead-run (ast case-fold utf8)
  "The set of the bytes of the leading repetition of AST, or nil."
  (declare (type list ast))
  (let ((atom (and (not (%has-backref-p ast)) (%leading-atom ast))))
    (when atom
      (let ((set (make-array 256 :element-type 'bit :initial-element 0)))
        (dotimes (byte 128 set)
          (when (%atom-byte-p atom byte case-fold utf8)
            (setf (sbit set byte) 1)))))))

(defun pattern-text (octets utf8)
  "Return OCTETS as a string: decoded as UTF-8 if UTF8, else one character per
byte."
  (declare (type ub8-vector octets))
  (or (and utf8
           (handler-case (sb-ext:octets-to-string octets :external-format :utf-8)
             (error () nil)))
      (map 'simple-string #'code-char octets)))

(defun compile-regexp (pattern &key (dialect :bre) case-fold posix
                                    (utf8 t) (line-delim 10) multiline
                                    longest)
  "Compile PATTERN (string or UB8-VECTOR) into a COMPILED-REGEXP.
DIALECT is :BRE (default), :ERE or :EMACS. POSIX turns the GNU syntax off and
takes the longest match; LONGEST asks for the longest match alone."
  (let* ((case-fold (and case-fold t))
         (posix (and posix t))
         (utf8 (and utf8 t))
         (multiline (and multiline t))
         (codes (pattern-codes pattern utf8))
         (pat-str (if (stringp pattern)
                      (coerce pattern 'simple-string)
                      (pattern-text pattern utf8))))
    (multiple-value-bind (ast group-count)
        (parse-regexp codes :dialect dialect :case-fold case-fold
                            :posix posix :utf8 utf8)
      (multiple-value-bind (insns consts counters)
          (generate-code ast case-fold utf8 multiline line-delim)
        (declare (type adjustable-vector consts))
        (let ((regexp (make-compiled-regexp
                       :pattern pat-str
                       :dialect dialect
                       :case-fold case-fold
                       :posix (or posix (and longest t))
                       :utf8 utf8
                       :line-delim line-delim
                       :multiline multiline
                       :ops (assemble-code insns)
                       :guards (assemble-guards insns)
                       :consts (coerce consts 'simple-vector)
                       :group-count group-count
                       :counter-count counters
                       :lead-run (%lead-run ast case-fold utf8)
                       :ast ast)))
          (analyze-regexp regexp)
          (compile-regexp-jit regexp)
          regexp)))))

;;; regex-compile.cl ends here
