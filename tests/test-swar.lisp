;;; test-swar.lisp
;;; Copyright (C) 2026  Arthur Miller

;;; Cross-tier parity tests: every compiled tier (:avx512, :avx2, :swar) must
;;; match :scalar exactly across lengths 0..140, page boundaries, high bytes,
;;; negative mod-256 translit deltas, UTF-8 multibyte runs, and line counters.
;;;
;;; Run: sbcl --script test-swar.lisp

(require :asdf)
(dolist (dir '("../" "../../character-classes/"))
  (push (truename (merge-pathnames
                   dir (make-pathname :name nil :type nil
                                      :defaults *load-truename*)))
        asdf:*central-registry*))
(handler-bind ((warning #'muffle-warning))
  (asdf:load-system "cons-re" :force t))

(defpackage :test-swar
  (:use :cl :cons-re))
(in-package :test-swar)

(defvar *checks* 0)
(defvar *wrong* 0)

(defun check (what got want)
  (incf *checks*)
  (unless (equalp got want)
    (incf *wrong*)
    (when (<= *wrong* 25)
      (format t "WRONG ~a: got ~s, want ~s~%" what got want))))

(defun make-buf (len &optional (alphabet #(0 1 9 10 13 32 44 48 57 65 90 95 97 122 127 128 195 169 255)))
  (let ((buf (make-array (max 1 len) :element-type '(unsigned-byte 8))))
    (dotimes (i len buf)
      (setf (aref buf i) (aref alphabet (random (length alphabet)))))))

(defmacro with-tier (tier &body body)
  `(let ((*simd-tier* ,tier))
     ,@body))

(defun all-positions (sap start end byte)
  "Return the list of the offsets that SIMD-FIND-ALL-U8-SAP writes."
  (let ((positions (make-array (max 0 (- end start))
                               :element-type '(unsigned-byte 32))))
    (coerce (subseq positions 0 (simd-find-all-u8-sap sap start end byte
                                                      positions))
            'list)))

(defun check-find-kernels (tiers)
  (let ((lens (append (loop for n from 0 to 140 collect n)
                      '(255 256 257 511 512 513))))
    (dolist (len lens)
      (let* ((buf (make-buf len))
             (lit (coerce '(97 98 99 100) 'ub8-vector))
             (lit1 (coerce '(65) 'ub8-vector))
             (wide (let ((bits (cons-re::make-ascii-set)))
                     (dolist (c '(9 10 32 44 97 122))
                       (cons-re::ascii-set-add bits c))
                     (multiple-value-bind (lo hi) (cons-re::build-nibble-luts bits)
                       (cons-re::widen-nibble-luts lo hi)))))
        (when (>= len 12)
          (replace buf lit :start1 (floor len 2)))
        (sb-sys:with-pinned-objects (buf lit lit1 wide)
          (let ((sap (sb-sys:vector-sap buf)))
            (dolist (start (if (zerop len) '(0) (list 0 (min 3 len) (min 7 len))))
              (let ((end len))
                (dolist (b '(0 9 10 32 97 127 128 255))
                  (let ((wf (with-tier :scalar (simd-find-u8-sap-forward sap start end b)))
                        (wb (with-tier :scalar (simd-find-u8-sap-backward sap start end b)))
                        (wc (with-tier :scalar (simd-count-u8-sap sap start end b))))
                    (dolist (tier tiers)
                      (check (list 'find-u8-fwd tier len start b)
                             (with-tier tier (simd-find-u8-sap-forward sap start end b)) wf)
                      (check (list 'find-u8-bwd tier len start b)
                             (with-tier tier (simd-find-u8-sap-backward sap start end b)) wb)
                      (check (list 'count-u8 tier len start b)
                             (with-tier tier (simd-count-u8-sap sap start end b)) wc))))
                (let ((wf2 (with-tier :scalar (simd-find-bytes2-u8-sap-forward sap start end 9 255)))
                      (wb2 (with-tier :scalar (simd-find-bytes2-u8-sap-backward sap start end 9 255)))
                      (wf4 (with-tier :scalar (simd-find-bytes4-u8-sap-forward sap start end 9 10 13 32)))
                      (wb4 (with-tier :scalar (cons-re::simd-find-bytes4-u8-sap-backward sap start end 9 10 13 32)))
                      (wal-f (with-tier :scalar (cons-re::simd-find-ascii-lut-sap-forward sap start end wide)))
                      (wal-b (with-tier :scalar (cons-re::simd-find-ascii-lut-sap-backward sap start end wide)))
                      (wan-f (with-tier :scalar (cons-re::simd-find-ascii-lut-or-nonascii-sap-forward sap start end wide)))
                      (wan-b (with-tier :scalar (cons-re::simd-find-ascii-lut-or-nonascii-sap-backward sap start end wide))))
                  (dolist (tier tiers)
                    (check (list 'bytes2-fwd tier len start)
                           (with-tier tier (simd-find-bytes2-u8-sap-forward sap start end 9 255)) wf2)
                    (check (list 'bytes2-bwd tier len start)
                           (with-tier tier (simd-find-bytes2-u8-sap-backward sap start end 9 255)) wb2)
                    (check (list 'bytes4-fwd tier len start)
                           (with-tier tier (simd-find-bytes4-u8-sap-forward sap start end 9 10 13 32)) wf4)
                    (check (list 'bytes4-bwd tier len start)
                           (with-tier tier (cons-re::simd-find-bytes4-u8-sap-backward sap start end 9 10 13 32)) wb4)
                    (check (list 'ascii-lut-fwd tier len start)
                           (with-tier tier (cons-re::simd-find-ascii-lut-sap-forward sap start end wide)) wal-f)
                    (check (list 'ascii-lut-bwd tier len start)
                           (with-tier tier (cons-re::simd-find-ascii-lut-sap-backward sap start end wide)) wal-b)
                    (check (list 'ascii-lut-nonascii-fwd tier len start)
                           (with-tier tier (cons-re::simd-find-ascii-lut-or-nonascii-sap-forward sap start end wide)) wan-f)
                    (check (list 'ascii-lut-nonascii-bwd tier len start)
                           (with-tier tier (cons-re::simd-find-ascii-lut-or-nonascii-sap-backward sap start end wide)) wan-b)))
                (when (> (- end start) 4)
                  (let ((lstop (- end 3)))
                    (dolist (fold '(nil t))
                      (let ((wf (with-tier :scalar (simd-find-literal-sap-forward sap start lstop lit 0 3 fold)))
                            (wb (with-tier :scalar (cons-re::simd-find-literal-sap-backward sap start lstop lit 0 3 fold))))
                        (dolist (tier tiers)
                          (check (list 'lit-fwd tier len start fold)
                                 (with-tier tier (simd-find-literal-sap-forward sap start lstop lit 0 3 fold)) wf)
                          (check (list 'lit-bwd tier len start fold)
                                 (with-tier tier (cons-re::simd-find-literal-sap-backward sap start lstop lit 0 3 fold)) wb))))))
                (dolist (target-k '(0 1 2 5 10 50))
                  (let ((wn (with-tier :scalar (multiple-value-list (simd-find-nth-u8-sap-forward sap start end 10 target-k)))))
                    (dolist (tier tiers)
                      (check (list 'nth tier len start target-k)
                             (with-tier tier (multiple-value-list (simd-find-nth-u8-sap-forward sap start end 10 target-k)))
                             wn))))
                (let ((wp (with-tier :scalar (all-positions sap start end 10))))
                  (dolist (tier tiers)
                    (check (list 'all tier len start)
                           (with-tier tier (all-positions sap start end 10))
                           wp)))
                (let ((we (with-tier :scalar (multiple-value-list (simd-count-empty-lines-sap sap start end 10)))))
                  (dolist (tier tiers)
                    (check (list 'empty-lines tier len start)
                           (with-tier tier (multiple-value-list (simd-count-empty-lines-sap sap start end 10)))
                           we)))
                (dolist (delim '(10 0))
                  (dolist (byte '(97 95 10 255))
                    (unless (= byte delim)
                      (dolist (fold '(nil t))
                        (let ((weol (with-tier :scalar (multiple-value-list
                                                        (cons-re::simd-count-eol-byte-lines-sap
                                                         sap start end byte fold delim)))))
                          (dolist (tier tiers)
                            (check (list 'eol-byte tier len start byte fold delim)
                                   (with-tier tier (multiple-value-list
                                                    (cons-re::simd-count-eol-byte-lines-sap
                                                     sap start end byte fold delim)))
                                   weol)))))))))))))))

(defun check-replace-and-translit (tiers)
  (dolist (len (append (loop for n from 0 to 140 collect n) '(255 256 257)))
    (let ((src (make-buf len))
          (want (make-array (max 1 len) :element-type '(unsigned-byte 8)))
          (got (make-array (max 1 len) :element-type '(unsigned-byte 8))))
      (sb-sys:with-pinned-objects (src want got)
        (let ((ssap (sb-sys:vector-sap src))
              (wsap (sb-sys:vector-sap want))
              (gsap (sb-sys:vector-sap got)))
          ;; Out-of-place replace
          (dolist (spec '((97 88 nil) (97 65 t) (255 0 nil) (0 255 nil)))
            (destructuring-bind (from to fold) spec
              (with-tier :scalar (simd-replace-u8-sap ssap 0 len wsap 0 from to fold))
              (dolist (tier tiers)
                (fill got 171)
                (with-tier tier (simd-replace-u8-sap ssap 0 len gsap 0 from to fold))
                (check (list 'replace tier len spec)
                       (subseq got 0 len) (subseq want 0 len)))))
          ;; In-place replace
          (let ((inplace-want (copy-seq src))
                (inplace-got (copy-seq src)))
            (sb-sys:with-pinned-objects (inplace-want inplace-got)
              (with-tier :scalar
                (simd-replace-u8-sap (sb-sys:vector-sap inplace-want) 0 len
                                     (sb-sys:vector-sap inplace-want) 0 97 65 t))
              (dolist (tier tiers)
                (replace inplace-got src)
                (with-tier tier
                  (simd-replace-u8-sap (sb-sys:vector-sap inplace-got) 0 len
                                       (sb-sys:vector-sap inplace-got) 0 97 65 t))
                (check (list 'replace-inplace tier len)
                       (subseq inplace-got 0 len) (subseq inplace-want 0 len)))))
          ;; Translit: both ASCII (lo + span <= 127, negative mod-256 delta 224)
          ;; and high-byte wrapping (lo + span > 127)
          (dolist (spec '((97 25 224) (65 25 32) (0 127 1) (200 100 55) (120 20 200)))
            (destructuring-bind (lo span delta) spec
              (with-tier :scalar (simd-translit-range-sap ssap wsap 0 len lo span delta))
              (dolist (tier tiers)
                (fill got 171)
                (with-tier tier (simd-translit-range-sap ssap gsap 0 len lo span delta))
                (check (list 'translit tier len spec)
                       (subseq got 0 len) (subseq want 0 len))))))))))

(defun check-charset-and-utf8-runs (tiers)
  (let ((patterns '("[0-9]+" "[a-zA-Z]+" "[aeiou]+" "[^,]+" "[^0-9]+" "[^aeiou]+"
                    "\\w+" "\\W+" "\\s+" "\\S+" "[[:alpha:]]+" "[^[:alpha:]]+"))
        (utf8-pieces (vector "a" "Z" "0" "_" " " (string #\Tab) (string #\Return)
                             (string #\Newline) (string (code-char 0)) "," "-"
                             "é" "λ" "世" "　"
                             (string (code-char #xff)) (string (code-char #x80)))))
    (flet ((rand-bytes (n)
             (let ((out (make-array 0 :element-type '(unsigned-byte 8)
                                      :adjustable t :fill-pointer t)))
               (dotimes (i n (coerce out '(simple-array (unsigned-byte 8) (*))))
                 (let ((p (aref utf8-pieces (random (length utf8-pieces)))))
                   (if (and (= (length p) 1) (>= (char-code (char p 0)) #x80)
                            (< (char-code (char p 0)) #x100))
                       (vector-push-extend (char-code (char p 0)) out)
                       (loop for b across (sb-ext:string-to-octets p :external-format :utf-8)
                             do (vector-push-extend b out))))))))
      (dolist (pat patterns)
        (dolist (delim '(10 0))
          (let* ((re-c (compile-regexp pat :dialect :ere :utf8 nil :line-delim delim))
                 (cr-c (build-charset-run re-c delim))
                 (re-u (compile-regexp pat :dialect :ere :utf8 t :line-delim delim))
                 (cr-u (build-charset-run re-u delim)))
            (dotimes (round 40)
              (let* ((buf (if (zerop (mod round 2))
                              (make-buf (random 140))
                              (rand-bytes (random 90))))
                     (len (length buf))
                     (start (let ((p (random (1+ len))))
                              (loop while (and (< p len)
                                               (= (logand (aref buf p) #xc0) #x80))
                                    do (incf p))
                              p)))
                (sb-sys:with-pinned-objects (buf)
                  (let ((sap (sb-sys:vector-sap buf)))
                    (when (and cr-c (null (cr-utf8-syntax cr-c)))
                      (let ((ws (with-tier :scalar (simd-find-charset-run-start-sap sap start len cr-c)))
                            (we (with-tier :scalar (simd-find-charset-run-end-sap sap start len cr-c)))
                            (wl (with-tier :scalar (multiple-value-list
                                                    (cons-re::simd-count-charset-lines-sap
                                                     sap start len cr-c)))))
                        (dolist (tier tiers)
                          (check (list 'cr-start pat delim tier len start (cr-kind cr-c))
                                 (with-tier tier (simd-find-charset-run-start-sap sap start len cr-c)) ws)
                          (check (list 'cr-end pat delim tier len start (cr-kind cr-c))
                                 (with-tier tier (simd-find-charset-run-end-sap sap start len cr-c)) we)
                          (check (list 'cr-lines pat delim tier len start (cr-kind cr-c))
                                 (with-tier tier (multiple-value-list
                                                  (cons-re::simd-count-charset-lines-sap
                                                   sap start len cr-c)))
                                 wl)))
                      (when (member (cr-kind cr-c) '(:range :range2 :pos-lut))
                        (dolist (k '(2 3 4 7 8))
                          (let ((wr (with-tier :scalar (multiple-value-list
                                                        (cons-re::simd-count-charset-runs-sap
                                                         sap start len cr-c k)))))
                            (dolist (tier tiers)
                              (check (list 'cr-runs pat delim tier len start k)
                                     (with-tier tier (multiple-value-list
                                                      (cons-re::simd-count-charset-runs-sap
                                                       sap start len cr-c k)))
                                     wr))))))
                    (when (and cr-u (cr-utf8-syntax cr-u))
                      (let ((ws (with-tier :scalar (simd-find-utf8-run-start-sap sap start len cr-u)))
                            (we (with-tier :scalar (simd-find-utf8-run-end-sap sap start len cr-u))))
                        (dolist (tier tiers)
                          (check (list 'utf8-start pat delim tier len start (cr-utf8-syntax cr-u))
                                 (with-tier tier (simd-find-utf8-run-start-sap sap start len cr-u)) ws)
                          (check (list 'utf8-end pat delim tier len start (cr-utf8-syntax cr-u))
                                 (with-tier tier (simd-find-utf8-run-end-sap sap start len cr-u)) we))))))))))))))

(defun check-teddy-and-set (tiers)
  (let* ((lits (coerce (mapcar (lambda (s) (sb-ext:string-to-octets s :external-format :utf-8))
                               '("ERROR" "WARN" "FATAL" "INFO"))
                       'simple-vector))
         (wide0 (cons-re::teddy-fill-pos-tables lits 0 nil))
         (wide1 (cons-re::teddy-fill-pos-tables lits 1 nil))
         (buf (sb-ext:string-to-octets
               (concatenate 'string (make-string 100 :initial-element #\x)
                            "WARN middle "
                            (make-string 100 :initial-element #\y)
                            "FATAL")
               :external-format :utf-8))
         (len (length buf))
         (many (loop for i below 20 collect (format nil "key_~2,'0d_val" i)))
         (set (with-tier :swar (make-string-set many)))
         (want-set (with-tier :scalar (make-string-set many)))
         (text (sb-ext:string-to-octets
                (concatenate 'string (make-string 90 :initial-element #\a) "key_17_val"
                             (make-string 40 :initial-element #\b))
                :external-format :utf-8)))
    (sb-sys:with-pinned-objects (buf text)
      (let ((bsap (sb-sys:vector-sap buf))
            (tsap (sb-sys:vector-sap text)))
        (let ((wt (with-tier :scalar (cons-re::simd-find-teddy-sap-forward bsap 0 len lits wide0 wide1 4 nil))))
          (dolist (tier tiers)
            (check (list 'teddy tier)
                   (with-tier tier (cons-re::simd-find-teddy-sap-forward bsap 0 len lits wide0 wide1 4 nil))
                   wt)))
        (let ((ws (with-tier :scalar (string-set-search want-set tsap 0 (length text)))))
          (check 'swar-no-fat-teddy (cons-re::set-fat set) nil)
          (dolist (tier tiers)
            (check (list 'string-set tier)
                   (with-tier tier (string-set-search set tsap 0 (length text)))
                   ws)))))
  ;; Backward Teddy parity across 1-, 2-, and 3+-byte literal sets, overlapping hits,
  ;; chunk boundaries (63/64/limit), limit = stop - 2, and short/empty spans.
  (flet ((to-lits (strs cf)
           (coerce (mapcar (lambda (s)
                             (let ((v (sb-ext:string-to-octets s :external-format :utf-8)))
                               (if cf
                                   (map 'ub8-vector (lambda (b) (if (<= 65 b 90) (+ b 32) b)) v)
                                   v)))
                           strs)
                   'simple-vector)))
    (dolist (spec '((("ERROR" "WARN" "FATAL" "INFO") nil)
                    (("ERROR" "WARN" "FATAL" "INFO") t)
                    (("ab" "bc" "cd") nil)
                    (("ab" "bc" "cd") t)
                    (("x" "y") nil)))
      (destructuring-bind (strs cf) spec
        (let* ((lits (to-lits strs cf))
               (min-len (reduce #'min lits :key #'length))
               (wide0 (cons-re::teddy-fill-pos-tables lits 0 cf))
               (wide1 (when (>= min-len 2) (cons-re::teddy-fill-pos-tables lits 1 cf)))
               (wide2 (when (>= min-len 3) (cons-re::teddy-fill-pos-tables lits 2 cf)))
               (by-first (cons-re::teddy-by-first-table lits cf))
               (raw (concatenate 'string
                                 (make-string 10 :initial-element #\z)
                                 "abcdINFO"
                                 (make-string 46 :initial-element #\.)
                                 "WARNERROR"
                                 (make-string 54 :initial-element #\.)
                                 "xFATALyabcbcd"
                                 (make-string 20 :initial-element #\q)))
               (buf (sb-ext:string-to-octets raw :external-format :utf-8))
               (len (length buf))
               (bt tiers))
          (sb-sys:with-pinned-objects (buf)
            (let ((sap (sb-sys:vector-sap buf)))
              ;; Exhaustive interesting windows including short spans and stop-2 limits
              (dolist (low (list 0 1 7 10 31 32 62 63 64 96 127 len))
                (dolist (high (list low (min len (+ low 1)) (min len (+ low 15))
                                    (min len (+ low 32)) (min len (+ low 64))
                                    64 65 66 72 (- len 2) (- len 1) len))
                  (let ((lo (min low len))
                        (hi (min high len)))
                    (when (<= lo hi)
                      (dolist (stop (list hi (min len (1+ hi)) (min len (+ hi 2)) len))
                        (let ((wf (with-tier :scalar
                                    (cons-re::simd-find-teddy-sap-forward
                                     sap lo stop lits wide0 wide1 min-len cf wide2 by-first)))
                              (want (with-tier :scalar
                                      (cons-re::simd-find-teddy-sap-backward
                                       sap lo hi lits stop cf by-first wide0 wide1 min-len wide2))))
                          (dolist (tier bt)
                            (check (list 'teddy-fwd tier strs cf lo stop)
                                   (with-tier tier
                                     (cons-re::simd-find-teddy-sap-forward
                                      sap lo stop lits wide0 wide1 min-len cf wide2 by-first))
                                   wf)
                            (check (list 'teddy-bwd tier strs cf lo hi stop)
                                   (with-tier tier
                                     (cons-re::simd-find-teddy-sap-backward
                                      sap lo hi lits stop cf by-first wide0 wide1 min-len wide2))
                                   want))))))))
              ;; Legacy 6/7-arg call without nibble LUTs
              (let ((want (with-tier :scalar
                            (cons-re::simd-find-teddy-sap-backward sap 0 len lits len cf by-first))))
                (dolist (tier bt)
                  (check (list 'teddy-bwd-legacy tier strs cf)
                         (with-tier tier
                           (cons-re::simd-find-teddy-sap-backward sap 0 len lits len cf by-first))
                         want)))))))
    ;; Overlapping hits inside a single 64-byte chunk: must return rightmost
    (let* ((lits (to-lits '("ab" "bc" "ba") nil))
           (wide0 (cons-re::teddy-fill-pos-tables lits 0 nil))
           (wide1 (cons-re::teddy-fill-pos-tables lits 1 nil))
           (by-first (cons-re::teddy-by-first-table lits nil))
           (buf (sb-ext:string-to-octets
                 (concatenate 'string (make-string 10 :initial-element #\z)
                              "abcbabc"
                              (make-string 50 :initial-element #\z))
                 :external-format :utf-8))
           (len (length buf)))
      (sb-sys:with-pinned-objects (buf)
        (let* ((sap (sb-sys:vector-sap buf))
               (want (with-tier :scalar
                      (cons-re::simd-find-teddy-sap-backward
                       sap 0 len lits len nil by-first wide0 wide1 2 nil))))
          ;; "abcbabc" starts at 10; last match is "bc" at 15
          (check 'teddy-bwd-overlap-exact want 15)
          (dolist (tier tiers)
            (check (list 'teddy-bwd-overlap tier)
                   (with-tier tier
                     (cons-re::simd-find-teddy-sap-backward
                      sap 0 len lits len nil by-first wide0 wide1 2 nil))
                   want)))))
    ;; Hit straddling 63/64 boundary and limit = stop - 2
    (let* ((lits (to-lits '("ab" "bc") nil))
           (wide0 (cons-re::teddy-fill-pos-tables lits 0 nil))
           (wide1 (cons-re::teddy-fill-pos-tables lits 1 nil))
           (by-first (cons-re::teddy-by-first-table lits nil))
           (buf (sb-ext:string-to-octets
                 (concatenate 'string (make-string 63 :initial-element #\z)
                              "ab"
                              (make-string 1 :initial-element #\z))
                 :external-format :utf-8)))
      (sb-sys:with-pinned-objects (buf)
        (let ((sap (sb-sys:vector-sap buf)))
          (dolist (tier (cons :scalar tiers))
            ;; len=66, hit "ab" at 63..65, high=65 (limit=64=stop-2)
            (check (list 'teddy-bwd-straddle-63 tier)
                   (with-tier tier
                     (cons-re::simd-find-teddy-sap-backward
                      sap 0 65 lits 66 nil by-first wide0 wide1 2 nil))
                   63)
            ;; high=64 (limit=63), hit "ab" at 63..65
            (check (list 'teddy-bwd-limit-63 tier)
                   (with-tier tier
                     (cons-re::simd-find-teddy-sap-backward
                      sap 0 64 lits 65 nil by-first wide0 wide1 2 nil))
                   63)
            ;; stop=64 cuts off 'b' at 64 -> must return -1
            (check (list 'teddy-bwd-cutoff tier)
                   (with-tier tier
                     (cons-re::simd-find-teddy-sap-backward
                      sap 0 64 lits 64 nil by-first wide0 wide1 2 nil))
                   -1)))))))))

(defun check-utf8-valid (tiers)
  (labels ((encode-utf8-raw (cp)
             (cond ((<= cp #x7f) (list cp))
                   ((<= cp #x7ff)
                    (list (logior #xc0 (ash cp -6))
                          (logior #x80 (logand cp #x3f))))
                   ((<= cp #xffff)
                    (list (logior #xe0 (ash cp -12))
                          (logior #x80 (logand (ash cp -6) #x3f))
                          (logior #x80 (logand cp #x3f))))
                   (t
                    (list (logior #xf0 (ash cp -18))
                          (logior #x80 (logand (ash cp -12) #x3f))
                          (logior #x80 (logand (ash cp -6) #x3f))
                          (logior #x80 (logand cp #x3f))))))
           (check-bytes (label bytes &optional (start 0))
             (let* ((vec (coerce bytes 'ub8-vector))
                    (len (length vec)))
               (sb-sys:with-pinned-objects (vec)
                 (let* ((sap (sb-sys:vector-sap vec))
                        (want (with-tier :scalar (utf8-valid-end sap start len)))
                        (want-p (with-tier :scalar (utf8-valid-sap-p sap start len))))
                   (dolist (tier tiers)
                     (check (list 'utf8-valid label tier start len)
                            (with-tier tier (utf8-valid-end sap start len)) want)
                     (check (list 'utf8-valid-p label tier start len)
                            (with-tier tier (utf8-valid-sap-p sap start len)) want-p)))))))
    (let* ((valid-cps '(#x00 #x7f #x80 #x7ff #x800 #xd7ff #xe000 #xffff #x10000 #x10ffff))
           (valid-seqs (mapcar #'encode-utf8-raw valid-cps))
           (invalid-seqs
             (list
              ;; C0/C1 overlong 2-byte
              '(#xc0 #x80) '(#xc0 #xaf) '(#xc1 #xbf)
              ;; E0 80..9F overlong 3-byte
              '(#xe0 #x80 #x80) '(#xe0 #x9f #xbf)
              ;; ED A0..BF surrogates
              '(#xed #xa0 #x80) '(#xed #xaf #xbf) '(#xed #xbf #xbf)
              ;; F0 80..8F overlong 4-byte
              '(#xf0 #x80 #x80 #x80) '(#xf0 #x8f #xbf #xbf)
              ;; F4 90..BF too large
              '(#xf4 #x90 #x80 #x80) '(#xf4 #xbf #xbf #xbf)
              ;; F5..FF invalid lead bytes
              '(#xf5 #x80 #x80 #x80) '(#xf8 #x80 #x80 #x80) '(#xfe) '(#xff)
              ;; Lone continuations
              '(#x80) '(#x8f) '(#xbf)
              ;; Extra continuation after valid 2/3/4-byte chars
              '(#xc2 #xa9 #x80) '(#xe2 #x82 #xac #x80) '(#xf0 #x9f #x98 #x80 #x80)
              ;; Truncated 2/3/4-byte sequences at EOF
              '(#xc2) '(#xe2) '(#xe2 #x82) '(#xf0) '(#xf0 #x9f) '(#xf0 #x9f #x98)
              ;; Truncated 2/3/4-byte sequences before ASCII
              '(#xc2 #x41) '(#xe2 #x41) '(#xe2 #x82 #x41)
              '(#xf0 #x41) '(#xf0 #x9f #x41) '(#xf0 #x9f #x98 #x41)
              ;; Invalid continuation byte in 2/3/4-byte sequences
              '(#xc2 #xc2 #xa9) '(#xe2 #xc2 #xa9) '(#xe2 #x82 #xc2 #xa9)
              '(#xf0 #x9f #xc2 #xa9) '(#xf0 #x9f #x98 #xc2 #xa9)))
           (offsets '(0 1 2 3 4 30 31 32 33 34 35 61 62 63 64 65 66 67
                      125 126 127 128 129 130 131))
           (tail (make-list 70 :initial-element (char-code #\a))))
      ;; All valid boundary code points alone and straddling block offsets
      (dolist (seq valid-seqs)
        (check-bytes (list 'valid-alone seq) seq)
        (dolist (off offsets)
          (check-bytes (list 'valid-at off seq)
                       (append (make-list off :initial-element (char-code #\x))
                               seq tail))))
      ;; Long mixed valid stream (covers Phase 1 ASCII skip + Phase 2 multi-block + rewind)
      (let ((stream '()))
        (dotimes (k 80)
          (setf stream (append stream (nth (mod k (length valid-seqs)) valid-seqs)
                               (if (zerop (mod k 3)) '(#x41 #x42) '()))))
        (check-bytes 'valid-mixed stream)
        (dolist (start '(0 1 2 3))
          (check-bytes (list 'valid-mixed-start start)
                       (append (make-list start :initial-element (char-code #\z)) stream)
                       start)))
      ;; Every invalid sequence alone, at EOF, before ASCII, and straddling offsets
      (dolist (bad invalid-seqs)
        (check-bytes (list 'bad-alone bad) bad)
        (dolist (off offsets)
          (let ((prefix (make-list off :initial-element (char-code #\a))))
            (check-bytes (list 'bad-eof off bad) (append prefix bad))
            (check-bytes (list 'bad-ascii off bad) (append prefix bad tail)))))
      ;; Open lead byte at byte 63 followed by pure-ASCII block 64..127
      (dolist (lead '(#xc2 #xe2 #xf0 #xf4 #xc0 #xf5))
        (let ((bytes (make-list 160 :initial-element (char-code #\a))))
          (setf (nth 63 bytes) lead)
          (check-bytes (list 'open-lead-63 lead) bytes)
          (setf (nth 31 bytes) lead)
          (check-bytes (list 'open-lead-31 lead) bytes)))
      ;; Open valid 2/3-byte lead straddling byte 63 into ASCII at 64..127
      (let ((b2 (make-list 160 :initial-element (char-code #\a))))
        (setf (nth 63 b2) #xc2 (nth 64 b2) #xa9)
        (check-bytes 'straddle-2b-63-valid b2))
      (let ((b3 (make-list 160 :initial-element (char-code #\a))))
        (setf (nth 62 b3) #xe2 (nth 63 b3) #x82 (nth 64 b3) #xac)
        (check-bytes 'straddle-3b-62-valid b3))
      (let ((b3-bad (make-list 160 :initial-element (char-code #\a))))
        (setf (nth 62 b3-bad) #xe2 (nth 63 b3-bad) #x82)
        (check-bytes 'straddle-3b-62-trunc b3-bad))
      (let ((b4 (make-list 160 :initial-element (char-code #\a))))
        (setf (nth 61 b4) #xf0 (nth 62 b4) #x9f (nth 63 b4) #x98 (nth 64 b4) #x80)
        (check-bytes 'straddle-4b-61-valid b4))
      (let ((b4-bad (make-list 160 :initial-element (char-code #\a))))
        (setf (nth 61 b4-bad) #xf0 (nth 62 b4-bad) #x9f (nth 63 b4-bad) #x98)
        (check-bytes 'straddle-4b-61-trunc b4-bad))
      ;; Dense high-byte prefix starting at start=0 on a page-aligned mmap'd buffer
      (let* ((psize 4096)
             (ptr (sb-alien:alien-funcall
                   (sb-alien:extern-alien "mmap"
                                          (function sb-sys:system-area-pointer
                                                    sb-sys:system-area-pointer
                                                    sb-alien:unsigned-long
                                                    sb-alien:int sb-alien:int
                                                    sb-alien:int sb-alien:long))
                   (sb-sys:int-sap 0) psize 3 #x22 -1 0)))
        (unwind-protect
             (progn
               ;; Fill with valid 2-byte UTF-8 (é = #xC3 #xA9) from offset 0
               (loop for p from 0 below psize by 2
                     do (setf (sb-sys:sap-ref-8 ptr p) #xc3
                              (sb-sys:sap-ref-8 ptr (1+ p)) #xa9))
               (dolist (len '(0 1 2 3 4 31 32 33 63 64 65 128 4096))
                 (let ((want (with-tier :scalar (utf8-valid-end ptr 0 len))))
                   (dolist (tier tiers)
                     (check (list 'mmap-valid tier len)
                            (with-tier tier (utf8-valid-end ptr 0 len)) want))))
               ;; Inject an invalid byte at start=0 and start=2 and start=64
               (dolist (bad-pos '(0 2 32 64 128 4094))
                 (let ((saved (sb-sys:sap-ref-8 ptr bad-pos)))
                   (setf (sb-sys:sap-ref-8 ptr bad-pos) #xff)
                   (let ((want (with-tier :scalar (utf8-valid-end ptr 0 psize))))
                     (dolist (tier tiers)
                       (check (list 'mmap-bad tier bad-pos)
                              (with-tier tier (utf8-valid-end ptr 0 psize)) want)))
                   (setf (sb-sys:sap-ref-8 ptr bad-pos) saved))))
          (sb-alien:alien-funcall
           (sb-alien:extern-alien "munmap"
                                  (function sb-alien:int
                                            sb-sys:system-area-pointer
                                            sb-alien:unsigned-long))
           ptr psize))))))

(defun check-lead-byte (tiers)
  ;; Arbitrary lead-min (17, 20, 63, 64, 65, 130) across chunk boundaries (63/64,
  ;; 127/128, tail) and arbitrary :pos-lut sets ([aeiou], [0-9a-fA-F_], [.,;:!?]).
  (flet ((check-pat (pat fill-ch run-ch target-ch lead-min positions)
           (let* ((re (compile-regexp pat :dialect :ere :utf8 t))
                  (pf (re-prefilter re)))
             (check (list 'lead-pf-kind pat) (and pf (cons-re::pf-kind pf)) :lead-cs-literal)
             (dolist (pos positions)
               (let* ((len (+ pos 40))
                      (exact-buf (make-array len :element-type '(unsigned-byte 8)
                                                 :initial-element (char-code fill-ch)))
                      (short-buf (make-array len :element-type '(unsigned-byte 8)
                                                 :initial-element (char-code fill-ch))))
                 ;; Exact hit: run of lead-min ending at pos, target-ch at pos
                 (loop for k from (- pos lead-min) below pos
                       do (setf (aref exact-buf k) (char-code run-ch)))
                 (setf (aref exact-buf pos) (char-code target-ch))
                 ;; Near-miss: run of lead-min - 1 ending at pos, target-ch at pos
                 (loop for k from (- pos (1- lead-min)) below pos
                       do (setf (aref short-buf k) (char-code run-ch)))
                 (setf (aref short-buf pos) (char-code target-ch))
                 (dolist (pair (list (cons 'hit exact-buf) (cons 'miss short-buf)))
                   (let ((buf (cdr pair))
                         (tag (car pair)))
                     (sb-sys:with-pinned-objects (buf)
                       (let* ((sap (sb-sys:vector-sap buf))
                              (want (with-tier :scalar
                                      (cons-re::simd-find-lead-byte-sap-forward
                                       sap lead-min len (char-code target-ch) nil lead-min pf))))
                         (check (list 'lead-exact pat tag pos)
                                want (if (eq tag 'hit) pos -1))
                         (dolist (tier tiers)
                           (check (list 'lead-tier pat tier tag pos)
                                  (with-tier tier
                                    (cons-re::simd-find-lead-byte-sap-forward
                                     sap lead-min len (char-code target-ch) nil lead-min pf))
                                  want)))))))))))
    (dolist (k '(17 20 63 64 65 130))
      (let ((positions (list k (+ k 1) (+ k 31) (+ k 32) (+ k 63) (+ k 64)
                             (+ k 65) (+ k 127) (+ k 128))))
        (check-pat (format nil "[a-z]{~D}:" k) #\0 #\a #\: k positions)))
    ;; :pos-lut sets (arbitrary scattered charsets) with lead-min = 1, 5, 20, 70
    (dolist (spec '(("[aeiou]" #\x #\e #\:)
                    ("[0-9a-fA-F_]" #\z #\f #\:)
                    ("[.,;:!?]" #\a #\; #\X)))
      (destructuring-bind (cs fill-ch run-ch target-ch) spec
        (dolist (k '(1 5 20 70))
          (check-pat (if (= k 1)
                         (format nil "~A{1,2}~C" cs target-ch)
                         (format nil "~A{~D}~C" cs k target-ch))
                     fill-ch run-ch target-ch k
                     (list k (+ k 7) (+ k 32) (+ k 63) (+ k 64))))))))

(defun check-tier-detection ()
  (check 'default-tier-is-member (not (null (member (detect-simd-tier) (compiled-tiers)))) t)
  (let ((saved *simd-tier*))
    (unwind-protect
         (progn
           (cons-re::%reset-simd-tier)
           (check 'reset-clears-cache *simd-tier* nil))
      (setf *simd-tier* saved))))

(let ((*random-state* (sb-ext:seed-random-state 42))
      (tiers (remove :scalar (compiled-tiers))))
  (format t "Testing tiers ~s against :scalar~%" tiers)
  (check-tier-detection)
  (check-find-kernels tiers)
  (check-replace-and-translit tiers)
  (check-charset-and-utf8-runs tiers)
  (check-teddy-and-set tiers)
  (check-utf8-valid tiers)
  (check-lead-byte tiers)
  (format t "~d checks, ~d wrong~%" *checks* *wrong*)
  (sb-ext:exit :code (if (zerop *wrong*) 0 1)))
