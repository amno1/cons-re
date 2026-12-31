;;; packages.cl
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

;;; Code:

(in-package #:cl-user)

;; Stock SBCL has the SB-SIMD-AVX512BW package but not its mask operations,
;; so test for a mask symbol, not for the package.
(eval-when (:compile-toplevel :load-toplevel :execute)
  (when (and (find-package "SB-SIMD-AVX512BW")
             (find-symbol "M8.64-VALUE" "SB-SIMD-AVX512BW")
             (find-symbol "U8.64-MASK=" "SB-SIMD-AVX512BW"))
    (pushnew :cons-re-avx512bw *features*)))

(defpackage #:cons-re
  (:use #:cl)
  (:import-from #:character-classes
   #:alphabetic-char-p
   #:alphanumeric-char-p
   #:ascii-char-p
   #:blank-char-p
   #:control-char-p
   #:decimal-digit-char-p
   #:hex-digit-char-p
   #:lowercase-char-p
   #:printing-char-p
   #:punctuation-char-p
   #:uppercase-char-p
   #:visible-char-p
   #:whitespace-char-p
   #:word-char-p)
  (:local-nicknames
   #+#.(cl:if (cl:find-package "SB-SIMD-AVX2") '(and) '(or))
   (#:avx2 #:sb-simd-avx2)
   #+cons-re-avx512bw
   (#:avx512bw #:sb-simd-avx512bw))
  (:export
   #:%broadcast-8
   #:%broadcast-8/tier
   #:%call-regex-jit
   #:%next-start
   #:make-ending-dfa
   #:string-set
   #:make-regexp-string-set
   #:make-string-set
   #:string-set-search
   #:string-set-match
   #:string-set-next
   #:line-end-search
   #:%and-8/tier
   #:%cr-match-mask
   #:%cr-match-mask/tier
   #:%cr-scalar-match-p
   #:%load-8
   #:%load-8/tier
   #:%lut-mask
   #:%lut-mask/tier
   #:%mask-8=
   #:%mask-8=/tier
   #:%mask-range-8/tier
   #:%match-in-sap-raw
   #:%match-sap
   #:%nonascii-mask-8
   #:%nonascii-mask-8/tier
   #:%or-8/tier
   #:%regex-jit-enabled-p
   #:%swar-add-u8
   #:%swar-msb-to-full-mask
   #:%swar-utf8-syntax-ascii-mask
   #:%tier-fn-name
   #:*simd-tier*
   #:compiled-tiers
   #:define-tiered-dispatch
   #:detect-simd-tier
   #:simd-tier
   #:tier-all-lanes-mask
   #:tier-lane-shift
   #:tier-mask-bits
   #:tier-shuffle-p
   #:tier-width
   #:+re-anychar+
   #:+re-exactn+
   #:+re-max-regnum+
   #:+re-skip-anychar+
   #:+re-skip-charset+
   #:+re-succeed+
   #:build-charset-run
   #:build-eol-suffix
   #:cached-compile-regexp
   #:charset-run
   #:code-to-utf8-bytes
   #:codes-to-utf8-vector
   #:compile-regexp
   #:compiled-regexp
   #:cr-ascii-hi
   #:cr-ascii-lo
   #:cr-b0
   #:cr-b1
   #:cr-delim
   #:cr-kind
   #:cr-lo0
   #:cr-lo1
   #:cr-lut-wide
   #:cr-span0
   #:cr-span1
   #:cr-swar-syntax
   #:cr-utf8-syntax
   #:cr-class-mask
   #:charset-in-classes-p
   #:cs-hi
   #:cs-lo
   #:disassemble-regexp
   #:emit
   #:eol-suffix
   #:es-case-fold
   #:es-cs-hi
   #:es-cs-lo
   #:es-delim
   #:es-has-prefix
   #:es-lit
   #:es-min-prefix
   #:fixnum-vector
   #:invalid-regexp
   #:invalid-regexp-message
   #:literal-at-sap
   #:make-regexp-registers
   #:match-sap
   #:word-code-p
   #:space-code-p
   #:sap-prev-codepoint
   #:match-ub8
   #:pf-kind
   #:pf-rare-a
   #:pf-rare-b
   #:prefilter-candidate-sap
   #:rarest-two
   #:required-string-position
   #:required-string-p
   #:line-dfa
   #:make-line-dfa
   #:fork-line-dfa
   #:dfa-search
   #:dfa-certain-p
   #:glushkov-nfa
   #:make-glushkov-nfa
   #:glushkov-preferred-p
   #:glushkov-search
   #:suffix-check
   #:make-suffix-check
   #:fork-suffix-check
   #:suffix-may-match-p
   #:regexp-repeats-p
   #:regexp-every-line-p
   #:regexp-empty-line-p
   #:plain-string-p
   #:re-can-be-null
   #:re-case-fold
   #:re-consts
   #:re-group-count
   #:re-jit-pf-sap
   #:re-jit-pf-skip
   #:re-jit-sap
   #:re-line-delim
   #:re-multiline
   #:re-pattern
   #:re-ops
   #:re-prefilter
   #:re-utf8
   #:re-word-op
   #:re-word-operand
   #:regex-simd-width
   #:search-sap
   #:search-ub8
   #:simd-count-u8-sap
   #:simd-count-u8-ub8
   #:simd-find-bytes2-u8-sap-backward
   #:simd-find-bytes4-u8-sap-forward
   #:simd-find-bytes2-u8-sap-forward
   #:simd-find-charset-run-end-sap
   #:simd-find-charset-run-start-sap
   #:simd-find-utf8-run-end-sap
   #:simd-find-utf8-run-start-sap
   #:simd-find-literal-sap-forward
   #:simd-find-pf-literal-sap-forward
   #:simd-find-nth-u8-sap-forward
   #:simd-find-all-u8-sap
   #:simd-find-u8-sap-backward
   #:simd-find-u8-sap-forward
   #:simd-count-empty-lines-sap
   #:make-line-counter
   #:simd-find-u8-ub8-forward
   #:simd-replace-u8-sap
   #:simd-swap-u8-sap
   #:simd-translit-range-sap
   #:u32-vector
   #:ub8-vector
   #:utf8-cont-p
   #:utf8-decode-sap
   #:utf8-valid-end
   #:utf8-valid-sap-p))

;;; packages.cl ends here
