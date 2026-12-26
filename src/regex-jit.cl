;;; regex-jit.cl --- x86-64 native code emitter & direct-call VOP for regexps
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

;;; This turns the instructions of a regexp into x86-64 machine code, so that
;;; a match runs without the VM in regex-vm.cl.  The code is meant to give the
;;; same answers as the VM, and where it cannot, it hands the match over to
;;; the VM instead.
;;;
;;; A regexp gets code only if every one of its instructions is something we
;;; can emit, and it is not a POSIX search, which has to try every choice for
;;; the longest match.  There are two kinds of code.  If the regexp never has
;;; to go back, the code is a straight run of tests, and the first test that
;;; fails ends the match.  If it does, the code backtracks like the VM, and
;;; keeps its choices on the machine stack.
;;;
;;; The code is a function that follows the System V calling convention, and
;;; is called through a VOP, which is why it needs no foreign call.  It
;;; keeps these in registers:
;;;
;;;   rdi  the address of the text        rsi  the position, which moves
;;;   rdx  BEG                            rcx  END
;;;   r8   STOP                           r9   the registers of the groups
;;;
;;; rax gets the result.  It is where the match ends, or -1 for no match, or
;;; -(p + 3), see %MATCH-IN-SAP-RAW, or -2, which means "I could not tell,
;;; ask the VM".  The code gives that up when the machine stack for choices
;;; is full, when too many choices have failed, and when a byte above 127
;;; turns up in UTF-8 text where the code would have to tell whether it is
;;; a character.
;;;
;;; The code is written into a buffer, with the jumps left for later, and
;;; put into memory that can be run when it is done.

;;; Code:

(in-package :cons-re)

(declaim (optimize (speed 3) (safety 1)))

#+x86-64
(eval-when (:compile-toplevel :load-toplevel :execute)
  (sb-c:defknown %call-regex-jit
      (sb-sys:system-area-pointer sb-sys:system-area-pointer
       fixnum fixnum fixnum fixnum
       sb-sys:system-area-pointer)
      fixnum
      (sb-c:always-translatable)
    :overwrite-fndb-silently t)

  (sb-c:define-vop (%call-regex-jit)
    (:translate %call-regex-jit)
    (:policy :fast-safe)
    (:args (code  :scs (sb-vm::sap-reg))
           (sap   :scs (sb-vm::sap-reg))
           (start :scs (sb-vm::signed-reg))
           (beg   :scs (sb-vm::signed-reg))
           (end   :scs (sb-vm::signed-reg))
           (stop  :scs (sb-vm::signed-reg))
           (regs  :scs (sb-vm::sap-reg)))
    (:arg-types sb-vm::system-area-pointer sb-vm::system-area-pointer
                sb-vm::signed-num sb-vm::signed-num sb-vm::signed-num sb-vm::signed-num
                sb-vm::system-area-pointer)
    (:temporary (:sc sb-vm::signed-reg   :offset sb-vm::rax-offset :from :eval :to (:result 0) :target res) rax)
    (:temporary (:sc sb-vm::sap-reg      :offset sb-vm::rdi-offset :from :eval :to :result) rdi)
    (:temporary (:sc sb-vm::signed-reg   :offset sb-vm::rsi-offset :from :eval :to :result) rsi)
    (:temporary (:sc sb-vm::signed-reg   :offset sb-vm::rdx-offset :from :eval :to :result) rdx)
    (:temporary (:sc sb-vm::signed-reg   :offset sb-vm::rcx-offset :from :eval :to :result) rcx)
    (:temporary (:sc sb-vm::signed-reg   :offset sb-vm::r8-offset  :from :eval :to :result) r8)
    (:temporary (:sc sb-vm::sap-reg      :offset sb-vm::r9-offset  :from :eval :to :result) r9)
    (:temporary (:sc sb-vm::unsigned-reg :offset sb-vm::r10-offset :from :eval :to :result) r10)
    (:temporary (:sc sb-vm::unsigned-reg :offset sb-vm::r11-offset :from :eval :to :result) r11)
    ;; the skip to one byte uses these
    (:temporary (:sc sb-vm::double-reg :offset 0 :from :eval :to :result) xmm0)
    (:temporary (:sc sb-vm::double-reg :offset 1 :from :eval :to :result) xmm1)
    (:ignore r10 r11 xmm0 xmm1)
    (:results (res :scs (sb-vm::signed-reg)))
    (:result-types sb-vm::signed-num)
    (:generator 10
      ;; Push all 7 register args before loading SysV GPRs so any overlap is safe.
      (sb-assem:inst push code)
      (sb-assem:inst push regs)
      (sb-assem:inst push stop)
      (sb-assem:inst push end)
      (sb-assem:inst push beg)
      (sb-assem:inst push start)
      (sb-assem:inst push sap)
      (sb-assem:inst pop rdi)
      (sb-assem:inst pop rsi)
      (sb-assem:inst pop rdx)
      (sb-assem:inst pop rcx)
      (sb-assem:inst pop r8)
      (sb-assem:inst pop r9)
      (sb-assem:inst pop rax)
      (sb-assem:inst call rax)
      (unless (sb-c:location= res rax)
        (sb-assem:inst mov res rax)))))

#+x86-64
(progn
  (defun %call-regex-jit (code sap start beg end stop regs)
    (declare (type sb-sys:system-area-pointer code sap regs)
             (type fixnum start beg end stop)
             (optimize (speed 3) (safety 0)))
    (%call-regex-jit code sap start beg end stop regs))

  (locally (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
    (sb-alien:define-alien-routine ("mprotect" %mprotect) sb-alien:int
      (addr sb-sys:system-area-pointer)
      (len sb-alien:unsigned-long)
      (prot sb-alien:int)))

  (defconstant +prot-read+ 1)
  (defconstant +prot-write+ 2)
  (defconstant +prot-exec+ 4)
  (defconstant +map-private+ 2)
  (defconstant +map-anonymous+ #x20)

  (locally (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
    (sb-alien:define-alien-routine ("mmap" %mmap) sb-sys:system-area-pointer
      (addr sb-sys:system-area-pointer)
      (len sb-alien:unsigned-long)
      (prot sb-alien:int)
      (flags sb-alien:int)
      (fd sb-alien:int)
      (offset sb-alien:long))
    (sb-alien:define-alien-routine ("munmap" %munmap) sb-alien:int
      (addr sb-sys:system-area-pointer)
      (len sb-alien:unsigned-long)))

  (defconstant +jit-bt-stack-bytes+ 8192
    "The most bytes of machine stack that the code uses for its choices.  A
choice takes 24, so that is about 341 of them.")

  (defvar *regex-jit-enabled* t
    "When nil, no regexp gets machine code.  The environment variable
CONS_RE_NO_JIT does the same when it is set.")

  (defun %regex-jit-enabled-p ()
    "True if machine code may be made."
    (and *regex-jit-enabled*
         (let ((v (sb-ext:posix-getenv "CONS_RE_NO_JIT")))
           (not (and v (plusp (length v)))))))

  (defun %make-static-ascii-charset (pred negated)
    "Return a set of the ASCII characters for which PRED is true, or of the
others if NEGATED."
    (declare (type function pred))
    (let ((set (make-ascii-set)))
      (dotimes (c 128)
        (when (funcall pred c)
          (ascii-set-add set c)))
      (make-re-charset :lo (ascii-set-lo set) :hi (ascii-set-hi set)
                       :negated negated)))

  (defparameter *jit-ascii-word-cs*
    (%make-static-ascii-charset (lambda (c) (word-code-p c nil)) nil))
  (defparameter *jit-ascii-notword-cs*
    (%make-static-ascii-charset (lambda (c) (word-code-p c nil)) t))
  (defparameter *jit-ascii-space-cs*
    (%make-static-ascii-charset (lambda (c) (space-code-p c nil)) nil))
  (defparameter *jit-ascii-notspace-cs*
    (%make-static-ascii-charset (lambda (c) (space-code-p c nil)) t))

  ;; The code is written to a buffer.  A jump to a label that has no position
  ;; yet leaves four bytes to fill in, and a note of where they are and which
  ;; label they are for.  When the code is done, XB-PATCH fills them in with
  ;; the distance to the label.  A label is the number of an instruction in
  ;; the regexp, or a symbol made for one place in the code, or :FAIL or
  ;; :OVERFLOW.
  (defstruct (x64-buf (:conc-name xb-) (:copier nil))
    (bytes (make-array 256 :element-type '(unsigned-byte 8)
                           :adjustable t :fill-pointer 0)
     :type growable-u8-vector)
    (fixups nil :type list))            ; (patch-offset . label-key)

  (declaim (inline xb-pos xb-u8 xb-u32 xb-u64))
  (defun xb-pos (xb)
    "Return where in the code the next byte goes."
    (fill-pointer (xb-bytes xb)))

  (defun xb-u8 (xb b)
    "Add the low byte of B to the code."
    (declare (type x64-buf xb)
             (type (signed-byte 64) b))
    (vector-push-extend (logand b #xff) (xb-bytes xb)))

  (defun xb-bytes* (xb &rest bs)
    (dolist (b bs) (xb-u8 xb b)))

  (defun xb-u32 (xb v)
    "Add V to the code as four bytes, the low one first."
    (declare (type x64-buf xb)
             (type (signed-byte 64) v))
    (xb-u8 xb v)
    (xb-u8 xb (ash v -8))
    (xb-u8 xb (ash v -16))
    (xb-u8 xb (ash v -24)))

  (defun xb-u64 (xb v)
    "Add V to the code as eight bytes, the low one first."
    (declare (type x64-buf xb)
             (type (unsigned-byte 64) v))
    (xb-u32 xb (ldb (byte 32 0) v))
    (xb-u32 xb (ldb (byte 32 32) v)))

  (defun xb-jcc32 (xb op2 label)
    "Emit 0F OP2 rel32 conditional jump to LABEL."
    (xb-u8 xb #x0f)
    (xb-u8 xb op2)
    (push (cons (xb-pos xb) label) (xb-fixups xb))
    (xb-u32 xb 0))

  (defun xb-jmp32 (xb label)
    "Emit a jump to LABEL."
    (xb-u8 xb #xe9)
    (push (cons (xb-pos xb) label) (xb-fixups xb))
    (xb-u32 xb 0))

  (defun xb-lea-r10-rip (xb label)
    "Emit: lea r10, [rip + rel32(LABEL)]."
    (xb-bytes* xb #x4c #x8d #x15)
    (push (cons (xb-pos xb) label) (xb-fixups xb))
    (xb-u32 xb 0))

  (defun xb-lea-rax-rip (xb label)
    "Emit: lea rax, [rip + rel32(LABEL)]."
    (xb-bytes* xb #x48 #x8d #x05)
    (push (cons (xb-pos xb) label) (xb-fixups xb))
    (xb-u32 xb 0))

  (defun xb-patch (xb label-table)
    "Fill in the distance to its label in each jump that was left open.
LABEL-TABLE says where each label is."
    (declare (type x64-buf xb)
             (type hash-table label-table))
    (let ((buf (xb-bytes xb)))
      (dolist (fx (xb-fixups xb))
        (let* ((at (car fx))
               (target (or (gethash (cdr fx) label-table)
                           (error "Unresolved JIT label: ~S" (cdr fx))))
               (rel (- target (+ at 4))))
          (declare (type (unsigned-byte 32) at target)
                   (type (signed-byte 40) rel))
          (setf (aref buf at)       (logand rel #xff)
                (aref buf (+ at 1)) (logand (ash rel -8) #xff)
                (aref buf (+ at 2)) (logand (ash rel -16) #xff)
                (aref buf (+ at 3)) (logand (ash rel -24) #xff))))))

  ;;; Emitters for the instructions.  They use the registers named in the
  ;;; header, and rax, r10 and r11 for what they need on the way.  Comments
  ;;; in the code say what the machine instructions are.

  (defun emit-check-avail (xb need fail-label)
    "Emit a jump to FAIL-LABEL if there are fewer than NEED bytes before STOP."
    (declare (type x64-buf xb)
             (type (unsigned-byte 24) need))
    (cond
      ((= need 1)
       ;; cmp rsi, r8 ; jae fail
       (xb-bytes* xb #x4c #x39 #xc6)
       (xb-jcc32 xb #x83 fail-label))
      (t
       ;; lea r10, [rsi + need] ; cmp r10, r8 ; ja fail
       (xb-bytes* xb #x4c #x8d #x96)
       (xb-u32 xb need)
       (xb-bytes* xb #x4d #x39 #xc2)
       (xb-jcc32 xb #x87 fail-label))))

  (defun emit-memory-operand (xb reg offset)
    "Emit the operand that names the byte at [rdi + rsi + OFFSET].  REG is the
register field of the instruction, or its opcode extension."
    (declare (type x64-buf xb)
             (type (integer 0 7) reg)
             (type fixnum offset))
    (cond ((zerop offset)
           (xb-bytes* xb (logior (ash reg 3) #x04) #x37))
          (t
           (xb-bytes* xb (logior #x80 (ash reg 3) #x04) #x37)
           (xb-u32 xb offset))))

  (defun emit-compare-bytes (xb offset size value fail-label)
    "Emit a jump to FAIL-LABEL unless the SIZE bytes at the position plus OFFSET
are VALUE.  SIZE is 1 or 4."
    (declare (type x64-buf xb)
             (type fixnum offset)
             (type (member 1 4) size))
    ;; cmp byte [rdi + rsi + offset], value  or  cmp dword [...], value
    (xb-u8 xb (if (= size 1) #x80 #x81))
    (emit-memory-operand xb 7 offset)
    (if (= size 1)
        (xb-u8 xb value)
        (xb-u32 xb value))
    ;; jne fail
    (xb-jcc32 xb #x85 fail-label))

  (defun emit-compare-lower-case (xb offset byte fail-label)
    "Emit a jump to FAIL-LABEL unless the byte at the position plus OFFSET is
the lower case letter BYTE or its upper case."
    (declare (type x64-buf xb)
             (type fixnum offset))
    ;; movzx eax, byte [rdi + rsi + offset] ; or al, 32 ; cmp al, byte
    (xb-bytes* xb #x0f #xb6)
    (emit-memory-operand xb 0 offset)
    (xb-bytes* xb #x0c #x20 #x3c byte)
    ;; jne fail
    (xb-jcc32 xb #x85 fail-label))

  (defun emit-advance (xb count)
    "Emit the move of the position on by COUNT bytes."
    (declare (type x64-buf xb)
             (type fixnum count))
    (cond ((= count 1)
           ;; inc rsi
           (xb-bytes* xb #x48 #xff #xc6))
          ((< count 128)
           ;; add rsi, count
           (xb-bytes* xb #x48 #x83 #xc6 count))
          (t
           (xb-bytes* xb #x48 #x81 #xc6)
           (xb-u32 xb count))))

  (defun %dword-at (lit offset)
    "Return the four bytes of LIT from OFFSET as one number, the first lowest."
    (declare (type ub8-vector lit)
             (type fixnum offset))
    (loop with value of-type (unsigned-byte 32) = 0
          for i from 3 downto 0
          do (setf value (logior (ash value 8) (aref lit (+ offset i))))
          finally (return value)))

  (defun emit-exactn (xb lit case-fold fail-label)
    "Emit the test for the string LIT at the position, then move on past it.
Jump to FAIL-LABEL if it is not there.  Four bytes are compared at a time,
then one.  Ignoring case, a letter is made lower case first, so LIT must
already be lower case, and then the bytes are compared one at a time."
    (declare (type x64-buf xb)
             (type ub8-vector lit))
    (let* ((length (length lit))
           ;; where the bytes to compare one at a time begin
           (single (if case-fold 0 (* 4 (floor length 4)))))
      (unless (zerop length)
        (emit-check-avail xb length fail-label)
        (loop for offset from 0 below single by 4
              do (emit-compare-bytes xb offset 4 (%dword-at lit offset)
                                     fail-label))
        (loop for offset from single below length
              for byte = (aref lit offset)
              do (if (and case-fold (<= 97 byte 122))
                     (emit-compare-lower-case xb offset byte fail-label)
                     (emit-compare-bytes xb offset 1 byte fail-label)))
        (emit-advance xb length))))

  (defun emit-skip-to-byte (xb byte labels)
    "Move RSI to the first BYTE at or after it, or to R8, sixteen at a time.

Sixteen bytes are read past R8 too, where they stay in the page."
    (declare (type x64-buf xb)
             (type (unsigned-byte 8) byte)
             (type hash-table labels))
    (let ((top (gensym "SB"))
          (found (gensym "SBF"))
          (single (gensym "SBS"))
          (done (gensym "SBD")))
      ;; mov eax, byte * #x01010101 ; movd xmm0, eax ; pshufd xmm0, xmm0, 0
      (xb-u8 xb #xb8)
      (xb-u32 xb (* byte #x01010101))
      (xb-bytes* xb #x66 #x0f #x6e #xc0 #x66 #x0f #x70 #xc0 #x00)
      (setf (gethash top labels) (xb-pos xb))
      ;; cmp rsi, r8 ; jae done
      (xb-bytes* xb #x4c #x39 #xc6)
      (xb-jcc32 xb #x83 done)
      ;; mov eax, edi ; add eax, esi ; and eax, #xfff ; cmp eax, #xff0
      (xb-bytes* xb #x89 #xf8 #x01 #xf0 #x25 #xff #x0f #x00 #x00
                 #x3d #xf0 #x0f #x00 #x00)
      (xb-jcc32 xb #x87 single)
      ;; movdqu xmm1, [rdi+rsi] ; pcmpeqb xmm1, xmm0 ; pmovmskb eax, xmm1
      (xb-bytes* xb #xf3 #x0f #x6f #x0c #x37 #x66 #x0f #x74 #xc8
                 #x66 #x0f #xd7 #xc1)
      ;; test eax, eax ; jnz found ; add rsi, 16
      (xb-bytes* xb #x85 #xc0)
      (xb-jcc32 xb #x85 found)
      (xb-bytes* xb #x48 #x83 #xc6 #x10)
      (xb-jmp32 xb top)
      ;; bsf eax, eax ; add rsi, rax
      (setf (gethash found labels) (xb-pos xb))
      (xb-bytes* xb #x0f #xbc #xc0 #x48 #x01 #xc6)
      (xb-jmp32 xb done)
      ;; at the end of a page: cmp byte [rdi+rsi], byte ; je done ; inc rsi
      (setf (gethash single labels) (xb-pos xb))
      (xb-bytes* xb #x80 #x3c #x37 byte)
      (xb-jcc32 xb #x84 done)
      (xb-bytes* xb #x48 #xff #xc6)
      (xb-jmp32 xb top)
      ;; cmp rsi, r8 ; cmova rsi, r8
      (setf (gethash done labels) (xb-pos xb))
      (xb-bytes* xb #x4c #x39 #xc6 #x49 #x0f #x47 #xf0)))

  (defun emit-ascii-guard (xb labels)
    "Leave the match to the interpreter if a byte above 127 is in the bytes
from R10 to RSI, as which of them are UTF-8 is not decided here.  Eight bytes
at a time."
    (declare (type x64-buf xb)
             (type hash-table labels))
    (let ((top (gensym "AG"))
          (tail (gensym "AGT"))
          (done (gensym "AGD")))
      ;; mov r11, #x8080808080808080
      (xb-bytes* xb #x49 #xbb)
      (xb-u64 xb #x8080808080808080)
      (setf (gethash top labels) (xb-pos xb))
      ;; lea rax, [r10+8] ; cmp rax, rsi ; ja tail
      (xb-bytes* xb #x49 #x8d #x42 #x08 #x48 #x39 #xf0)
      (xb-jcc32 xb #x87 tail)
      ;; test [rdi+r10], r11 ; jnz :overflow
      (xb-bytes* xb #x4e #x85 #x1c #x17)
      (xb-jcc32 xb #x85 :overflow)
      ;; mov r10, rax ; jmp top
      (xb-bytes* xb #x49 #x89 #xc2)
      (xb-jmp32 xb top)
      (setf (gethash tail labels) (xb-pos xb))
      ;; cmp r10, rsi ; jae done
      (xb-bytes* xb #x49 #x39 #xf2)
      (xb-jcc32 xb #x83 done)
      ;; cmp byte [rdi+r10], #x7f ; ja :overflow
      (xb-bytes* xb #x42 #x80 #x3c #x17 #x7f)
      (xb-jcc32 xb #x87 :overflow)
      ;; inc r10 ; jmp tail
      (xb-bytes* xb #x49 #xff #xc2)
      (xb-jmp32 xb tail)
      (setf (gethash done labels) (xb-pos xb))))

  (defun emit-word-test (xb back utf8 labels other)
    "Jump to OTHER unless the byte at the position, or before it if BACK, is
of a word.  Leave a character above 127 to the interpreter in UTF-8."
    (if back
        ;; movzx eax, byte [rdi+rsi-1]
        (xb-bytes* xb #x0f #xb6 #x44 #x37 #xff)
        ;; movzx eax, byte [rdi+rsi]
        (xb-bytes* xb #x0f #xb6 #x04 #x37))
    (when utf8
      ;; cmp eax, #x7f ; ja :overflow
      (xb-bytes* xb #x83 #xf8 #x7f)
      (xb-jcc32 xb #x87 :overflow))
    (emit-charset-test xb *jit-ascii-word-cs* nil labels other))

  (defun emit-word-boundary (xb utf8 labels yes no)
    "Jump to YES at a word boundary, else to NO."
    (let ((inside (gensym "WB"))
          (middle (gensym "WB"))
          (outside (gensym "WB")))
      ;; at BEG, a word must begin here
      (xb-bytes* xb #x48 #x39 #xd6)       ; cmp rsi, rdx
      (xb-jcc32 xb #x85 inside)
      (xb-bytes* xb #x4c #x39 #xc6)       ; cmp rsi, r8
      (xb-jcc32 xb #x83 no)
      (emit-word-test xb nil utf8 labels no)
      (xb-jmp32 xb yes)
      ;; at END, a word must end here
      (setf (gethash inside labels) (xb-pos xb))
      (xb-bytes* xb #x48 #x39 #xce)       ; cmp rsi, rcx
      (xb-jcc32 xb #x85 middle)
      (emit-word-test xb t utf8 labels no)
      (xb-jmp32 xb yes)
      ;; else one side only is of a word
      (setf (gethash middle labels) (xb-pos xb))
      (emit-word-test xb t utf8 labels outside)
      (emit-word-test xb nil utf8 labels yes)
      (xb-jmp32 xb no)
      (setf (gethash outside labels) (xb-pos xb))
      (emit-word-test xb nil utf8 labels no)
      (xb-jmp32 xb yes)))

  (defun emit-word-edge (xb op utf8 labels fail)
    "Emit the test of the opcode OP for a word boundary, start or end."
    (declare (type x64-buf xb)
             (type fixnum op)
             (type hash-table labels))
    (let ((ok (gensym "WE")))
      (cond ((= op +re-wordbound+)
             (emit-word-boundary xb utf8 labels ok fail))
            ((= op +re-notwordbound+)
             (emit-word-boundary xb utf8 labels fail ok))
            ((= op +re-wordbeg+)
             (xb-bytes* xb #x4c #x39 #xc6)  ; cmp rsi, r8
             (xb-jcc32 xb #x83 fail)
             (emit-word-test xb nil utf8 labels fail)
             (xb-bytes* xb #x48 #x39 #xd6)  ; cmp rsi, rdx
             (xb-jcc32 xb #x84 ok)
             (emit-word-test xb t utf8 labels ok)
             (xb-jmp32 xb fail))
            (t
             (xb-bytes* xb #x48 #x39 #xd6)  ; cmp rsi, rdx
             (xb-jcc32 xb #x84 fail)
             (emit-word-test xb t utf8 labels fail)
             (xb-bytes* xb #x48 #x39 #xce)  ; cmp rsi, rcx
             (xb-jcc32 xb #x84 ok)
             (emit-word-test xb nil utf8 labels ok)
             (xb-jmp32 xb fail)))
      (setf (gethash ok labels) (xb-pos xb))))

  (defun emit-backref (xb group labels fail)
    "Match again the bytes that GROUP holds, or jump to FAIL.  A group that has
not matched fails.  The registers hold positions as fixnums, so they are
shifted down first."
    (declare (type x64-buf xb)
             (type (unsigned-byte 24) group)
             (type hash-table labels))
    (let ((top (gensym "BR"))
          (done (gensym "BR")))
      ;; mov rax, [r9+first] ; mov r10, [r9+last] ; sar rax, 1 ; sar r10, 1
      (xb-bytes* xb #x49 #x8b #x81) (xb-u32 xb (* 16 group))
      (xb-bytes* xb #x4d #x8b #x91) (xb-u32 xb (+ (* 16 group) 8))
      (xb-bytes* xb #x48 #xd1 #xf8 #x49 #xd1 #xfa)
      ;; unset: test rax, rax ; js fail ; test r10, r10 ; js fail
      (xb-bytes* xb #x48 #x85 #xc0)
      (xb-jcc32 xb #x88 fail)
      (xb-bytes* xb #x4d #x85 #xd2)
      (xb-jcc32 xb #x88 fail)
      ;; sub r10, rax ; jle done
      (xb-bytes* xb #x49 #x29 #xc2)
      (xb-jcc32 xb #x8e done)
      ;; mov r11, rsi ; add r11, r10 ; cmp r11, r8 ; jg fail
      (xb-bytes* xb #x49 #x89 #xf3 #x4d #x01 #xd3 #x4d #x39 #xc3)
      (xb-jcc32 xb #x8f fail)
      (setf (gethash top labels) (xb-pos xb))
      ;; movzx r11d, byte [rdi+rax] ; cmp [rdi+rsi], r11b ; jne fail
      (xb-bytes* xb #x44 #x0f #xb6 #x1c #x07 #x44 #x38 #x1c #x37)
      (xb-jcc32 xb #x85 fail)
      ;; inc rax ; inc rsi ; dec r10 ; jnz top
      (xb-bytes* xb #x48 #xff #xc0 #x48 #xff #xc6 #x49 #xff #xca)
      (xb-jcc32 xb #x85 top)
      (setf (gethash done labels) (xb-pos xb))))

  (defun emit-compare-eax (xb value)
    "Emit the comparison of the byte in EAX with VALUE, for the jump after it."
    (declare (type x64-buf xb)
             (type (unsigned-byte 8) value))
    ;; cmp eax, value
    (xb-bytes* xb #x83 #xf8 value))

  (defun emit-range-test (xb low span fail-label)
    "Emit a jump to FAIL-LABEL unless the byte in EAX is in LOW to LOW + SPAN."
    (declare (type x64-buf xb)
             (type (unsigned-byte 7) low span))
    (when (plusp low)
      ;; sub eax, low
      (xb-bytes* xb #x83 #xe8 low))
    ;; cmp eax, span ; ja fail
    (emit-compare-eax xb span)
    (xb-jcc32 xb #x87 fail-label))

  (defun emit-bit-test (xb bits jump fail-label)
    "Emit a test of bit EAX of BITS, which is 64 bits, and a jump to FAIL-LABEL.
JUMP is the jump that is taken if the bit is clear, #x83, or if it is set,
#x82."
    (declare (type x64-buf xb)
             (type (unsigned-byte 64) bits)
             (type (unsigned-byte 8) jump))
    ;; mov r11, bits ; bt r11, rax
    (xb-bytes* xb #x49 #xbb)
    (xb-u64 xb bits)
    (xb-bytes* xb #x49 #x0f #xa3 #xc3)
    (xb-jcc32 xb jump fail-label))

  (defun emit-halves-test (xb lo64 hi64 jump fail-label done labels)
    "Emit the test of the byte in EAX, which is below 128, against a set in two
halves: the bytes from 0, LO64, and from 64, HI64.  JUMP is as for
EMIT-BIT-TEST.  The test of the right half ends by going to DONE, which the
caller puts where the code goes on."
    (declare (type x64-buf xb)
             (type (unsigned-byte 64) lo64)
             (type (unsigned-byte 64) hi64)
             (type hash-table labels))
    (let ((high (gensym "HI")))
      ;; cmp eax, 64 ; jae high
      (emit-compare-eax xb #x40)
      (xb-jcc32 xb #x83 high)
      (emit-bit-test xb lo64 jump fail-label)
      (xb-jmp32 xb done)
      (setf (gethash high labels) (xb-pos xb))
      (emit-bit-test xb hi64 jump fail-label)))

  (declaim (inline emit-positive-test emit-negated-test))
  (defun emit-positive-test (xb lo64 hi64 fail-label labels)
    "Emit the test that the byte in EAX is in the set of LO64 and HI64, which
is not negated.  Jump to FAIL-LABEL if it is not."
    (declare (type x64-buf xb)
             (type (unsigned-byte 64) lo64)
             (type (unsigned-byte 64) hi64)
             (type hash-table labels))
    ;; cmp eax, 127 ; ja fail
    (emit-compare-eax xb #x7f)
    (xb-jcc32 xb #x87 fail-label)
    (cond ((zerop hi64)
           ;; cmp eax, 64 ; jae fail
           (emit-compare-eax xb #x40)
           (xb-jcc32 xb #x83 fail-label)
           (emit-bit-test xb lo64 #x83 fail-label))
          ((zerop lo64)
           ;; cmp eax, 64 ; jb fail
           (emit-compare-eax xb #x40)
           (xb-jcc32 xb #x82 fail-label)
           (emit-bit-test xb hi64 #x83 fail-label))
          (t
           (let ((done (gensym "OK")))
             (emit-halves-test xb lo64 hi64 #x83 fail-label done labels)
             (setf (gethash done labels) (xb-pos xb))))))

  (defun emit-negated-test (xb lo64 hi64 fail-label labels)
    "Emit the test that the byte in EAX is not in the set of LO64 and HI64.  A
byte above 127 never is.  Jump to FAIL-LABEL if it is in the set."
    (declare (type x64-buf xb)
             (type (unsigned-byte 64) lo64)
             (type (unsigned-byte 64) hi64)
             (type hash-table labels))
    (let ((done (gensym "OK")))
      ;; cmp eax, 127 ; ja done
      (emit-compare-eax xb #x7f)
      (xb-jcc32 xb #x87 done)
      (emit-halves-test xb lo64 hi64 #x82 fail-label done labels)
      (setf (gethash done labels) (xb-pos xb))))

  (defun emit-charset-test (xb cs case-fold labels fail-label)
    "Test the byte in EAX against the ASCII set CS, and jump to FAIL-LABEL if it
is not in it.  A set that is one range takes a subtraction and a comparison.
Else the bit of the byte is looked up in the set, which is in two 64 bit
halves."
    (declare (type x64-buf xb)
             (type re-charset cs)
             (type hash-table labels))
    (let* ((bits (%fold-ascii-bits (cs-bits cs) case-fold))
           (lo64 (ascii-set-lo bits))
           (hi64 (ascii-set-hi bits))
           (negated (cs-negated cs)))
      (multiple-value-bind (low span)
          (unless negated (%single-ascii-range bits))
        (cond (low
               (emit-range-test xb low span fail-label))
              (negated
               (emit-negated-test xb lo64 hi64 fail-label labels))
              (t
               (emit-positive-test xb lo64 hi64 fail-label labels))))))

  (defun ascii-decides-p (op cs utf8)
    "True if the bits of CS decide any byte the opcode OP may find.

Else the set may hold a character that a byte above 127 begins."
    (declare (type fixnum op)
             (type re-charset cs))
    (if (or (= op +re-charset+) (= op +re-skip-charset+))
        (and (%ascii-only-charset-p cs utf8)
             (not (and utf8 (cs-negated cs))))
        (not utf8)))

  (defun emit-set-test (xb op cs utf8 case-fold labels fail-label)
    "Test the byte at the position against CS, jumping to FAIL-LABEL on a miss.

Leave the match to the interpreter where the bits do not decide the byte."
    ;; movzx eax, byte [rdi+rsi]
    (xb-bytes* xb #x0f #xb6 #x04 #x37)
    (unless (ascii-decides-p op cs utf8)
      ;; cmp eax, #x7f ; ja :overflow
      (xb-bytes* xb #x83 #xf8 #x7f)
      (xb-jcc32 xb #x87 :overflow))
    (emit-charset-test xb cs case-fold labels fail-label))

  (defun emit-store-reg (xb slot)
    "Store the position in rsi into the register SLOT, as a fixnum."
    (declare (type x64-buf xb)
             (type (unsigned-byte 24) slot))
    (xb-bytes* xb #x49 #x89 #xf2)
    (when (plusp sb-vm:n-fixnum-tag-bits)
      (xb-bytes* xb #x49 #xc1 #xe2 sb-vm:n-fixnum-tag-bits))
    (xb-bytes* xb #x4d #x89 #x91)
    (xb-u32 xb (* 8 slot)))

  (defun emit-stack-check (xb)
    "Emit a jump to :OVERFLOW if the stack of choices has no room for a frame."
    (declare (type x64-buf xb))
    ;; cmp rsp, r14 ; jbe :overflow
    (xb-bytes* xb #x4c #x39 #xf4)
    (xb-jcc32 xb #x86 :overflow))

  (defun emit-save-reg-undo (xb regnum labels)
    "Save the old value of the register REGNUM on the stack, so that going back
to a choice can restore it.  Nothing is saved if there is no choice on the
stack, which is when rsp is not below rbx, or if the newest frame is a save of
the same register, whose older values are all that going back needs."
    (declare (type x64-buf xb)
             (type (unsigned-byte 24) regnum)
             (type hash-table labels))
    (let ((skip (gensym "SRU"))
          (slot (* 2 regnum)))
      ;; cmp rsp, rbx ; jae skip
      (xb-bytes* xb #x48 #x39 #xdc)
      (xb-jcc32 xb #x83 skip)
      ;; cmp qword [rsp], tag ; je skip
      (xb-bytes* xb #x48 #x81 #x3c #x24)
      (xb-u32 xb (logior (ash slot 2) 1))
      (xb-jcc32 xb #x84 skip)
      (emit-stack-check xb)
      ;; mov r10, [r9 + 8*slot] ; mov r11, [r9 + 8*slot + 8]
      (xb-bytes* xb #x4d #x8b #x91) (xb-u32 xb (* 8 slot))
      (xb-bytes* xb #x4d #x8b #x99) (xb-u32 xb (+ (* 8 slot) 8))
      ;; push r11 (val2=old_end) ; push r10 (val1=old_start) ; push tag
      (xb-bytes* xb #x41 #x53 #x41 #x52 #x68)
      (xb-u32 xb (logior (ash slot 2) 1))
      (setf (gethash skip labels) (xb-pos xb))))

  (defun emit-save-counter-undo (xb cnum labels)
    "Save the old value of counter CNUM on the stack, just as for a register."
    (declare (type x64-buf xb)
             (type (unsigned-byte 24) cnum)
             (type hash-table labels))
    (let ((skip (gensym "SCU")))
      (xb-bytes* xb #x48 #x39 #xdc)
      (xb-jcc32 xb #x83 skip)
      (emit-stack-check xb)
      ;; mov r11, [rbx + 8*cnum] ; push 0 ; push r11 ; push tag
      (xb-bytes* xb #x4c #x8b #x9b) (xb-u32 xb (* 8 cnum))
      (xb-bytes* xb #x6a #x00 #x41 #x53 #x68)
      (xb-u32 xb (logior (ash cnum 2) 2))
      (setf (gethash skip labels) (xb-pos xb))))

  (defun %jit-instruction-length (ops pc)
    "Return the number of words of the instruction at PC of OPS."
    (declare (type u32-vector ops)
             (type fixnum pc))
    (1+ (the fixnum (svref *re-opcode-extras* (re-word-op (aref ops pc))))))

  (defun %jit-op-support (op a consts case-fold)
    "Return how the instruction OP, with operand A, gets code.  It is :PLAIN if
the code does not need to go back, :BACKTRACK if it does, and nil if there is
no code for it.  A string ignoring case has to be lower case ASCII, and a
back-reference cannot ignore case."
    (declare (type fixnum op a)
             (type simple-vector consts))
    (cond ((or (= op +re-no-op+) (= op +re-succeed+)
               (= op +re-anychar+) (= op +re-skip-anychar+)
               (= op +re-begline+) (= op +re-endline+)
               (= op +re-begbuf+) (= op +re-endbuf+)
               (= op +re-jump+)
               (= op +re-syntaxspec+) (= op +re-notsyntaxspec+)
               (= op +re-skip-syntax+) (= op +re-skip-notsyntax+)
               (= op +re-charset+) (= op +re-skip-charset+)
               (= op +re-wordbound+) (= op +re-notwordbound+)
               (= op +re-wordbeg+) (= op +re-wordend+))
           :plain)
          ((or (= op +re-start-memory+) (= op +re-stop-memory+))
           (and (<= 1 a +re-max-regnum+) :plain))
          ((= op +re-exactn+)
           (and (or (not case-fold)
                    (every (lambda (b) (and (< b 128) (not (<= 65 b 90))))
                           (the ub8-vector (svref consts a))))
                :plain))
          ((or (= op +re-on-failure-jump+)
               (= op +re-counter-reset+) (= op +re-counter-loop+)
               (= op +re-counter-next+))
           :backtrack)
          ;; A later start may match where an earlier one failed, as with
          ;; choices.
          ((= op +re-duplicate+)
           (and (not case-fold) (<= 1 a +re-max-regnum+) :backtrack))))

  (defun %jit-analyze-ops (regexp)
    "Return whether REGEXP can get machine code, and whether the code has to
backtrack.  Every instruction has to be one that we can emit."
    (let ((ops (re-ops regexp)))
      (if (or (not (%regex-jit-enabled-p))
              (re-posix regexp)
              (zerop (length ops))
              (and (= (length ops) 2)
                   (= (re-word-op (aref ops 0)) +re-exactn+)
                   (= (re-word-op (aref ops 1)) +re-succeed+)))
          (values nil nil)
          (loop with consts = (re-consts regexp)
                with case-fold = (re-case-fold regexp)
                with has-bt = nil
                for pc = 0 then (+ pc (%jit-instruction-length ops pc))
                while (< pc (length ops))
                do (let* ((word (aref ops pc))
                          (support (%jit-op-support (re-word-op word)
                                                    (re-word-operand word)
                                                    consts case-fold)))
                     (cond ((not support)
                            (return (values nil nil)))
                           ((eq support :backtrack)
                            (setf has-bt t))))
                finally (return (values t has-bt))))))

  (defun %jit-syntax-cs (class negated)
    (declare (type fixnum class))
    (if (= class +sword+)
        (if negated *jit-ascii-notword-cs* *jit-ascii-word-cs*)
        (if negated *jit-ascii-notspace-cs* *jit-ascii-space-cs*)))

  (defun %jit-pos-ascii-cs (op a consts utf8)
    (declare (type fixnum op a)
             (type simple-vector consts))
    (let ((cs (cond ((= op +re-charset+) (the re-charset (svref consts a)))
                    ((and (not utf8) (= op +re-syntaxspec+)) (%jit-syntax-cs a nil))
                    ((and (not utf8) (= op +re-notsyntaxspec+)) (%jit-syntax-cs a t))
                    (t nil))))
      (when (and cs (not (cs-negated cs)) (%ascii-only-charset-p cs utf8))
        cs)))

  (defun %jit-skip-ops (ops pc nops stop-memory-p)
    "Return the index of the first instruction at or after PC that does
something.  The ones that do nothing here are NO-OP and START-MEMORY, and
STOP-MEMORY if STOP-MEMORY-P."
    (declare (type u32-vector ops)
             (type fixnum pc nops))
    (loop while (and (< pc nops)
                     (let ((op (re-word-op (aref ops pc))))
                       (or (= op +re-no-op+)
                           (= op +re-start-memory+)
                           (and stop-memory-p (= op +re-stop-memory+)))))
          do (incf pc)
          finally (return pc)))

  (defun %jit-leading-set (ops pc consts utf8)
    "Return the ASCII set of a run at PC, which is an instruction that takes
one character of a set, and one after it that takes any number of the same
set.  Else return nil."
    (declare (type u32-vector ops)
             (type simple-vector consts)
             (type fixnum pc))
    (let* ((w0 (aref ops pc))
           (w1 (aref ops (1+ pc)))
           (op0 (re-word-op w0))
           (a0 (re-word-operand w0))
           (op1 (re-word-op w1))
           (a1 (re-word-operand w1))
           (cs (%jit-pos-ascii-cs op0 a0 consts utf8)))
      (and cs
           (or (and (= op0 +re-charset+) (= op1 +re-skip-charset+)
                    (%charset-equivalent-p
                     cs (the re-charset (svref consts a1))))
               (and (= op0 +re-syntaxspec+) (= op1 +re-skip-syntax+) (= a0 a1))
               (and (= op0 +re-notsyntaxspec+) (= op1 +re-skip-notsyntax+)
                    (= a0 a1)))
           cs)))

  (defun %jit-starts-outside-p (ops pc consts utf8 bits case-fold)
    "True if the instruction at PC can only begin with a byte that is not in
BITS, which is a set of ASCII bytes.  It may be a string, or a set."
    (declare (type u32-vector ops)
             (type simple-vector consts)
             (type fixnum pc)
             (type ascii-set bits))
    (let* ((word (aref ops pc))
           (op (re-word-op word))
           (a (re-word-operand word)))
      (if (= op +re-exactn+)
          (let ((lit (the ub8-vector (svref consts a))))
            (and (plusp (length lit))
                 (not (ascii-set-member-p bits (aref lit 0)))))
          (let ((cs (%jit-pos-ascii-cs op a consts utf8)))
            (and cs
                 (ascii-set-empty-p
                  (ascii-set-intersection
                   bits (%fold-ascii-bits (cs-bits cs) case-fold))))))))

  (defun %jit-beg-unused-p (ops pc nops)
    "True if no instruction from PC on looks at BEG, which the code gives up
for the position where the run ended."
    (declare (type u32-vector ops)
             (type fixnum pc nops))
    (loop for k of-type fixnum from pc below nops
          for op = (re-word-op (aref ops k))
          never (or (= op +re-begline+) (= op +re-begbuf+)
                    (= op +re-wordbound+) (= op +re-notwordbound+)
                    (= op +re-wordbeg+) (= op +re-wordend+))
          ;; go on to the next instruction, past its operands
          do (incf k (svref *re-opcode-extras* op))))

  (defun %jit-fail-skip-pc (ops consts nops utf8 case-fold)
    "Return the index of the skip instruction of a leading run, if the regexp
starts with a run such as [a-z]+ and what follows does not start with a byte
of the run.

Then a failure after the run means that no match begins anywhere in the run,
or at the byte that ended it, so the code returns -(p + 3), for p where the
run ended.  The caller goes on at p + 1.  Else return nil."
    (declare (type u32-vector ops)
             (type simple-vector consts)
             (type fixnum nops))
    (let* ((pc (%jit-skip-ops ops 0 nops nil))
           (cs (and (< (+ pc 2) nops)
                    (%jit-leading-set ops pc consts utf8)))
           (after (%jit-skip-ops ops (+ pc 2) nops t)))
      (declare (type (unsigned-byte 32) pc after))
      (and cs
           (< after nops)
           (%jit-starts-outside-p ops after consts utf8
                                  (%fold-ascii-bits (cs-bits cs) case-fold)
                                  case-fold)
           (%jit-beg-unused-p ops after nops)
           (1+ pc))))

  (defun %jit-needed-byte (ops consts pc case-fold)
    "Return the byte that the code at PC has to read first, or nil if it may
begin in another way.  A choice that leads there is not worth keeping if the
byte is not what the text has."
    (declare (type u32-vector ops)
             (type simple-vector consts)
             (type fixnum pc))
    (let* ((pc (%jit-skip-ops ops pc (length ops) t))
           (word (and (< pc (length ops)) (aref ops pc)))
           (lit (and word
                     (= (re-word-op word) +re-exactn+)
                     (the ub8-vector (svref consts (re-word-operand word))))))
      (and lit
           (plusp (length lit))
           ;; a letter stands for two bytes
           (not (and case-fold (alpha-char-p (code-char (aref lit 0)))))
           (aref lit 0))))

  (defconstant +jit-most-failures+ 2000
    "The number of failures after which the code leaves a match to the VM,
which does not try a choice twice.")

  ;; What the functions that emit the code of one regexp have in common.
  (defstruct (jit-code (:conc-name jc-) (:copier nil))
    (xb (make-x64-buf) :type x64-buf)
    (labels (make-hash-table :test 'eql) :type hash-table)
    (ops (make-array 0 :element-type '(unsigned-byte 32)) :type u32-vector)
    (consts #() :type simple-vector)
    (delim 10 :type fixnum)
    (multiline nil)
    (case-fold nil)
    (utf8 nil)
    (groups 0 :type fixnum)
    ;; the code backtracks
    (has-bt nil)
    (ncounters 0 :type fixnum)
    ;; The code counts how many choices have failed, to give up after
    ;; +JIT-MOST-FAILURES+ and let the VM take over, as the VM can avoid
    ;; trying a choice twice.  It needs a counter for that, and the VM could
    ;; not avoid anything with counters or with a back-reference, so then it
    ;; does not count.
    (counting nil)
    ;; the bytes on the stack for the counters
    (cnt-bytes 0 :type fixnum)
    ;; the length of the string that the prefilter has found already, or nil
    (pf-skip nil)
    ;; the instruction of the run that a failure may skip past, or nil
    (skip-pc nil)
    ;; where a failure jumps to
    (fail :fail)
    ;; the guards of the instructions, see %CHOICE-GUARD
    (guards (vector) :type simple-vector)
    ;; a label and a guard for each table still to be emitted
    (tables '() :type list))

  (defun %jit-backref-p (ops)
    "True if one of the instructions OPS is a back-reference."
    (declare (type u32-vector ops))
    (loop for pc = 0 then (+ pc (%jit-instruction-length ops pc))
          while (< pc (length ops))
          thereis (= (re-word-op (aref ops pc)) +re-duplicate+)))

  (defun %jit-prefilter-skip (regexp has-bt)
    "Return the length of the first string of REGEXP if the prefilter has found
it already, so that a caller may start after it.  Else return nil."
    (let ((pf (re-prefilter regexp))
          (ops (re-ops regexp))
          (consts (re-consts regexp)))
      (and (not has-bt)
           (eq (pf-kind pf) :literal)
           (zerop (pf-offset pf))
           (eq (not (null (pf-case-fold pf)))
               (not (null (re-case-fold regexp))))
           (> (length ops) 1)
           (= (re-word-op (aref ops 0)) +re-exactn+)
           (let ((lit0 (the ub8-vector
                            (svref consts (re-word-operand (aref ops 0)))))
                 (plit (the ub8-vector (pf-lit pf))))
             (and (plusp (length lit0))
                  (= (length lit0) (length plit))
                  (equalp lit0 plit)
                  (not (find (re-line-delim regexp) lit0))
                  (length plit))))))

  (defun %make-jit-code (regexp has-bt)
    "Return what is needed to emit the code of REGEXP, which has to backtrack
if HAS-BT."
    (let* ((ops (re-ops regexp))
           (consts (re-consts regexp))
           (case-fold (re-case-fold regexp))
           (ncounters (re-counter-count regexp))
           (counting (and has-bt (zerop ncounters) (not (%jit-backref-p ops))))
           (pf-skip (%jit-prefilter-skip regexp has-bt)))
      (declare (type (unsigned-byte 24) ncounters))
      (make-jit-code
       :ops ops
       :consts consts
       :guards (re-guards regexp)
       :delim (re-line-delim regexp)
       :multiline (re-multiline regexp)
       :case-fold case-fold
       :utf8 (re-utf8 regexp)
       :groups (min (re-group-count regexp) +re-max-regnum+)
       :has-bt has-bt
       :ncounters ncounters
       :counting counting
       :cnt-bytes (* 8 (if counting 1 ncounters))
       :pf-skip pf-skip
       :skip-pc (unless (or has-bt pf-skip)
                  (%jit-fail-skip-pc ops consts (length ops) (re-utf8 regexp)
                                     case-fold)))))

  (defun %jit-emit-leave (j)
    "Emit the giving back of what the prologue took from the stack, which is
the room for the counters, and rbx and r14."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (cnt-bytes (jc-cnt-bytes j)))
      (when (plusp cnt-bytes)
        ;; add rsp, cnt-bytes
        (xb-bytes* xb #x48 #x81 #xc4)
        (xb-u32 xb cnt-bytes))
      ;; pop r14 ; pop rbx
      (xb-bytes* xb #x41 #x5e #x5b)))

  (defun %jit-emit-return (xb value)
    "Emit the return of the number VALUE."
    (declare (type x64-buf xb))
    ;; mov rax, value ; ret
    (xb-bytes* xb #x48 #xc7 #xc0)
    (xb-u32 xb value)
    (xb-u8 xb #xc3))

  ;; If the code backtracks, rbx and r14 are saved and then used for the
  ;; choices.  The counters are made room for on the stack.  rbx is where the
  ;; stack of choices begins, which is where the code is when there is no
  ;; choice.  r14 is the lowest address that the stack may grow to.
  (defun %jit-emit-prologue (j)
    "Emit what the code does first, if it backtracks."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (cnt-bytes (jc-cnt-bytes j))
          (tagged-neg1 (ldb (byte 32 0) (ash -1 sb-vm:n-fixnum-tag-bits))))
      (when (jc-has-bt j)
        ;; push rbx ; push r14
        (xb-bytes* xb #x53 #x41 #x56)
        (when (plusp cnt-bytes)
          ;; sub rsp, cnt-bytes
          (xb-bytes* xb #x48 #x81 #xec)
          (xb-u32 xb cnt-bytes))
        ;; mov rbx, rsp ; lea r14, [rbx - +jit-bt-stack-bytes+]
        (xb-bytes* xb #x48 #x89 #xe3)
        (xb-bytes* xb #x4c #x8d #xb3)
        (xb-u32 xb (- +jit-bt-stack-bytes+))
        (when (jc-counting j)
          ;; mov qword [rbx], failures left
          (xb-bytes* xb #x48 #xc7 #x83)
          (xb-u32 xb 0)
          (xb-u32 xb +jit-most-failures+))
        ;; A group that does not take part in the match stays at -1.
        (loop for g from 1 to (jc-groups j)
              do (xb-bytes* xb #x49 #xc7 #x81)
                 (xb-u32 xb (* 16 g))
                 (xb-u32 xb tagged-neg1)
                 (xb-bytes* xb #x49 #xc7 #x81)
                 (xb-u32 xb (+ (* 16 g) 8))
                 (xb-u32 xb tagged-neg1)))))

  (defun %jit-op-set (op a consts)
    "Return the set that the instruction OP, with operand A, takes characters
from.  It is one of the instructions for a set and the ones for a syntax
class."
    (declare (type fixnum op a)
             (type simple-vector consts))
    (cond ((or (= op +re-charset+) (= op +re-skip-charset+))
           (svref consts a))
          ((or (= op +re-syntaxspec+) (= op +re-skip-syntax+))
           (%jit-syntax-cs a nil))
          (t
           (%jit-syntax-cs a t))))

  (defun %jit-emit-one-of-set (j op a)
    "Emit the instruction OP that takes one character of a set."
    (declare (type jit-code j)
             (type (unsigned-byte 8) op)
             (type (signed-byte 24) a))
    (let ((xb (jc-xb j))
          (fail (jc-fail j)))
      (emit-check-avail xb 1 fail)
      (emit-set-test xb op (%jit-op-set op a (jc-consts j)) (jc-utf8 j)
                     (jc-case-fold j) (jc-labels j) fail)
      (emit-advance xb 1)))

  ;; A loop over a set: test a byte, step over it, go round again, and leave
  ;; when a byte is not in the set.
  (defun %jit-emit-set-loop (j op a)
    "Emit the instruction OP that takes characters of a set as long as it can."
    (declare (type jit-code j)
             (type (unsigned-byte 8) op)
             (type (signed-byte 24) a))
    (let ((xb (jc-xb j))
          (labels (jc-labels j))
          (top (gensym "SC"))
          (done (gensym "SCD")))
      (setf (gethash top labels) (xb-pos xb))
      (emit-check-avail xb 1 done)
      (emit-set-test xb op (%jit-op-set op a (jc-consts j)) (jc-utf8 j)
                     (jc-case-fold j) labels done)
      (emit-advance xb 1)
      (xb-jmp32 xb top)
      (setf (gethash done labels) (xb-pos xb))))

  (defun %jit-emit-skip (j emit)
    "Emit what the function EMIT emits to move the position on.  In UTF-8 the
match is left to the VM if the bytes passed over have one above 127."
    (declare (type function emit))
    (let ((xb (jc-xb j)))
      (when (jc-utf8 j)
        ;; mov r10, rsi
        (xb-bytes* xb #x49 #x89 #xf2))
      (funcall emit)
      (when (jc-utf8 j)
        (emit-ascii-guard xb (jc-labels j)))))

  (defun %jit-emit-anychar (j)
    "Emit the instruction that takes any character, which is one byte."
    (declare (type jit-code j))
    (let ((xb (jc-xb j)))
      (emit-check-avail xb 1 (jc-fail j))
      (when (jc-utf8 j)
        ;; movzx eax, byte [rdi+rsi] ; cmp eax, #x7f ; ja :overflow
        ;; a character above 127 is left to the interpreter,
        ;; which tells UTF-8 from what is not
        (xb-bytes* xb #x0f #xb6 #x04 #x37 #x83 #xf8 #x7f)
        (xb-jcc32 xb #x87 :overflow))
      (emit-advance xb 1)))

  ;; The end of the regexp.  Take back what the stack was given, and return
  ;; the position.
  (defun %jit-emit-succeed (j)
    "Emit the instruction that ends a match."
    (declare (type jit-code j))
    (let ((xb (jc-xb j)))
      (when (jc-has-bt j)
        ;; mov rsp, rbx
        (xb-bytes* xb #x48 #x89 #xdc)
        (%jit-emit-leave j))
      ;; mov rax, rsi ; ret
      (xb-bytes* xb #x48 #x89 #xf0 #xc3)))

  (defun %jit-emit-edge (j compare line-test)
    "Emit the test that the position is at an edge, with a jump to the failure
if it is not.  COMPARE is the bytes of a comparison of the position with BEG
or END.  If LINE-TEST is not nil, a position next to the line delimiter is an
edge too, and LINE-TEST is the bytes of a comparison of the byte there, up to
the delimiter."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (fail (jc-fail j))
          (ok (gensym "EDGE")))
      (apply #'xb-bytes* xb compare)
      (cond ((not line-test)
             (xb-jcc32 xb #x85 fail))
            (t
             (xb-jcc32 xb #x84 ok)
             (apply #'xb-bytes* xb line-test)
             (xb-u8 xb (jc-delim j))
             (xb-jcc32 xb #x85 fail)
             (setf (gethash ok (jc-labels j)) (xb-pos xb))))))

  ;; A choice is three words on the stack: the address to go on at, the
  ;; position, and a zero that marks it as a choice.  The undo frames of
  ;; registers and counters have the same size, with other marks in the last
  ;; word.
  (defun %jit-emit-guard (j guard no-choice)
    "Emit a jump to the label NO-CHOICE if the byte at the position is not one
that the table GUARD has, or if there is none."
    (declare (type jit-code j)
             (type (simple-array (unsigned-byte 8) (256)) guard)
             (type symbol no-choice))
    (let ((xb (jc-xb j))
          (table (gensym "GUARD")))
      (push (cons table guard) (jc-tables j))
      (emit-check-avail xb 1 no-choice)
      ;; movzx eax, byte [rdi+rsi]
      (xb-bytes* xb #x0f #xb6 #x04 #x37)
      (xb-lea-r10-rip xb table)
      ;; cmp byte [r10+rax], 0 ; je no-choice
      (xb-bytes* xb #x41 #x80 #x3c #x02 #x00)
      (xb-jcc32 xb #x84 no-choice)))

  (defun %jit-emit-tables (j)
    "Emit the guard tables that the code of J reads, each at its label."
    (declare (type jit-code j))
    (loop with xb = (jc-xb j)
          for (label . guard) in (jc-tables j)
          do (setf (gethash label (jc-labels j)) (xb-pos xb))
             (loop for byte across (the (simple-array (unsigned-byte 8) (*))
                                        guard)
                   do (xb-u8 xb byte))))

  (defun %jit-emit-choice (j pc a)
    "Emit the instruction at PC that goes on, and leaves a choice to go on at
A instructions after it."
    (declare (type jit-code j)
             (type (unsigned-byte 32) pc)
             (type (signed-byte 24) a))
    (let ((xb (jc-xb j))
          (byte (%jit-needed-byte (jc-ops j) (jc-consts j) (+ pc a)
                                  (jc-case-fold j)))
          (guard (svref (jc-guards j) pc))
          (no-choice (gensym "NOCHOICE")))
      ;; no choice is kept that would fail at once
      (cond
        ;; One byte takes a single comparison.
        (byte
         ;; cmp rsi, rcx ; jge no-choice
         (xb-bytes* xb #x48 #x39 #xce)
         (xb-jcc32 xb #x8d no-choice)
         ;; cmp byte [rdi + rsi], byte ; jne no-choice
         (xb-bytes* xb #x80 #x3c #x37 byte)
         (xb-jcc32 xb #x85 no-choice))
        ;; A table that lets most bytes through costs more than it saves.
        ((and guard (<= (count 1 guard :end 128) 64))
         (%jit-emit-guard j guard no-choice)))
      (emit-stack-check xb)
      ;; lea r10, [rip + target] ; push r10 ; push rsi ; push 0
      (xb-lea-r10-rip xb (+ pc a))
      (xb-bytes* xb #x41 #x52 #x56 #x6a #x00)
      (setf (gethash no-choice (jc-labels j)) (xb-pos xb))))

  (defun %jit-emit-loop-scan (j exit-pc push-label)
    "Emit the search of the choices at this position for one that goes on at
EXIT-PC, which means the loop has gone round without taking anything.  Jump to
EXIT-PC if there is one, and to PUSH-LABEL if there is not."
    (declare (type jit-code j)
             (type fixnum exit-pc))
    (let ((xb (jc-xb j))
          (labels (jc-labels j))
          (scan (gensym "CLS"))
          (next (gensym "CLN")))
      ;; Positions never grow with depth, so the first choice at another
      ;; position ends the scan.
      (xb-lea-rax-rip xb exit-pc)
      ;; mov r10, rsp
      (xb-bytes* xb #x49 #x89 #xe2)
      (setf (gethash scan labels) (xb-pos xb))
      ;; cmp r10, rbx ; jae push
      (xb-bytes* xb #x49 #x39 #xda)
      (xb-jcc32 xb #x83 push-label)
      ;; cmp qword [r10], 0 ; jne next
      (xb-bytes* xb #x49 #x83 #x3a #x00)
      (xb-jcc32 xb #x85 next)
      ;; cmp [r10 + 8], rsi ; jne push
      (xb-bytes* xb #x49 #x39 #x72 #x08)
      (xb-jcc32 xb #x85 push-label)
      ;; cmp [r10 + 16], rax ; je exit-pc
      (xb-bytes* xb #x49 #x39 #x42 #x10)
      (xb-jcc32 xb #x84 exit-pc)
      (setf (gethash next labels) (xb-pos xb))
      ;; add r10, 24 ; jmp scan
      (xb-bytes* xb #x49 #x83 #xc2 #x18)
      (xb-jmp32 xb scan)))

  (defun %jit-emit-counter-loop (j pc a)
    "Emit the instruction at PC that decides whether the loop of counter A goes
round again.  It does if the counter is below the least number, and does not
if it has reached the most, or if the last round took nothing.  Else it may
do either, and the exit is left as a choice."
    (declare (type jit-code j)
             (type (unsigned-byte 32) pc)
             (type (signed-byte 24) a))
    (let* ((xb (jc-xb j))
           (ops (jc-ops j))
           (minimum (re-signed-32 (aref ops (+ pc 1))))
           (maximum (re-signed-32 (aref ops (+ pc 2))))
           (exit-pc (+ pc (re-signed-32 (aref ops (+ pc 3)))))
           (body (gensym "CLB"))
           (push (gensym "CLP")))
      ;; mov r11, [rbx + 8*a]
      (xb-bytes* xb #x4c #x8b #x9b)
      (xb-u32 xb (* 8 a))
      ;; cmp r11, minimum ; jl body
      (when (plusp minimum)
        (xb-bytes* xb #x49 #x81 #xfb)
        (xb-u32 xb minimum)
        (xb-jcc32 xb #x8c body))
      ;; if maximum >= 0: cmp r11, maximum ; jge exit
      (when (>= maximum 0)
        (xb-bytes* xb #x49 #x81 #xfb)
        (xb-u32 xb maximum)
        (xb-jcc32 xb #x8d exit-pc))
      (%jit-emit-loop-scan j exit-pc push)
      (setf (gethash push (jc-labels j)) (xb-pos xb))
      ;; Push choice (exit, rsi, 0)
      (emit-stack-check xb)
      (xb-bytes* xb #x50 #x56 #x6a #x00)
      (setf (gethash body (jc-labels j)) (xb-pos xb))))

  (defun %jit-emit-counter-next (j pc a)
    "Emit the instruction at PC that counts a round of the loop of counter A,
and goes back to the loop."
    (declare (type jit-code j)
             (type (unsigned-byte 32) pc)
             (type (signed-byte 24) a))
    (let ((xb (jc-xb j))
          (head-pc (+ pc (re-signed-32 (aref (jc-ops j) (+ pc 1))))))
      (emit-save-counter-undo xb a (jc-labels j))
      ;; inc qword [rbx + 8*a] ; jmp head-pc
      (xb-bytes* xb #x48 #xff #x83)
      (xb-u32 xb (* 8 a))
      (xb-jmp32 xb head-pc)))

  (defun %jit-emit-control (j pc op a)
    "Emit the instruction OP at PC, with operand A, if it is one that tests the
position, keeps a group or a counter, or goes somewhere."
    (declare (type jit-code j)
             (type (unsigned-byte 32) pc)
             (type (unsigned-byte 8) op)
             (type (signed-byte 24) a))
    (let ((xb (jc-xb j))
          (labels (jc-labels j)))
      (cond
        ((or (= op +re-wordbound+) (= op +re-notwordbound+)
             (= op +re-wordbeg+) (= op +re-wordend+))
         (emit-word-edge xb op (jc-utf8 j) labels (jc-fail j)))
        ;; The edges compare the position with BEG, which is in rdx, or END,
        ;; which is in rcx.  A line also has the line delimiter next to it.
        ((= op +re-begbuf+)
         (%jit-emit-edge j '(#x48 #x39 #xd6) nil))
        ((= op +re-endbuf+)
         (%jit-emit-edge j '(#x48 #x39 #xce) nil))
        ((= op +re-begline+)
         (%jit-emit-edge j '(#x48 #x39 #xd6)
                         (and (jc-multiline j) '(#x80 #x7c #x37 #xff))))
        ((= op +re-endline+)
         (%jit-emit-edge j '(#x48 #x39 #xce)
                         (and (jc-multiline j) '(#x80 #x3c #x37))))
        ((= op +re-start-memory+)
         (when (jc-has-bt j)
           (emit-save-reg-undo xb a labels))
         (emit-store-reg xb (* 2 a)))
        ((= op +re-stop-memory+)
         (emit-store-reg xb (1+ (* 2 a))))
        ((= op +re-jump+)
         (xb-jmp32 xb (+ pc a)))
        ((= op +re-on-failure-jump+)
         (%jit-emit-choice j pc a))
        ;; Counters are in memory at rbx.
        ((= op +re-counter-reset+)
         (emit-save-counter-undo xb a labels)
         ;; mov qword [rbx + 8*a], 0
         (xb-bytes* xb #x48 #xc7 #x83)
         (xb-u32 xb (* 8 a))
         (xb-u32 xb 0))
        ((= op +re-counter-loop+)
         (%jit-emit-counter-loop j pc a))
        ((= op +re-counter-next+)
         (%jit-emit-counter-next j pc a)))))

  (defun %jit-emit-instruction (j pc)
    "Emit the instruction at PC."
    (declare (type jit-code j)
             (type (unsigned-byte 32) pc))
    (let* ((xb (jc-xb j))
           (consts (jc-consts j))
           (word (aref (jc-ops j) pc))
           (op (re-word-op word))
           (a (re-word-operand word)))
      (cond
        ((= op +re-no-op+))
        ((= op +re-duplicate+)
         (emit-backref xb a (jc-labels j) (jc-fail j)))
        ((= op +re-succeed+)
         (%jit-emit-succeed j))
        ((= op +re-exactn+)
         (emit-exactn xb (svref consts a) (jc-case-fold j) (jc-fail j)))
        ((= op +re-anychar+)
         (%jit-emit-anychar j))
        ((= op +re-skip-anychar+)
         ;; mov rsi, r8 (take everything up to stop)
         (%jit-emit-skip j (lambda () (xb-bytes* xb #x4c #x89 #xc6))))
        ((or (= op +re-charset+) (= op +re-syntaxspec+)
             (= op +re-notsyntaxspec+))
         (%jit-emit-one-of-set j op a))
        ;; all but one byte, UTF-8 characters included
        ((and (= op +re-skip-charset+)
              (eq (cs-skip-kind (svref consts a)) :byte))
         (%jit-emit-skip j (lambda ()
                             (emit-skip-to-byte
                              xb (cs-skip-byte (svref consts a))
                              (jc-labels j)))))
        ((or (= op +re-skip-charset+) (= op +re-skip-syntax+)
             (= op +re-skip-notsyntax+))
         (%jit-emit-set-loop j op a))
        (t
         (%jit-emit-control j pc op a)))))

  (defun %jit-emit-instructions (j)
    "Emit all the instructions.  Return where the code is entered by a caller
that has found the first string already, or -1, and the length of the string."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (ops (jc-ops j)))
      (loop with entry = -1
            with skip-length = 0
            for pc = 0 then (+ pc (%jit-instruction-length ops pc))
            while (< pc (length ops))
            do (setf (gethash pc (jc-labels j)) (xb-pos xb))
               (when (and (jc-pf-skip j) (= pc 1))
                 (setf entry (xb-pos xb)
                       skip-length (jc-pf-skip j)))
               (%jit-emit-instruction j pc)
               (when (eql pc (jc-skip-pc j))
                 ;; mov rdx, rsi
                 ;; later failures go to :fail-skip, which returns -(p + 3)
                 (xb-bytes* xb #x48 #x89 #xf2)
                 (setf (jc-fail j) :fail-skip))
            finally (return (values entry skip-length)))))

  (defun %jit-emit-fail-plain (j)
    "Emit what happens on a failure if the code never backtracks: the match is
over, with the number that says where the next match may begin if the code
skips a run."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (labels (jc-labels j)))
      (%jit-emit-return xb -1)
      (when (jc-skip-pc j)
        (setf (gethash :fail-skip labels) (xb-pos xb))
        ;; lea rax, [rdx + 3] ; neg rax ; ret
        (xb-bytes* xb #x48 #x8d #x42 #x03 #x48 #xf7 #xd8 #xc3))
      (setf (gethash :overflow labels) (xb-pos xb))
      (%jit-emit-return xb -2)))

  (defun %jit-emit-take-frame (j fail-done fail-undo)
    "Emit the taking of the frame on top of the stack, which ends the match
by going to FAIL-DONE if there is none.  Go to FAIL-UNDO if the frame is to
undo a register or a counter.  Else it is a choice, and we go on at it."
    (declare (type jit-code j))
    (let ((xb (jc-xb j)))
      ;; cmp rsp, rbx ; je fail-done
      (xb-bytes* xb #x48 #x39 #xdc)
      (xb-jcc32 xb #x84 fail-done)
      ;; pop r10 (tag) ; pop r11 (val1) ; pop rax (val2)
      (xb-bytes* xb #x41 #x5a #x41 #x5b #x58)
      ;; test r10, r10 ; jnz fail-undo
      (xb-bytes* xb #x4d #x85 #xd2)
      (xb-jcc32 xb #x85 fail-undo)
      (when (jc-counting j)
        ;; sub qword [rbx], 1 ; jz :overflow
        (xb-bytes* xb #x48 #x83 #xab)
        (xb-u32 xb 0)
        (xb-u8 xb 1)
        (xb-jcc32 xb #x84 :overflow))
      ;; mov rsi, r11 ; jmp rax
      (xb-bytes* xb #x4c #x89 #xde #xff #xe0)))

  (defun %jit-emit-undo-frame (j fail-undo)
    "Emit the undoing of a register or a counter from the frame that was taken,
and then a failure again.  The code is at FAIL-UNDO."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (labels (jc-labels j))
          (fail-cnt (gensym "FC")))
      (setf (gethash fail-undo labels) (xb-pos xb))
      (when (plusp (jc-ncounters j))
        ;; test r10b, 1 ; jz fail-cnt
        (xb-bytes* xb #x41 #xf6 #xc2 #x01)
        (xb-jcc32 xb #x84 fail-cnt))
      ;; shr r10, 2 ; mov [r9 + r10*8], r11 ; mov [r9 + r10*8 + 8], rax
      ;; jmp fail
      (xb-bytes* xb #x49 #xc1 #xea #x02)
      (xb-bytes* xb #x4f #x89 #x1c #xd1)
      (xb-bytes* xb #x4b #x89 #x44 #xd1 #x08)
      (xb-jmp32 xb (jc-fail j))
      (when (plusp (jc-ncounters j))
        (setf (gethash fail-cnt labels) (xb-pos xb))
        ;; shr r10, 2 ; mov [rbx + r10*8], r11 ; jmp fail
        (xb-bytes* xb #x49 #xc1 #xea #x02)
        (xb-bytes* xb #x4e #x89 #x1c #xd3)
        (xb-jmp32 xb (jc-fail j)))))

  (defun %jit-emit-fail-backtracking (j)
    "Emit what happens on a failure if the code backtracks.  It takes frames
off the stack, until the stack is empty, which ends the match too.  An undo
frame puts back a register or a counter, and a choice frame gives the position
and the address to go on at."
    (declare (type jit-code j))
    (let ((xb (jc-xb j))
          (labels (jc-labels j))
          (fail-done (gensym "FD"))
          (fail-undo (gensym "FU")))
      (%jit-emit-take-frame j fail-done fail-undo)
      (%jit-emit-undo-frame j fail-undo)
      ;; fail-done: restore the frame and return -1
      (setf (gethash fail-done labels) (xb-pos xb))
      (%jit-emit-leave j)
      (%jit-emit-return xb -1)
      ;; :overflow: unwind the stack and return -2, which makes the VM do it
      (setf (gethash :overflow labels) (xb-pos xb))
      ;; mov rsp, rbx
      (xb-bytes* xb #x48 #x89 #xdc)
      (%jit-emit-leave j)
      (%jit-emit-return xb -2)))

  (defun %jit-install (regexp xb entry skip-length)
    "Copy the code in XB to a new page that can be written, and then make the
page so that it can be run but not written.  Keep its address in REGEXP, with
ENTRY and SKIP-LENGTH if ENTRY is not -1, and free the page when REGEXP is.
Return the address, or nil if there is no page."
    (declare (type compiled-regexp regexp)
             (type x64-buf xb)
             (type fixnum entry skip-length))
    ;; Keeping a SAP in REGEXP, and in the function that frees the page,
    ;; makes the compiler box it.  That is a note for each SAP, and it
    ;; cannot be avoided.
    (declare (sb-ext:muffle-conditions sb-ext:compiler-note))
    (let* ((code (xb-bytes xb))
           (n (length code))
           (page-size (logandc2 (+ n 4095) 4095))
           (sap (%mmap (null-sap) page-size
                       (logior +prot-read+ +prot-write+)
                       (logior +map-private+ +map-anonymous+)
                       -1 0)))
      ;; MAP_FAILED is the address -1.
      (when (= (sb-sys:sap-int sap) (ldb (byte 64 0) -1))
        (return-from %jit-install nil))
      (dotimes (i n)
        (setf (sb-sys:sap-ref-8 sap i) (aref code i)))
      (unless (zerop (%mprotect sap page-size
                                (logior +prot-read+ +prot-exec+)))
        (%munmap sap page-size)
        (return-from %jit-install nil))
      (setf (re-jit-sap regexp) sap
            (re-jit-size regexp) page-size)
      (when (>= entry 0)
        (setf (re-jit-pf-sap regexp) (sb-sys:sap+ sap entry)
              (re-jit-pf-skip regexp) skip-length))
      (sb-ext:finalize regexp
                       (lambda ()
                         (%munmap sap page-size)))
      sap))

  (defun compile-regexp-jit (regexp)
    "Make machine code for REGEXP, if it can have any, and keep its address in
REGEXP.  The code is in a page of memory that is made so that it can be run,
and the page is freed when REGEXP is.  Return the address, or nil.

If the prefilter of REGEXP is its first string, REGEXP also gets a second
entry that begins after that string, and its length.  A caller that has found
the string can start there."
    (declare (type compiled-regexp regexp))
    (multiple-value-bind (eligible has-bt) (%jit-analyze-ops regexp)
      (when eligible
        (let ((j (%make-jit-code regexp has-bt)))
          (%jit-emit-prologue j)
          (multiple-value-bind (entry skip-length) (%jit-emit-instructions j)
            ;; What happens on a failure.
            (setf (gethash :fail (jc-labels j)) (xb-pos (jc-xb j)))
            (if has-bt
                (%jit-emit-fail-backtracking j)
                (%jit-emit-fail-plain j))
            (%jit-emit-tables j)
            (xb-patch (jc-xb j) (jc-labels j))
            (%jit-install regexp (jc-xb j) entry skip-length)))))))

#-x86-64
(defun compile-regexp-jit (regexp)
  "There is no machine code for other processors, so REGEXP gets none."
  (declare (ignore regexp))
  nil)

;;; regex-jit.cl ends here
