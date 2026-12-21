# cons-re

A regular expression engine for Common Lisp (SBCL) implementing POSIX Basic and Extended Regular Expressions (BRE and ERE) with GNU extensions. It was written to power `cons-grep` and `cons-sed`, and depends only on `sb-simd` and `character-classes`.

This library was developed with heavy assistance from multiple LLMs, then reviewed, edited, refactored, and iterated on by hand and process repeated, until it met the author's standards. It started it's life as part of conslib, but it has been refactored out as a standalone library so it can be used without using conslib.

## Overview

`cons-re` supports BRE and ERE in either GNU syntax or strict POSIX mode (`:posix`), with optional longest-match semantics (`:longest`), case folding, capture groups, and back-references. It is UTF-8 aware and uses POSIX character class tables generated from glibc's `C.UTF-8` locale.

Matching operates directly on bytes in memory—through either an octet vector or a `system-area-pointer`—so files can be memory-mapped and searched in place without copying. Behind a single interface sit a bytecode VM in Lisp, an NFA, a lazy DFA for fast line filtering, and an x86-64 JIT compiler. Prefilters scan ahead for rare bytes or required literals using AVX2 or AVX-512 when available, alongside a Teddy matcher for searching many fixed strings at once.

For a map of the source, with the files that make up each part and flowcharts of how a search runs, see [docs/overview.md](docs/overview.md).

## Requirements and loading

`cons-re` requires SBCL on x86-64 Linux with `sb-simd`, plus the `character-classes` library. The JIT and SIMD kernels are currently x86-64 Linux only, though patches for other platforms are welcome. AVX-512 acceleration is used when SBCL provides the mask operations (as in the `sbcl-512` fork); stock SBCL uses AVX2, or falls back to scalar code if SIMD is unavailable.

Clone this repository and `character-classes` somewhere ASDF can find them, then load the system:

```lisp
(asdf:load-system :cons-re)
```

## Using cons-re

`cons-re` is a library for matching regular expressions against raw bytes in Common Lisp programs. If you want command-line utilities, or repl-friendly functions, use `cons-grep` and `cons-sed`. These are clones of GNU `grep` and GNU `sed` built on top of it, and designed to be compiled and used both from Lisp programs and as standalone utilities. You probably don't want to use `cons-re` directly from your programs, unless you are designing something like a search utility yourself.

### Compiling and searching

```lisp
(defparameter *re* (cons-re:compile-regexp "(b+)c" :dialect :ere))
(defparameter *registers* (cons-re:make-regexp-registers *re*))
(defparameter *text* (sb-ext:string-to-octets "aabbbcc"))

(let ((end (length *text*)))
  (cons-re:search-ub8 *re* *text* 0 end 0 end end *registers*))
;; => 2, and *registers* is #(2 6 2 5)
```

`search-ub8` returns the byte offset where the first match begins, or `nil` if there is no match. The register vector stores start/end pairs: the full match first, followed by each capture group in order, with `-1` in both slots for any group that did not match. All positions are byte offsets rather than character indices. Input is decoded as UTF-8 unless `:utf8 nil` is given (in which case one byte is one character), so convert Lisp strings to octets before searching.

After the compiled regexp and the buffer, `search-ub8` takes `start limit beg end stop registers`. The search tries match starts from `start` through `limit`, moving forward when `start <= limit` and backward (to the rightmost match start) when `start > limit`. The `beg` and `end` bounds mark the edges of the text for anchors such as `^`, `$`, and `\b`. A match cannot extend past `stop`, which may be less than `end`; any bytes between `stop` and `end` are inspected only as lookahead context for `\b`, `\<`, and `\>`, as in Emacs.

If you only want to test at one position without scanning, call `match-ub8`. It attempts a match at `start` and returns the match end offset, or `nil` if it fails—so `ab` matches `"xab"` at `1` but not at `0`. For zero-copy searches over `mmap`-ed files or pinned buffers, `search-sap` and `match-sap` take a `system-area-pointer` instead of an octet vector, provided the underlying memory stays pinned for the duration of the call.

### Compilation options

`compile-regexp` takes keyword arguments to control syntax and matching semantics. Pass `:dialect :bre` (the default) or `:dialect :ere` to choose the grammar, and `:case-fold t` to ignore case—including non-ASCII letters, like `grep -i`. Setting `:posix t` disables GNU extensions (`\w`, `\b`, `\+`, and the like) and enables POSIX longest-match behavior; `:longest t` enables longest-match while keeping the GNU extensions. By default, input is treated as UTF-8 (`:utf8 t`), lines are delimited by byte `10` (`:line-delim`), and `^`/`$` match only the ends of the text unless `:multiline t` is set. Note that `.` matches newlines.

Patterns that fail to compile signal `cons-re:invalid-regexp` with a GNU-style error message such as `Unmatched ( or \(`.

For code that repeatedly compiles the same patterns, `cached-compile-regexp` accepts the same arguments and keeps a thread-safe cache of the 32 most recent regexps. Register vectors hold per-search mutable state, so each thread should create its own with `make-regexp-registers`.

### Scanning whole files and string sets

For bulk scanning, the library provides specialized engines beyond plain search. `make-line-dfa` and `dfa-search` quickly locate the next line in a buffer that may match, and `make-line-counter` counts matching lines directly. To search for many fixed strings at once, use `make-string-set` with `string-set-next`. The `cons-grep` source shows how these pieces fit together in practice.

### Runtime switches

Setting `CONS_RE_NO_JIT=1` disables native machine-code generation. For SIMD dispatch, all compiled tiers (`:avx512`, `:avx2`, `:swar`, `:scalar`) are selected at run time via CPUID; `CONS_RE_NO_SIMD=1` selects the portable 64-bit `:swar` tier, and `CONS_RE_SIMD=avx512|avx2|swar|scalar` forces a specific tier (useful for benchmarking or isolating bugs). From Lisp, `*regex-jit-enabled*` and `*regex-simd-backend*` / `*simd-tier*` control the same behavior.

## Tests

```sh
make test
```

The test suite runs differential test scripts in `tests/`—covering the DFA, prefiltered search, string sets, UTF-8 run scanners, and cross-tier SWAR/SIMD parity (`test-swar.lisp`)—reporting any wrong answers (which should be 0). Past bug fixes and tricky edge cases live in `test-regressions.lisp`.

`tools/gen-classes.lisp` regenerates `src/regex-tables.cl` from glibc's locale tables.

## Limitiations

## License

GPLv3 or later. See `LICENSE` for details.
