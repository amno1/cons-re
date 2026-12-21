# cons-re

A regular expression engine for Common Lisp (SBCL) implementing POSIX Basic and Extended Regular Expressions (BRE and ERE) with GNU extensions. It was written to power `cons-grep` and `cons-sed`, and depends only on `sb-simd` (built-in) and `[character-classes](https://github.com/amno1/character-classes)`.

This library was developed with heavy assistance from multiple LLMs, then reviewed, edited, refactored, and iterated on by hand, and the cycle repeated several times, until it met the author's standards. It started its life as part of `conslib` to drive `consutils` - a Common Lisp clones of GNU coreutils, but it was later factored out as a standalone library so it can be used independently.

## Overview

`cons-re` supports BRE and ERE in either GNU syntax or strict POSIX mode (`:posix`), with optional longest-match semantics (`:longest`), case folding, capture groups, and back-references. It is UTF-8 aware and uses POSIX character class tables generated from glibc's `C.UTF-8` locale.

Matching operates directly on bytes in memory—through either an octet vector or a `system-area-pointer` so files can be memory-mapped and searched in place without copying.

Like other modern regex engines, this is a combination of different techniques: a zero-consing bytecode VM in Lisp, a Thompson NFA, a lazy line DFA, a 64-bit bit-parallel Glushkov NFA, and an x86-64 JIT compiler. Prefilters scan ahead for rare bytes, required literals, bounded or unbounded leading character-class runs, and multi-literal alternations (Teddy) using AVX-512, AVX2, or portable 64-bit SWAR kernels.

For more details about the architecture and the source, wich files make up each part and flowcharts of how a search runs, see [docs/overview.md](docs/overview.md).

## Requirements and loading

`cons-re` targets SBCL with `sb-simd`. You will also need `[character-classes](https://github.com/amno1/character-classes)` library. All compiled SIMD and SWAR kernels are emitted into the binary and selected at run time via CPUID: AVX-512 is used when SBCL provides AVX-512BW mask operations (as in the `[sbcl-512](https://github.com/amno1/sbcl/actions)` fork), stock SBCL on x86-64 uses AVX2. Builds without SIMD fall back to portable 64-bit SWAR on little-endian hosts (or scalar code otherwise). The native JIT compiler is currently x86-64 Linux only; other platforms fall back to the Lisp VM (much slower). Patches for other architectures are welcome.

Clone this repository and `character-classes` somewhere ASDF can find them, then load the system:

```lisp
(asdf:load-system :cons-re)
```

## Using cons-re

`cons-re` is a library for matching regular expressions against raw bytes in Common Lisp programs. If you want command-line utilities or REPL-friendly functions, use `cons-grep` and `cons-sed`. Those are clones of GNU `grep` and GNU `sed` built on top of it, designed to be compiled and used both from Lisp programs and as standalone utilities. You probably do not want to use `cons-re` directly unless you are building a search tool of your own.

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

After the compiled regexp and the buffer, `search-ub8` takes `start limit beg end stop registers`. The search looks for a match starting between start and limit (inclusive), scanning forward when start <= limit and backward to find the rightmost match when start > limit. The `beg` and `end` bounds mark the edges of the text for anchors such as `^`, `$`, and `\b`. A match cannot extend past `stop`, which may be less than `end`; any bytes between `stop` and `end` are inspected only as lookahead context for `\b`, `\<`, and `\>`, as in Emacs.

If you only want to test at one position without scanning, call `match-ub8`. It attempts a match at `start` and returns the match end offset, or `nil` if it fails—so `ab` matches `"xab"` at `1` but not at `0`. For zero-copy searches over `mmap`-ed files or pinned buffers, `search-sap` and `match-sap` take a `system-area-pointer` instead of an octet vector, provided the underlying memory stays pinned for the duration of the call.

### Compilation options

`compile-regexp` takes keyword arguments to control syntax and matching semantics. Pass `:dialect :bre` (the default) or `:dialect :ere` to choose the grammar, and `:case-fold t` to ignore case—including non-ASCII letters, like `grep -i`. Setting `:posix t` disables GNU extensions (`\w`, `\b`, `\+`, and the like) and enables POSIX longest-match behavior; `:longest t` enables longest-match while keeping the GNU extensions. By default, input is treated as UTF-8 (`:utf8 t`), lines are delimited by byte `10` (`:line-delim`), and `^`/`$` match only the ends of the text unless `:multiline t` is set. Note that `.` matches newlines.

Patterns that fail to compile signal `cons-re:invalid-regexp` with a GNU-style error message such as `Unmatched ( or \(`.

For code that repeatedly compiles the same patterns, `cached-compile-regexp` accepts the same arguments and keeps a thread-safe cache of the 32 most recent regexps. Register vectors hold per-search mutable state, so each thread should create its own with `make-regexp-registers`.

### Scanning whole files and string sets

For bulk scanning, the library provides specialized engines beyond plain search. `make-line-dfa` and `dfa-search` quickly locate the next line in a buffer that may match, automatically switching to the 64-bit bit-parallel Glushkov NFA (`make-glushkov-nfa` / `glushkov-search`) for patterns with DFA-exploding bounded repeats or whenever the lazy state table overflows; `fork-line-dfa` clones per-thread DFA state while sharing the immutable Glushkov tables. For single-set runs or end-of-line bytes, `make-line-counter` counts matching lines directly without invoking a matcher, and `make-suffix-check` filters lines backwards from a required trailing string. To search for many fixed strings at once, use `make-string-set` (or `make-regexp-string-set`) with `string-set-search` and `string-set-next`. The `cons-grep` source shows how these pieces fit together in practice.

### Runtime switches

Setting `CONS_RE_NO_JIT=1` disables native machine-code generation. For SIMD dispatch, all compiled paths (`:avx512`, `:avx2`, `:swar`, `:scalar`) are selected at run time via CPUID; `CONS_RE_NO_SIMD=1` selects the portable 64-bit `:swar` path, and `CONS_RE_SIMD=avx512|avx2|swar|scalar` forces a specific path (useful for benchmarking or isolating bugs). From Lisp, `*regex-jit-enabled*` and `*regex-simd-backend*` / `*simd-tier*` control the same behavior.

## Tests

```sh
make test
```

The test suite in `tests/` covers the DFA, prefiltered search, string sets, UTF-8 run scanners, and cross-tier SWAR/SIMD parity (`test-swar.lisp`), reporting any wrong answers (which should be 0). Bug fixes and tricky edge cases are in `test-regressions.lisp`.

`tools/gen-classes.lisp` regenerates `src/regex-tables.cl` from glibc's locale tables.

## Limitations

`cons-re` is specific to SBCL (relying on `sb-simd`, `sb-sys` pointers, `sb-alien`, and `sb-thread`) rather than portable Common Lisp, and its native JIT compiler currently supports only x86-64 Linux. Non-ASCII character class membership is compiled statically from glibc's `C.UTF-8` locale tables instead of consulting arbitrary runtime locales, and POSIX locale-dependent bracket features such as collating symbols (`[.ch.]`) and equivalence classes (`[=a=]`) are not implemented. The bulk line scanners (`line-dfa`, `glushkov-nfa`, and `string-set`) assume newline (`10`) line delimiters, and the Glushkov NFA handles non-nullable patterns up to 63 positions without back-references or assertions other than terminal `$`; patterns outside those limits fall back transparently to the lazy DFA or backtracking engine.

## License

GPLv3 or later. See `LICENSE` for details.
