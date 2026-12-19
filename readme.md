# cons-re

A regexp engine for Common Lisp (SBCL) that matches POSIX basic and extended
regular expressions, with the GNU extensions. It was written for the grep and sed that go with
consutils, and has no dependency on them. This is done with heavy help by LLM,
however the code is human reviewed, edited, transformed and again inputed into
LLMs, reviewed again, until the human author was happy with the result.

## Features

- BRE and ERE, in GNU syntax or strict POSIX (`:posix`), with the longest
  match on request (`:longest`), case folding, back-references and groups.
- Matches bytes in memory, through a system-area-pointer or an octet vector,
  so a file can be mapped and searched without being copied.
- UTF-8 aware, with the POSIX character classes taken from glibc's C.UTF-8.
- Several engines behind one interface: a matcher in Lisp, an NFA, a DFA that
  can tell which lines may match, and a JIT that makes machine code from the
  regexp.
- Prefilters that look for the rarest bytes or a required string first, with
  AVX2 and AVX-512 where the CPU has them, and a set matcher (Teddy) for many
  strings at once.

## Requirements

- SBCL on x86-64 Linux, with `sb-simd`. The JIT and the SIMD code are for
  that platform only. I am happy to get patches for other platforms.
  The AVX-512 code is used only where SBCL has the mask operations (the
  sbcl-512 fork); stock SBCL uses AVX2, or scalar code without it.
- The `character-classes` library.

## Loading

Clone this directory and `character-classes` where ASDF can find them, and:

```lisp
(asdf:load-system :cons-re)
```

## Example

```lisp
(let* ((re (cons-re:compile-regexp "(b+)c" :dialect :ere))
       (registers (cons-re:make-regexp-registers re))
       (text (sb-ext:string-to-octets "aabbbcc"))
       (end (length text)))
  ;; where the first match begins, and the registers: the match start and end,
  ;; then the start and end of the first group
  (values (cons-re:search-ub8 re text 0 end 0 end end registers)
          registers))
;; => 2, #(2 6 2 5)
```

`compile-regexp` takes a pattern (a string or octets) and the keywords
`:dialect` (`:bre` or `:ere`), `:case-fold`, `:posix`, `:utf8`, `:longest`,
`:line-delim` and `:multiline`. `search-sap` and `search-ub8` find the first
match from a position, and `match-in-sap` and `match-in-ub8` match at one.

## Tests

```sh
make test
```

Four scripts in `tests/` compare the DFA, the search with its prefilters, the
string sets and the scanners of UTF-8 runs with the plain matcher on random
patterns and lines, and each reports the number of wrong answers, which should
be 0.  `test-regressions.lisp` holds cases that once gave a wrong answer.

`tools/gen-classes.lisp` writes `src/regex-tables.cl` from the locale tables
of glibc.

## License

GPLv3 or later, see `LICENSE`.
