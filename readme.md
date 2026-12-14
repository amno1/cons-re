# cons-rg

A regexp engine for Common Lisp (SBCL) that matches POSIX basic and extended
regular expressions, with the GNU extensions, over octets. It was written for
[grep and sed in consutils](https://github.com/amno1/consutils), and has no
dependency on them. It has nothing to do with ripgrep: `rg` is just short for
regexp.

## Features

- BRE and ERE, GNU syntax or strict POSIX, leftmost-longest or leftmost-first
  matching, case folding, back-references and capture groups.
- Matches bytes in memory, through a system-area-pointer or an octet vector,
  so a file can be mapped and searched without being copied.
- UTF-8 aware, with the POSIX character classes taken from glibc's C.UTF-8.
- Several engines behind one interface: a backtracking matcher, an NFA and a
  lazy DFA that can tell which lines may match, and for x86-64 a JIT that
  makes machine code from the regexp.
- Prefilters that look for the rarest bytes or a required string first, with
  AVX2 and AVX-512 where the CPU has them, and a set matcher (Teddy) for many
  strings at once.

## Requirements

- SBCL on x86-64 with `sb-simd`. The JIT and the SIMD code are for x86-64
  Linux; elsewhere the engine falls back to the portable matchers.
- [character-classes](https://github.com/amno1/character-classes).

## Loading

Put this directory and `character-classes` where ASDF finds them, and:

```lisp
(asdf:load-system :cons-rg)
```

## Example

```lisp
(let* ((re (cons-rg:compile-regexp "(b+)c" :dialect :ere))
       (registers (cons-rg:make-regexp-registers re))
       (text (sb-ext:string-to-octets "aabbbcc"))
       (end (length text)))
  ;; where the first match begins, and the registers: the match start and end,
  ;; then the start and end of the first group
  (values (cons-rg:search-ub8 re text 0 end 0 end end registers)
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

The three scripts in `tests/` compare the DFA, the search with its
prefilters, and the string sets with the plain matcher on random patterns and
lines, and each reports the number of wrong answers, which should be 0.

`tools/gen-classes.lisp` writes `src/regex-tables.cl` from the locale tables
of glibc.

## License

GPLv3 or later, see `LICENSE`.
