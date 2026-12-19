# cons-re

A regexp engine for Common Lisp (SBCL) that matches POSIX basic and extended
regular expressions, with the GNU extensions.  It was written for `cons-grep`
and `cons-sed`, and needs only `sb-simd` and `character-classes`.  It is
written with heavy help by LLM, however the code is human reviewed, edited,
transformed and again inputed into LLMs, reviewed again, until the human author
was happy with the result.

## Features

- BRE and ERE, in GNU syntax or strict POSIX (`:posix`), with the longest
  match on request (`:longest`), case folding, back-references and groups.
- Matching is done in memory, through a system-area-pointer or an octet vector,
  so a file can be mapped and searched without being copied.
- UTF-8 aware, with the POSIX character classes taken from glibc's C.UTF-8.
- Several engines behind one interface: a matcher in Lisp, an NFA, a DFA that
  can tell which lines may match, and a JIT that makes machine code from the
  regexp.
- Prefilters that look for the rarest bytes or a required string first, with
  AVX2 and AVX-512 when available, and a set matcher (Teddy) for many strings at
  once.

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

## Using it

cons-re is a library: it finds a regular expression in bytes. If you want a
command, `cons-grep` and `cons-sed` are clones of GNU `grep` and GNU `sed` built
on it. The rest of this section is for Lisp programs.

### Compile, then search

```lisp
(defparameter *re* (cons-re:compile-regexp "(b+)c" :dialect :ere))
(defparameter *registers* (cons-re:make-regexp-registers *re*))
(defparameter *text* (sb-ext:string-to-octets "aabbbcc"))

(let ((end (length *text*)))
  (cons-re:search-ub8 *re* *text* 0 end 0 end end *registers*))
;; => 2, and *registers* is #(2 6 2 5)
```

`search-ub8` returns where the first match begins, or `nil`. The registers
come in pairs, the start and end of the match, then those of each group in
turn. Unmatched group in the match has -1 in both registers.

Everything is a byte offset into the octets, not a character index. The text is
UTF-8 unless you pass `:utf8 nil`. In that case, a character is a byte.  To
search a string, turn it into octets first.

The arguments after the regexp and the text are `start limit beg end stop
registers`:

- `start` and `limit` are the first and last place to try a match from. The
  search goes forward when `start <= limit`, and backward, to the last match
  start there is, when `start > limit`.
- `beg` and `end` are where the text begins and ends, for `^`, `$` and
  `\b`. `stop` is where a match may reach, and may be less than `end`. Text
  from `stop` to `end` is only looked at for `\b`, `\<` and `\>`, as in Emacs.
- `match-in-ub8` does not search.  It tries to match only at `start`, and
  returns where the match ends, or -1 if there is none there.  For example,
  `ab` matches in `xab` at 1 but not at 0.
- `search-sap` and `match-in-sap` take a system-area-pointer in place of the
  octets, so a mapped file is searched where it is. The memory must stay put
  while they run.

### The keywords of `compile-regexp`

- `:dialect` is `:bre` (the default) or `:ere`.
- `:case-fold` ignores case, as `grep -i` does, also for the letters beyond
  ASCII.
- `:posix` turns the GNU extras (`\w`, `\b`, `\+` and the like) off and takes
  the longest match; `:longest` takes the longest match and keeps the rest.
- `:line-delim` is the byte that ends a line, newline by default, for `^` and
  `$` and for the line scanners. `:multiline` lets `^` and `$` match at every
  line, not only at the ends of the text.
- `:utf8` is true by default.

A pattern that cannot be compiled signals `cons-re:invalid-regexp`, with a
message like that of GNU, for example `Unmatched ( or \(`.  Note that `.`
matches a newline.

`cached-compile-regexp` takes the same arguments and keeps the last 32
regexps, for a program that compiles the same pattern again and again. It is
safe to call from several threads.  A register vector is for one search at a
time, so a thread should make its own.

### Many lines, many strings

For whole files the library has more than a search:

- `make-line-dfa` and `dfa-search` find the first line that may match, quickly,
  in a buffer of lines. `make-line-counter` counts the matching lines.
- `make-string-set` and `string-set-next` find any of many fixed strings at
  once.

They are what `cons-grep` is made of; its source shows how they fit
together.

### Switches

- `CONS_RE_NO_JIT=1` turns the machine code off, and `CONS_RE_NO_SIMD=1` the
  AVX2 and AVX-512 code. Both are for finding out whether a wrong answer comes
  from them, and for slow or odd CPUs.
- The `*regex-jit-enabled*` and `*regex-simd-backend*` variables do the same
  from Lisp.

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
