# cons-re: how it hangs together

This is a map of the library for someone who is about to read the source. It
says what the parts are, which files make each of them, and how a regexp gets
from a string to a match. For how to call the library, see the readme.

## The short version

`cons-re` turns a pattern into one compiled regexp object. That object carries
everything needed by the matchers: bytecode for the VM, the syntax tree, machine
code from the JIT if there is any, and a prefilter that can skip most of the
text without running a matcher at all.

A search works in two steps. First the prefilter finds a place where a match
could start, using SIMD when it can. Then the JIT code or, if there is none, the
VM, tries to match at that place. Bulk scanning of whole files (what `cons-grep`
does) is done in a different way: a lazy DFA finds the next matching line, and
the VM or JIT runs only on that line, if the caller asks for the exact match and
its groups.

All matching is on bytes in memory, through an octet vector or a
`system-area-pointer`. Nothing is copied, so a memory-mapped file is searched
in place.

## From pattern to compiled regexp

```mermaid
flowchart LR
    P["pattern string<br/>or octets"] --> PARSE["parse<br/>regex-parse.cl"]
    PARSE --> AST(("syntax<br/>tree"))
    AST --> GEN["generate bytecode<br/>regex-compile.cl"]
    AST --> ANA["analyze<br/>regex-prefilter.cl"]
    GEN --> OPS["bytecode and<br/>constants"]
    ANA --> PF["fastmap, prefilter,<br/>required string"]
    OPS --> JIT["emit x86-64 code<br/>regex-jit.cl"]
    OPS --> CR[["compiled-regexp<br/>regex.cl"]]
    PF --> CR
    JIT --> CR
    AST --> CR
```

`compile-regexp` in `regex-compile.cl` runs these steps in order and fills in
one `compiled-regexp` structure (defined in `regex.cl`).

## From compiled regexp to a match

```mermaid
flowchart TD
    S["search-sap / search-ub8<br/>regex-vm.cl"] --> REQ{"required string<br/>missing?"}
    REQ -- yes --> NONE["no match"]
    REQ -- no --> KIND{"does the regexp<br/>have a prefilter?"}
    KIND -- yes --> CAND["prefilter-candidate-sap<br/>regex-simd.cl"]
    KIND -- no --> FM["fastmap: one byte at a time<br/>regex-prefilter.cl"]
    CAND --> TRY["try a match at<br/>the candidate"]
    FM --> TRY
    TRY --> HAVEJIT{"machine code<br/>for it?"}
    HAVEJIT -- yes --> RUNJIT["JIT code<br/>regex-jit.cl"]
    HAVEJIT -- no --> RUNVM["backtracking VM<br/>regex-vm.cl"]
    RUNJIT -- "cannot decide" --> RUNVM
    RUNJIT --> RES{"match?"}
    RUNVM --> RES
    RES -- yes --> DONE["start and registers"]
    RES -- no --> CAND
```

The JIT gives up on a few things (it answers "cannot decide"), and then the VM
runs the same match. When the JIT finds that no match can start before some
position, the search skips ahead to it.

## Bulk scanning, for grep

```mermaid
flowchart LR
    RE[["compiled-regexp"]] --> AST2(("syntax tree"))
    AST2 --> NFA["NFA<br/>regex-nfa.cl"]
    NFA --> DFA["lazy line DFA<br/>regex-dfa.cl"]
    DFA --> NEXT["next line that<br/>may match"]
    RE --> CNT["line counters<br/>regex-simd.cl"]
    RE --> SUF["suffix check<br/>regex-suffix.cl"]
    STR["fixed strings"] --> SET["string set<br/>regex-set.cl"]
    SET --> FAT["fat Teddy<br/>regex-teddy.cl"]
    NEXT --> VMJ["VM or JIT on that line<br/>for the exact match"]
```

These are separate entry points, not steps of the one search above:

- **Line DFA** (`make-line-dfa`, `dfa-search`). It is built lazily from the NFA
  and tells which line in a buffer may match next.
- **Line counters** (`make-line-counter`). For regexps that are one run of
  bytes of a set, or end in a byte, matching lines are counted with SIMD and
  no matcher runs at all.
- **Suffix check.** Where every match ends with the same string, a line is
  settled by finding that string and reading backwards from it with a DFA,
  instead of trying every position of the line forwards. It watches how many
  lines it rules out, and stops running for a while if it is not worth it.
- **String sets** (`make-string-set`, `string-set-next`). Many fixed strings
  at once, with an Aho-Corasick automaton. A set with too many strings for the
  prefilter's Teddy goes to the fat Teddy of sixteen buckets.

## Files, by part

**Package and helpers**: `packages.cl`, `base.cl`, `popcount.cl`
- The package, exports, and the AVX-512 feature check.
- The error condition, UTF-8 decoding, `fpopcount` and `ftzcnt`.

**The engine data**: `regex.cl`, `regex-tables.cl`
- Opcodes, charsets, the `compiled-regexp` structure, and the `ascii-set` type.
- `regex-tables.cl` holds the character class tables. It is written by
  `tools/gen-classes.lisp` from glibc, so do not edit it by hand.

**Front end**: `regex-parse.cl`
- The BRE and ERE parser, with the GNU extensions, to a syntax tree.

**Code generation**: `regex-compile.cl`
- Syntax tree to bytecode and constants.
- `compile-regexp` and `cached-compile-regexp`.

**Analysis and prefilters**: `regex-prefilter.cl`
- The bytes a match can begin with, the choice of prefilter, and the required
  string.
- The charset runs and the end-of-line suffix.

**SIMD kernels**: `regex-simd.cl`
- Search, count and replace over a pointer, with AVX-512, AVX2 or scalar code.
  The backend is chosen when the file is compiled.
- `prefilter-candidate-sap`, which turns the chosen prefilter into the next
  place to try, and the line counters.

**Machine code**: `regex-jit.cl`
- The x86-64 code emitter. Only on x86-64 Linux.

**Matcher**: `regex-vm.cl`
- The backtracking VM, `search-sap`, `match-sap`, and the `search-ub8` entry
  points.

**Automata**: `regex-nfa.cl`, `regex-dfa.cl`, `regex-suffix.cl`
- The NFA, the lazy line DFA, and the suffix check.

**Many strings**: `regex-set.cl`, `regex-teddy.cl`
- The string set and the fat Teddy.

**Debugging**: `regex-disasm.cl`
- `disassemble-regexp`, which shows a compiled regexp as text.

The files load one after the other, in this order: `packages`, `popcount`,
`base`, `regex-tables`, `regex`, `regex-parse`, `regex-compile`,
`regex-prefilter`, `regex-disasm`, `regex-simd`, `regex-jit`, `regex-vm`,
`regex-nfa`, `regex-dfa`, `regex-teddy`, `regex-set`, `regex-suffix`.

## Things that are easy to miss

- **Prefilter kinds.** `:literal`, `:lead-cs-literal` (a run of a set, then a
  string), `:teddy` (a choice between a few strings), `:bol`, the byte
  searches (`:byte`, `:bytes2`, `:bytes4`), `:ascii-lut`, and `:none`, which
  means the fastmap is used. They are all made in `regex-prefilter.cl` and run
  by `prefilter-candidate-sap` in `regex-simd.cl`.
- **Which SIMD backend.** All compiled tiers (`:avx512`, `:avx2`, `:swar`,
  `:scalar`) are emitted at compile time in `regex-simd.cl` and selected at
  run time via CPUID (cached in `*simd-tier*` and cleared on save/init hooks).
  `CONS_RE_NO_SIMD=1` selects `:swar`, `CONS_RE_SIMD=avx512|avx2|swar|scalar`
  forces a specific tier, `CONS_RE_NO_JIT=1` turns off the JIT, and
  `*regex-simd-backend*` / `*regex-jit-enabled*` do the same from Lisp.
- **The VM is made from macros.** `with-vm-state`, `with-vm-stack`,
  `with-vm-characters`, `with-vm-strings`, `with-vm-conditions`,
  `with-vm-results` and `vm-dispatch` are joined by `vm-body` into one
  function body, which `%match-in-sap-raw` inlines. The matcher's variables
  are shared by all the local functions, so it is one big function and not a
  set of calls.
- **The tests.** `tests/` has one file per area. Run all with `make test`.
  They check one engine against another, or against a plain reference search,
  on random patterns and text.
