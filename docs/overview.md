# cons-re: how it hangs together

This is a high-level overview of the library for anyone interested. I'll try to
explain why each part is needed, which files make each of them, and how a regexp
gets from a string to a match. For how to call the library, see the readme.

## The short version

`cons-re` turns a pattern into one compiled regexp object. That object contains
everything needed by the matchers: bytecode for the VM, the syntax tree, machine
code from the JIT if there is any, and a prefilter that can skip most of the
text without running a matcher at all.

A standard search (`search-sap` or `search-ub8`) finds the exact leftmost match
and its capture groups in two steps: first the prefilter finds candidate start
positions using AVX-512, AVX2, or 64-bit SWAR when it can, and then the JIT or
VM tries to match at each candidate. When a caller only needs to know which
lines in a multi-line buffer match (as `cons-grep` often does), `cons-re` also
provides line-oriented bulk scanners—a lazy DFA backed by a 64-bit Glushkov
NFA, SIMD line counters, and Aho-Corasick/Teddy string sets—that skip capture
tracking and scan straight across newlines in linear time, leaving the JIT or
VM to run only on matching lines that need confirmation or exact match spans.

All matching runs directly on bytes in memory, either an octet vector or a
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

The JIT gives up on a few things (such as non-ASCII UTF-8 bytes inside character
classes, or deep backtracking) and returns "cannot decide", letting the VM run
the same match. When the JIT can prove that no match starts before some later
position, the search skips straight ahead to it.

## Bulk scanning, for grep

```mermaid
flowchart LR
    RE[["compiled-regexp"]] --> AST2(("syntax tree"))
    AST2 --> NFA["NFA<br/>regex-nfa.cl"]
    AST2 --> GL["64-bit Glushkov NFA<br/>regex-glushkov.cl"]
    NFA --> DFA["lazy line DFA<br/>regex-dfa.cl"]
    GL --> DFA
    DFA --> NEXT["next line that<br/>may match"]
    RE --> CNT["line counters<br/>regex-simd.cl"]
    RE --> SUF["suffix check<br/>regex-suffix.cl"]
    STR["fixed strings"] --> SET["string set<br/>regex-set.cl"]
    SET --> FAT["fat Teddy<br/>regex-teddy.cl"]
    NEXT --> VMJ["VM or JIT on that line<br/>for the exact match"]
```

These are separate entry points rather than stages of the single-pattern search
above, and `cons-grep` picks whichever one fits the pattern and options.

The "lazy line DFA" (`make-line-dfa` and `dfa-search` in `regex-dfa.cl`) is
built on demand from the Thompson NFA (`regex-nfa.cl`) and locates the next line
in a buffer that may match. It scans in growing windows, splitting larger
windows into four newline-aligned lanes stepped side by side to hide table
lookup latency. When a pattern contains an overlapping bounded repetition that
would cause exponential DFA state blowup—such as `a.{0,30}x` or
`(foo|bar).{0,20}(baz|qux)`, `make-line-dfa` routes directly to the 64-bit
Glushkov NFA (`make-glushkov-nfa` and `glushkov-search` in `regex-glushkov.cl`),
and `dfa-search` also falls back to it automatically if the lazy DFA ever
overflows its state table at run time.

The Glushkov NFA compiles up to 63 character positions directly from the syntax
tree into a single unboxed 64-bit state word, using right-nested unrolling for
bounded repeats so sequential advances stay on one shift and optional exits
collapse into branchless masks. Bit 63 serves as a UTF-8 bail sentinel: any
high byte reaching an armed multi-byte position triggers the same check as a
match, returning the line so `dfa-certain-p` hands only that non-ASCII line to
the exact matcher while pure-ASCII text pays zero extra branches. Like the lazy
DFA, it steps four line-aligned lanes in lockstep on larger windows, uses an
optional SIMD prefilter when the state is empty, and is immutable so worker
threads share it by pointer through `fork-line-dfa`.

For simpler patterns, the library skips automata altogether. Line counters
(`make-line-counter` in `regex-simd.cl`) count matching lines directly with SIMD
or SWAR when the regexp is a single character-set run, a bounded or unbounded
character-set run such as `[[:digit:]]{4}` or `[0-9]{2,6}`, or a single byte at
the end of a line. When every match ends with the same string, the suffix check
(`regex-suffix.cl`) locates that string and reads backwards from it with a
reverse DFA instead of trying every position on the line forward; it tracks how
many lines it rules out and backs off temporarily if it stops paying for
itself. Finally, string sets (`make-string-set`, `make-regexp-string-set`,
and `string-set-next` in `regex-set.cl`) match many fixed strings at once
through an Aho-Corasick automaton with six-lane scanning, handing medium-sized
literal sets off to the sixteen-bucket fat Teddy scanner in `regex-teddy.cl`.

## The reason for complexity

Sed and Grep have different needs from a regex engine. Serving both is the main
reason for the complexity and results in basically two different engines under
the same interface.

Grep is overwhelmingly a boolean line filter over large contiguous buffers. Most
invocations only need to know whether a line matches at all, not where the match
starts or ends, and never expose capture groups. That lets `cons-grep` scan
straight across newlines in multi-kilobyte windows with `line-dfa` (backed by
the 64-bit Glushkov NFA), bypass matching altogether with `make-line-counter`
or `string-set`, and drop down to `search-sap` only when a line needs
confirmation (non-ASCII or back-references) or exact match spans for `-o`,
`--color`, `-w`, or `-x`.

Sed has almost the opposite profile. Its central operation (`s///`) requires
exact leftmost-longest match offsets (`:longest t` or `:posix t`), capture
registers (`\1`–`\9`) for substitutions, repeated scanning within the same
line (`g`), and multi-line pattern spaces (`N`, `D`, `P` with `:multiline t`)
where newlines are ordinary characters rather than hard reset boundaries. Even
when a script only filters addresses (`/pat/d`, `/pat/p`), commands are chained
per line over a mutable pattern space, so per-match startup latency and
zero-allocation execution matter far more than 64 KiB cross-line windowing.

In practice, `cons-re` consists of two parts (or engines), one for each tool:
`cons-grep` lives in the bulk, newline-delimited scanners (`line-dfa`, Glushkov
NFA, `make-suffix-check`, `make-line-counter`, `string-set`, and
`required-string-position`), trading away start offsets and captures for
linear-time multi-lane throughput, while `cons-sed` lives in `search-sap` and
`match-sap` (prefilter, x86-64 JIT, and zero-consing VM) for exact spans,
captures, and POSIX longest-match semantics, alongside the SIMD byte kernels
(`simd-replace-u8-sap`, `simd-translit-range-sap`) for fast `s///` and `y///`
paths.

The glue between is a syntax tree which acts as an intermediate representation
(IR). I would definitely like to skip it; if someone has a suggestion for how,
let me know.

There is no dedicated AST struct or file for it. The syntax tree is just nested
Lisp lists tagged with keywords (`:seq`, `:alt`, `:group`, `:repeat`, `:char`,
`:any`, `:set`, `:syntax`, `:not-syntax`, `:assert`, `:backref`, and
`:empty`). `parse-regexp` in `regex-parse.cl` builds it from the pattern's
character codes, and `compile-regexp` stores the resulting tree in the `ast`
slot (`re-ast`) of `compiled-regexp` (defined in `regex.cl`).

If `cons-re` only had a single backtracking VM, `regex-parse.cl` could emit
bytecode directly in one pass and skip the tree. The tree is kept because one
parsed pattern feeds several different backends, some of them lazily long after
`compile-regexp` returns:

- Dialect isolation happens once: all BRE vs. ERE vs. `--posix` rules (backslash
  escaping, anchor context, interval syntax, and GNU extensions) are resolved in
  `regex-parse.cl`, so nothing downstream has to care which syntax the user
  typed.

- Multiple engines compile from the same tree. `regex-compile.cl` lowers
  `re-ast` into 32-bit VM bytecode and `%lead-run`; `regex-nfa.cl` compiles
  `re-ast` into the Thompson NFA; `regex-glushkov.cl` compiles `re-ast` via
  Berry–Sethi with right-nested `{m,n}` unrolling; and `regex-set.cl` inspects
  `re-ast` (`unwrap-top-alt`) to extract multi-literal string sets. None of the
  bulk scanners (`line-dfa`, Glushkov, `string-set`) are built during
  `compile-regexp` unless the caller asks for them, so keeping `re-ast` avoids
  re-parsing the pattern string.

- Tree transforms and structural analysis are trivial on s-expressions and ugly
  on bytecode. Reversing a pattern for backward DFAs (`%reversed` in
  `regex-nfa.cl`) is a ten-line recursive walk over `re-ast`. The same goes for
  `first-set`, `:literal` / `:lead-cs-literal` / `:teddy` prefilters,
  `required-codes`, `build-eol-suffix`, `%set-run-counter`, `regexp-repeats-p`,
  `regexp-every-line-p`, and `glushkov-preferred-p`. Recovering nested
  alternations, bounded repeats, or reversed sequences from flattened VM jumps
  and counter opcodes would be more code and more fragile.

In short, `re-ast` is the shared IR of the library. It is relatively small to
build (plain cons cells), cheap to keep on `compiled-regexp`, and keeps the VM,
prefilters, lazy DFA, backward DFAs, Glushkov NFA, and string sets decoupled
from each other and from BRE/ERE syntax.

I am not overly happy about walking ASTs, but I am not sure how otherwise to
decouple these things. It is a classical compiler technique, which I have never
been particularly fond of; if you have a better IR in mind, I am open to
suggestions.

## Files, by part

You will find the package, exports, and compile-time AVX-512BW feature check in
`packages.cl`. Error conditions and UTF-8 decoding are in `base.cl`, and
bit-counting helpers (`fpopcount`, `ftzcnt`) are in `popcount.cl`. Core engine
types—opcodes, charsets, `ascii-set`, `re-prefilter`, `compiled-regexp`, and
`cached-compile-regexp`—are defined in `regex.cl`, alongside
`regex-tables.cl`, which holds the non-ASCII character class tables generated
from glibc by `tools/gen-classes.lisp` (do not edit it by hand).

The front end in `regex-parse.cl` parses BRE and ERE patterns with GNU
extensions into a syntax tree. `compile-regexp` in `regex-compile.cl` first
lowers that tree into 32-bit bytecode (`re-ops`) and constants (`re-consts`),
collapsing mutually exclusive greedy loops into non-backtracking skip
instructions, and then calls `regex-prefilter.cl` to populate the
`compiled-regexp` metadata. `regex-prefilter.cl` analyzes the syntax tree to
build the fastmap, pick a prefilter, find required literals, and detect
end-of-line suffixes, and inspects the compiled bytecode to recognize
single-run charset patterns.

All low-level vectorized memory operations live in `regex-simd.cl`: forward and
backward byte, literal, nibble-LUT, and Teddy searches, byte counting, in-place
byte replacement and swapping (`simd-replace-u8-sap`, `simd-swap-u8-sap`), range
transliteration, bit-parallel leading-charset run filtering
(`simd-find-lead-byte-sap-forward`), bulk Keiser–Lemire UTF-8 validation
(`utf8-valid-end` and `utf8-valid-sap-p`, with ASCII fast-skip),
`prefilter-candidate-sap`, and the line counters. Every kernel emits all
compiled tiers (`:avx512`, `:avx2`, `:swar`, `:scalar`) at compile time (a place
where Lisp macros come in handy). The dispatch is done at run time after CPUID
probe.

On x86-64 Linux, `regex-jit.cl` emits native machine code directly into
executable pages and invokes it through a custom SBCL VOP. `regex-vm.cl`
provides the zero-consing backtracking VM that defines the reference semantics,
along with `search-sap`, `match-sap`, `search-ub8`, `match-ub8`, and
`required-string-position`.

The bulk of the line-oriented automata lives in four files: `regex-nfa.cl`
builds the Thompson NFA, `regex-glushkov.cl` compiles and runs the 64-bit
bit-parallel Glushkov NFA, `regex-dfa.cl` implements the lazy line DFA
(coordinating both automata), and `regex-suffix.cl` implements the reverse-DFA
suffix filter. Multi-string matching is split between `regex-teddy.cl` (fat
Teddy) and `regex-set.cl` (Aho-Corasick string sets).

For inspection and debugging, `regex-disasm.cl` provides `disassemble-regexp`,
which prints a compiled regexp's bytecode and metadata as text.

For the exact details of load order, see `cons-re.asd`.

## Various details

Prefilters come in several kinds: `:literal`, `:lead-cs-literal`, `:teddy`,
`:bol`, `:byte`, `:bytes2`, `:bytes4`, `:ascii-lut`, and `:none` (which falls
back to the fastmap). A prefilter is chosen in `regex-prefilter.cl` and executed
by `prefilter-candidate-sap` in `regex-simd.cl`. The `:lead-cs-literal`
prefilter covers both unbounded runs (`[a-z]+=`, `\b[a-z]+ing\b`) and bounded
runs (`[a-z]{20}x`, `[a-z]{3,20}x`) followed by a literal; when the trailing
literal is a single byte, `simd-find-lead-byte-sap-forward` fuses the byte
search and leading-charset run check into a branchless bit-parallel doubling
filter with cross-block run tracking across AVX-512, AVX2, and 64-bit SWAR so
non-matching candidates never drop into scalar verification.

SIMD backend selection happens at run time rather than compile time. All
available paths (`:avx512`, `:avx2`, `:swar`, `:scalar`) are compiled into the
image, and the active path is detected via CPUID, cached in `*simd-tier*`, and
reset on SBCL save/init hooks so saved cores remain portable across CPUs. Setting
`CONS_RE_NO_SIMD=1` selects the portable 64-bit `:swar` path,
`CONS_RE_SIMD=avx512|avx2|swar|scalar` forces a specific path, and
`CONS_RE_NO_JIT=1` disables native code generation. From Lisp,
`*regex-simd-backend*` and `*regex-jit-enabled*` control the same behavior.

The backtracking VM in `regex-vm.cl` is assembled from macros rather than
separate helper calls. `with-vm-state`, `with-vm-stack`, `with-vm-characters`,
`with-vm-strings`, `with-vm-conditions`, `with-vm-results`, and `vm-dispatch`
are stitched together by `vm-body` into a single function body inlined into
`%match-in-sap-raw`, allowing all local functions to share the matcher's state
variables without call overhead or heap allocation.

The `tests/` directory contains one test file per subsystem. Rather than
checking only a handful of fixed examples, the suite compares engines against
each other: DFA against VM, prefiltered search against unprefiltered search, and
AVX-512, AVX2, and SWAR kernels against the scalar reference—across thousands of
generated patterns and inputs.
