Open questions about cons-re, to look into later.

## Check the slowdown from saving a group only once (2026-12-26)

Commit d54d43f, "Save a group only once until there is a newer choice".

### The matcher in Lisp is about 10% slower on (a|b)*c

The case is `(a|b)*c` (ERE) on 3000 random `a`/`b` characters and a final `c`,
searched 300 times with `CONS_RE_NO_JIT=1` on sbcl-512 (Ryzen AI 9 365).

| 3000 searches, `perf stat` | before | after |
|----------------------------|--------|-------|
| instructions               | 2968.8M | 2973.4M |
| cycles                     | 638M | 695M |
| branch misses              | 4.43M | 4.43M |

The median time of 300 searches went from 32.2 to 35.4 ms. Native code got
faster on the same case, 2.8 to 2.3 ms.

A guess that has not been checked is that the compiled matcher only landed
differently in memory. To test it, keep the new comparison in `save-register`
but let it never be true. If that is as slow, the cause is the layout, and if
not, it is the skipping itself.

### `"([^"\\]|\\.)*\\?"` on a long quoted line looked 12-17% slower

This one never reaches the new code, as no choice is open before the group.

- Native code: placement only. Padding the code with no-ops moved the timing by
  16%, and the ranges before and after the commit were the same (935-1058M and
  941-1106M cycles).
- Matcher in Lisp: 3013M instructions both before and after, but 540M and then
  635M cycles. Probably placement too, not checked.

### Small native cases slower than before the whole series (from fee3ad8)

`([0-9]+)-([0-9]+)` 6%, `(a|aa)*c` 8% and `[a-z]*[0-9]` 4%. These were not
tested with padding, so placement is not ruled out or shown for them.
