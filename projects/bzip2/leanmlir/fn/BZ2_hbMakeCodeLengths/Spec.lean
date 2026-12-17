import BZ2_hbMakeCodeLengths.Refines
import BZ2_hbMakeCodeLengths.EndToEnd

/-!
# `BZ2_hbMakeCodeLengths`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`) steps over its
`.call "BZ2_hbMakeCodeLengths"` node, which its `env` binds to `fn.callee (env X)`, that is to
`sem X`, with:
* `hbMakeCodeLengths_refines` (L2, `Refines.lean`): `len[0..alphaSize)` becomes the low bytes of
  the Oracle's `makeCodeLengths F maxLen` of the counts `F` at `freq`, when
  `2 ≤ alphaSize ≤ 258`, the counts add up to at most `2^22` and `15 ≤ maxLen < 2^31`;
* `hbMakeCodeLengths_spec` (L4, `EndToEnd.lean`): with `maxLen = 17`, as `sendMTFValues` passes
  it (`compress.c:450-451`), those are `alphaSize` lengths in `1..17` making a complete prefix
  code (the Spec's `Huffman.Complete`).

Both say what else the run changes (`Out`): nothing but `len[0..alphaSize)` and the three local
arrays it allocates (block ids `s.alloc.nextFreeBlock + 0..2`).
-/
