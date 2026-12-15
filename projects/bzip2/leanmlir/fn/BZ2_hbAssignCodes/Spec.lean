import BZ2_hbAssignCodes.Refines
import BZ2_hbAssignCodes.EndToEnd

/-!
# `BZ2_hbAssignCodes`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`) steps over its `.call "BZ2_hbAssignCodes"`
node, which its `env` binds to `fn.callee (env X)`, that is to `sem X`, with:
* `hbAssignCodes_refines` (L2, `Refines.lean`): `code[0..alphaSize)` becomes the Oracle's
  `assignCodes` of `length[0..alphaSize)`, when `maxLen ≤ 20` and every one of those lengths is
  in `[minLen, maxLen]`;
* `hbAssignCodes_spec` (L4, `EndToEnd.lean`): with `minLen`/`maxLen` the least and greatest
  length, as `sendMTFValues` passes them, those are the Spec's `Huffman.code`s.

Both allow `code` and `length` anywhere in live blocks, also in one block (`s->code[t]` and
`s->len[t]` of an `EState`), as long as the two regions do not overlap.
-/
