import bsW.Refines
import bsW.EndToEnd

/-!
# `bsW`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`; the callers are `bsPutUInt32`,
`bsPutUChar`, `sendMTFValues` and `BZ2_compressBlock`) steps over its `.call "bsW"` node, which
its `env` binds to `fn.callee (env X)`, that is to `sem X`, with:
* `bsW_refines` (L2, `Refines.lean`): the Oracle's writer of the C's state (`writer`: the bytes
  `zbits[0..numZ)` and the top `bsLive` bits of `bsBuff`) becomes `writeBits n v` of what it was;
* `bsW_spec` (L4, `EndToEnd.lean`): the bits of that state, in the Spec's bit order, gain the
  low `n` bits of `v`, most significant first.

Both keep what the next call needs (`Fields`, `Bytes`, `bsLive ≤ 32`, the bits of `bsBuff` below
the live ones zero) and say what changed (`Frame` with `Written`), so calls chain.
-/
