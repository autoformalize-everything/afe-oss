import BZ2_hbCreateDecodeTables.Refines
import BZ2_hbCreateDecodeTables.EndToEnd

/-!
# `BZ2_hbCreateDecodeTables`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`) steps over its
`.call "BZ2_hbCreateDecodeTables"` node, which its `env` binds to `fn.callee (env X)`, that is to
`sem X`, with:
* `hbCreateDecodeTables_refines` (L2, `Refines.lean`): `limit[0..23)`, `base[0..23)` and
  `perm[0..nPerm)` become the Oracle's `createDecodeTables` of `length[0..alphaSize)`, `minLen`
  and `maxLen`, when the lengths are at most 21, `alphaSize ≤ 258`, `minLen` and `maxLen` are
  non-negative `Int32`s with `minLen + 1 < 2^31`, and `maxLen ≤ 21` (if `minLen ≤ maxLen`);
* `hbCreateDecodeTables_spec` (L4, `EndToEnd.lean`): with lengths in `1..20` and
  `minLen`/`maxLen` the least and greatest length, as `BZ2_decompress` passes them
  (`decompress.c:339-352`), those are the Spec's `Huffman.limit`, `Huffman.base` and
  `Huffman.perm`, and `perm` is written on `[0..alphaSize)`.

Both allow the four regions anywhere in live blocks, also in one block (the `len`, `limit`,
`base` and `perm` fields of a `DState`, `bzlib_private.h:404-408`), as long as no two overlap.
-/
