import mainGtU.Refines
import mainGtU.EndToEnd

/-!
# `mainGtU`: the theorems for callers

A caller's L3 proof (`AGENTS.md`: `import <g>.Spec`; the caller is `mainSimpleSort`,
`blocksort.c:514`, `blocksort.c:528` and `blocksort.c:542`) steps over its `.call "mainGtU"` node,
which its `env` binds to `fn.callee (env X)`, that is to `sem X`, with:
* `mainGtU_refines` (L2, `Refines.lean`): the run returns the byte of the Oracle's
  `(gt block quadrant nblock i1 i2 budget).1` and leaves the budget `(gt …).2`;
* `mainGtU_spec` (L4, `EndToEnd.lean`): for `i1 = x + d`, `i2 = y + d` with the rotations at `x`
  and `y` agreeing on their first `d ≤ 15` bytes, the answer orders the rotations as
  `Bzip2.Spec.Bwt.le` does, and the budget does not rise.

Both keep the block and the quadrant values (`Blk`, `Quad`), give the new budget (`Bud`) and
say that nothing else changed (`Frame` with `BudW`), so calls chain. The condition that the
budget returned is at least `-2^31` follows from a budget of at least
`-2^31 + (nblock + 8) / 8 + 1` before the call (`gt_budget_ge`, `Oracle.lean`).
-/
