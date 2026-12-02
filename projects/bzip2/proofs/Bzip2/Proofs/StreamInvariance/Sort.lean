import Bzip2.Proofs.Compress.Exact
import Bzip2.Proofs.Compress.MainSort.Sort

/-!
# Stream invariance: the exact transform's pointer, for every work factor (STUB)

STUB: statements only, owned by the fork that proves them. `PointsAtBlockW` is final.

`ExactBwt.bwt block workFactor` takes the pointer from the main sort run with the stream's work
factor (`blocksort.c:1063-1066`), falling back to the fallback sort when its budget is used up.
`Bzip2.Proofs.Compress.Exact` proves that the pointer points at the block for the work factor 30
only: the loop of the main sort there starts with the budget `9 * n`. The main sort sorts
whatever its budget (the lemmas about its parts are about any budget), so it does for every work
factor.
-/

namespace Bzip2.Proofs.StreamInvariance.Sort

open Bzip2.Oracle.Compress

/-- The pointer `ExactBwt.bwt` returns for the work factor `wf` points at the block in the
specification's sorted rotations. -/
def PointsAtBlockW (wf : Nat) (block : ByteArray) : Prop :=
  Bzip2.Spec.Bwt.IsOrigPtr block.data.toList (ExactBwt.bwt block wf).2

/-- For every work factor, the pointer of a nonempty block of at most 900000 bytes points at the
block. -/
theorem pointsAtBlockW (wf : Nat) (block : ByteArray) (hn : 0 < block.size)
    (hmax : block.size ≤ 900000) : PointsAtBlockW wf block := by
  sorry

end Bzip2.Proofs.StreamInvariance.Sort
