import fn.fallbackSimpleSort.Lifted
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge

/-- The equal-bound case returns immediately, as at `blocksort.c:40`, without reading or
writing either array. This is a useful base case for a full loop proof. -/
theorem equal_bounds (E : Env) (m : Mem) (p ec : Ptr) (i : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 2) p ec i i).run m = .ok ((), m) := by
  simp only [lifted, run_step_succ, step, bb, bits_simp, BEq.rfl, bb89]
  rfl

end Bzip2.Bridge.Fn.fallbackSimpleSort
