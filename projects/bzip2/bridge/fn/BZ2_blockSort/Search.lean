import fn.BZ2_blockSort.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
The final assertion in `BZ2_blockSort` (`blocksort.c:1083-1088`). Once the search has
stored an index other than the sentinel in `s->origPtr`, the lifted code returns
without calling `BZ2_bz__AssertH__fail`. This is a local step toward the search
proof; the sorters must still supply a zero entry in `ptr`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge

/-- A non-sentinel `origPtr` makes the final check return, without any callee call. -/
theorem search_tail_returns (E : Env) (m : Mem) (b : Nat) (o : Obj) (v : BitVec 32)
    (ho : m[b]? = some o) (hl : o.live = true) (hs : 52 ≤ o.bytes.size)
    (hv : decode 32 (readBytes o.bytes 48 4) = some v)
    (hne : v ≠ BitVec.ofInt 32 (-1)) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb87 (.mem b 0))).run m = .ok ((), m) := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, run_step_succ]
  simp only [step, bb87, run_bind]
  rw [run_gep ho hl (by simp [inbounds]; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [run_load ho hl (by omega) (by omega) (by omega) hv]
  simp only [bits_simp, Bits.run_branch]
  have hneBool : (v != BitVec.ofInt 32 (-1)) = true := by simpa using hne
  simp only [hneBool, ↓reduceIte, run_pure]
  rw [run_step_succ]
  rfl

end Bzip2.Bridge.Fn.BZ2_blockSort
