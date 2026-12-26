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

/-- A path through both loop guards without an array access. This covers the empty ranges
that `fallbackQSort3` pushes once the four signed arithmetic facts are established. -/
theorem empty_guard (E : Env) (m : Mem) (p ec : Ptr) (lo hi : BitVec 32) (fuel : Nat)
    (hne : (lo == hi) = false)
    (hsub : BitVec.ssubOverflow hi lo = false)
    (hgap : BitVec.slt (3 : BitVec 32) (hi - lo) = false)
    (hprev : BitVec.ssubOverflow hi 1 = false)
    (hbefore : BitVec.sle lo (hi - 1) = false) :
    (lifted E (fuel + 5) p ec lo hi).run m = .ok ((), m) := by
  rw [show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb7, bb50, bb52, bb89,
    run_bind, bits_simp, Bits.run_branch, hne, hgap, hbefore, Bool.false_eq_true,
    run_sub_nsw (by rw [hsub]; simp), run_sub_nsw (by rw [hprev]; simp),
    run_pure, ↓reduceIte]

/-- The empty interval `[0, -1]`, which a left partition of `fallbackQSort3` may push
(`blocksort.c:169`), returns without accessing either array. The signed subtractions in
the two loop guards are defined for these arguments. -/
theorem empty_zero (E : Env) (m : Mem) (p ec : Ptr) (fuel : Nat) :
    (lifted E (fuel + 5) p ec (0 : BitVec 32) (BitVec.ofInt 32 (-1))).run m =
      .ok ((), m) := by
  exact empty_guard E m p ec 0 (BitVec.ofInt 32 (-1)) fuel
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The empty interval also returns when its callee is given more than five block steps. -/
theorem empty_zero_ge (E : Env) (m : Mem) (p ec : Ptr) (fuel : Nat)
    (hfuel : 5 ≤ fuel) :
    (lifted E fuel p ec (0 : BitVec 32) (BitVec.ofInt 32 (-1))).run m =
      .ok ((), m) := by
  simpa only [Nat.sub_add_cancel hfuel] using empty_zero E m p ec (fuel - 5)

end Bzip2.Bridge.Fn.fallbackSimpleSort
