import fn.BZ2_bzWriteClose64.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# First return of `BZ2_bzWriteClose64`

The null handle and null error pointer take the short return in `bzlib.c:1033-1034`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge

/-- A null handle with no error slot returns without changing memory, for every choice of
`abandon` and counter pointers. -/
theorem null_handle_null_error (E : Env) (m : Mem) (_hs : StackRoom E m 5312)
    (abandon : Bits 32) (inLo inHi outLo outHi : Ptr) (fuel : Nat) :
    (lifted E (fuel + 4) .null .null abandon inLo inHi outLo outHi).run m =
      .ok ((), m) := by
  simp only [lifted, run_step_succ, step, bb, bb8, bb11, bb178,
    run_bind, run_pure, run_ptrEq (usable_null m) (usable_null m),
    run_ptrNe (usable_null m) (usable_null m), BEq.rfl,
    bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte]

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
