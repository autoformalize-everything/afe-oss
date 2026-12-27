import fn.BZ2_bzWriteOpen.Stack
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge

private theorem or_ofBool (a b : Bool) :
    Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- A null file is rejected before any stdio or allocation call. With a null error
pointer there is no store either (`bzlib.c:926-932`). -/
theorem null_file_null_error (E : Env) (m : Mem) (_hs : StackRoom E m 0)
    (level verbosity workFactor : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 6) .null .null level verbosity workFactor).run m =
      .ok (.null, m) := by
  simp only [lifted, run_step_succ, step, bb, bb7, bb11, bb25, bb28, bb94,
    run_bind, run_pure, run_ptrNe (usable_null m) (usable_null m),
    run_ptrEq (usable_null m) (usable_null m), bits_simp, or_ofBool,
    Bits.run_branch, BEq.rfl, bne_self_eq_false, Bool.false_eq_true,
    Bool.true_or, ↓reduceIte]

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
