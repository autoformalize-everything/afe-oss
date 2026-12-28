import fn.BZ2_bzwrite.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! # Stack space for `BZ2_bzwrite`

The local `bzerr` (bzlib.c:1497) occupies one 16-byte reservation throughout
the call to `BZ2_bzWrite` (bzlib.c:1499).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge

theorem lifted_within (E : Env) (hc : E.CallsFit [("BZ2_bzWrite", 5312)])
    (fuel : Nat) (b buf : Ptr) (len : Bits 32) :
    StackWithin E 5328 (fun _ => True) (lifted E fuel b buf len) := by
  unfold lifted
  refine StackGrows.of_frame (d := 16) (extra := 5312) ?_
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    simp only [Step.run, step, bb, bind_assoc, pure_bind]
    refine StackGrows.bind_within (StackGrows.of_alloca 4) fun _ _ => ?_
    refine StackWithin.bind_neutral (StackWithin.call (hc _ 5312 (by simp)) le_rfl _) fun _ _ => ?_
    stack_neutral

/-- The bound holds on every input, including ill-typed arguments and insufficient fuel. -/
theorem BZ2_bzwrite_stack (E : Env) (hc : E.CallsFit [("BZ2_bzWrite", 5312)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5328) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5328) (m := m) (hm := hs)
  unfold entry
  split
  · iterate 3 refine StackNeutral.bind_within (P := fun _ => True) (by stack_neutral) fun _ _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel _ _ _) fun _ _ => by stack_neutral
  · exact StackNeutral.within 5328 (by stack_neutral)

end Bzip2.Bridge.Fn.BZ2_bzwrite
