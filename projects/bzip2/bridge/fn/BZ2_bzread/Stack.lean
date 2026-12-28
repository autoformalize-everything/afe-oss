import fn.BZ2_bzread.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The stack bound of `BZ2_bzread`

The four-byte `bzerr` (`bzlib.c:1483`) reserves 16 bytes. While it is live,
`BZ2_bzRead` can borrow another 16 bytes.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge

/-- Labels reached after the allocation in the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

abbrev StackNext (s : Step Label (Bits 32)) : Prop :=
  ∀ l, s = .jump l → AfterEntry l

/-- The call borrows at most the callee's 16 bytes. -/
theorem bb8_within (E : Env) (hc : E.CallsFit [("BZ2_bzRead", 16)])
    (arg arg1 : Ptr) (arg2 : Bits 32) (i : Ptr) :
    StackWithin E 16 StackNext (bb8 E arg arg1 arg2 i) := by
  unfold bb8
  refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_
  · refine StackWithin.bind (P := fun _ => True)
      (StackWithin.call (hc _ 16 (by decide)) (by decide) _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E (fun _ => True) (Val.asInt 32 _)).within 16
  · exact (by stack_neutral : StackNeutral E StackNext _).within 16

/-- No block after the entry allocates an object or returns to the entry. -/
theorem step_within (E : Env) (hc : E.CallsFit [("BZ2_bzRead", 16)]) :
    ∀ l, AfterEntry l → StackWithin E 16 StackNext (step E l)
  | .bb .., h => h.elim
  | .bb8 arg arg1 arg2 i, _ => bb8_within E hc arg arg1 arg2 i
  | .bb17 x, _ => StackNeutral.within 16 (by unfold step bb17; stack_neutral)

/-- The entry block allocates `bzerr` once. -/
theorem bb_grows (E : Env) (arg arg1 : Ptr) (arg2 : Bits 32) :
    StackGrows E 16 0 StackNext (bb E arg arg1 arg2) := by
  unfold bb
  refine StackGrows.alloca_bind (n := 4) (d := 0) fun i => ?_
  exact StackNeutral.grows (by stack_neutral)

/-- The frame gives its 16 bytes back when the run returns. -/
theorem lifted_within (E : Env) (hc : E.CallsFit [("BZ2_bzRead", 16)])
    (fuel : Nat) (arg arg1 : Ptr) (arg2 : Bits 32) :
    StackWithin E 32 (fun _ => True) (lifted E fuel arg arg1 arg2) := by
  unfold lifted
  refine StackGrows.of_frame (d := 16) (extra := 16) ?_
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg1 arg2) fun s hs => ?_
    cases s with
    | jump l => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l (hs l rfl)
    | ret r => exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16

/-- On every input, 32 bytes suffice and all live stack objects are restored on return. -/
theorem BZ2_bzread_stack (E : Env) (hc : E.CallsFit [("BZ2_bzRead", 16)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 32) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 32) (m := m) (hm := hs)
  unfold entry
  split
  · iterate 3 refine StackWithin.bind ((by stack_neutral :
      StackNeutral E (fun _ => True) _).within 32) fun _ _ => ?_
    refine StackWithin.bind (lifted_within E hc fuel _ _ _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 32
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 32

end Bzip2.Bridge.Fn.BZ2_bzread
