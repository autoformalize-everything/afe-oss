import fn.BZ2_bzclose.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzclose` needs 5328 bytes of stack

The local `bzerr` (`bzlib.c:1519`) takes one reservation of 16 bytes. While it is live,
`BZ2_bzWriteClose` borrows 5312 bytes, and `BZ2_bzReadClose` and `fclose` none. The bound holds on
every input, undefined behaviour included, and with any fuel.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge

/-- Labels reached after the allocation in the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

abbrev StackNext (s : Step Label Unit) : Prop :=
  ∀ l, s = .jump l → AfterEntry l

/-- A call of `BZ2_bzWriteClose` borrows at most the callee's 5312 bytes. -/
theorem write_within (E : Env)
    (hc : E.CallsFit [("BZ2_bzWriteClose", 5312), ("BZ2_bzReadClose", 0), ("fclose", 0)])
    (args : List Val) :
    StackWithin E 5312 (fun _ => True) (E.call "BZ2_bzWriteClose" args) :=
  StackWithin.call (hc _ 5312 (.inl (by decide))) (by decide) _

/-- No block after the entry allocates an object or returns to the entry. -/
theorem step_within (E : Env)
    (hc : E.CallsFit [("BZ2_bzWriteClose", 5312), ("BZ2_bzReadClose", 0), ("fclose", 0)]) :
    ∀ l, AfterEntry l → StackWithin E 5312 StackNext (step E l)
  | .bb .., h => h.elim
  | .bb3 .., _ => StackNeutral.within 5312 (by unfold step bb3; stack_neutral)
  | .bb11 arg i i6, _ => by
    unfold step bb11
    refine StackWithin.bind (P := fun _ => True) (write_within E hc _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E StackNext _).within 5312
  | .bb14 arg i6, _ => by
    unfold step bb14
    refine StackWithin.bind (P := fun _ => True) (write_within E hc _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E StackNext _).within 5312
  | .bb16 .., _ => StackNeutral.within 5312 (by unfold step bb16; stack_neutral_calls hc)
  | .bb17 .., _ => StackNeutral.within 5312 (by unfold step bb17; stack_neutral)
  | .bb23 .., _ => StackNeutral.within 5312 (by unfold step bb23; stack_neutral_calls hc)
  | .bb25, _ => StackNeutral.within 5312 (by unfold step bb25; stack_neutral)

/-- The entry block allocates `bzerr` once. -/
theorem bb_grows (E : Env) (arg : Ptr) : StackGrows E 16 0 StackNext (bb E arg) := by
  unfold bb
  refine StackGrows.alloca_bind (n := 4) (d := 0) fun i => ?_
  exact StackNeutral.grows (by stack_neutral)

/-- The frame gives its 16 bytes back when the run returns. -/
theorem lifted_within (E : Env)
    (hc : E.CallsFit [("BZ2_bzWriteClose", 5312), ("BZ2_bzReadClose", 0), ("fclose", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackWithin E 5328 (fun _ => True) (lifted E fuel arg) := by
  unfold lifted
  refine StackGrows.of_frame (d := 16) (extra := 5312) ?_
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg) fun s hs => ?_
    cases s with
    | jump l => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l (hs l rfl)
    | ret r => exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312

/-- On every input, 5328 bytes suffice and all live stack objects are restored on return. -/
theorem BZ2_bzclose_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bzWriteClose", 5312), ("BZ2_bzReadClose", 0), ("fclose", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5328) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5328) (m := m) (hm := hs)
  unfold entry
  split
  · refine StackWithin.bind ((by stack_neutral :
      StackNeutral E (fun _ => True) _).within 5328) fun _ _ => ?_
    refine StackWithin.bind (lifted_within E hc fuel _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5328
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5328

end Bzip2.Bridge.Fn.BZ2_bzclose
