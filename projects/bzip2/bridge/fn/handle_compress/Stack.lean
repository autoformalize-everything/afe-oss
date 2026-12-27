import fn.handle_compress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! # The stack bound of `handle_compress`

The function has no stack object of its own. Its deepest callee is `BZ2_compressBlock`, whose bound
is 5312 bytes, and the bounds of the other five are 0.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge

private def callBudgets : List (String × Nat) :=
  [("copy_output_until_stop", 0), ("isempty_RL", 0), ("prepare_new_block", 0),
   ("copy_input_until_stop", 0), ("flush_RL", 0), ("BZ2_compressBlock", 5312)]

theorem step_within (E : Env) (hc : E.CallsFit callBudgets) :
    ∀ l, StackWithin E 5312 (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; apply StackNeutral.within 5312; stack_neutral
  | .bb6 .. => by unfold step bb6; apply StackNeutral.within 5312; stack_neutral
  | .bb10 .. => by unfold step bb10; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb22 .. => by unfold step bb22; apply StackNeutral.within 5312; stack_neutral
  | .bb26 .. => by unfold step bb26; apply StackNeutral.within 5312; stack_neutral
  | .bb30 .. => by unfold step bb30; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb35 .. => by unfold step bb35; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb40 .. => by unfold step bb40; apply StackNeutral.within 5312; stack_neutral
  | .bb44 .. => by unfold step bb44; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb50 .. => by unfold step bb50; apply StackNeutral.within 5312; stack_neutral
  | .bb54 .. => by unfold step bb54; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb63 .. => by unfold step bb63; apply StackNeutral.within 5312; stack_neutral
  | .bb67 .. => by
    unfold step bb67
    repeat' first
      | exact StackWithin.bind_neutral
          (StackWithin.call (hc "BZ2_compressBlock" 5312 (.inl (by decide))) (by decide) _)
          (fun _ _ => by stack_neutral)
      | refine StackNeutral.bind_within (by stack_neutral_calls hc) (fun _ _ => ?_)
  | .bb74 .. => by unfold step bb74; apply StackNeutral.within 5312; stack_neutral
  | .bb80 .. => by
    unfold step bb80
    exact StackWithin.bind_neutral
      (StackWithin.call (hc "BZ2_compressBlock" 5312 (.inl (by decide))) (by decide) _)
      (fun _ _ => by stack_neutral)
  | .bb82 .. => by unfold step bb82; apply StackNeutral.within 5312; stack_neutral
  | .bb92 .. => by unfold step bb92; apply StackNeutral.within 5312; stack_neutral
  | .bb93 .. => by unfold step bb93; apply StackNeutral.within 5312; stack_neutral

theorem lifted_within (E : Env) (hc : E.CallsFit callBudgets) (fuel : Nat) (arg : Ptr) :
    StackWithin E 5312 (fun _ => True) (lifted E fuel arg) :=
  StackWithin.stepRun (step E) (fun _ => True) (by
    intro l _ m hm
    obtain ⟨h1, h2⟩ := step_within E hc l m hm
    exact ⟨h1, fun r m' hr => ⟨by intro _ _; trivial, (h2 r m' hr).2⟩⟩)
    fuel (.bb arg) trivial

theorem entry_within (E : Env) (hc : E.CallsFit callBudgets) (fuel : Nat) (args : List Val) :
    StackWithin E 5312 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x) fun _ _ => StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- Every path of the lifted function stays within its callees' recorded stack bounds, including
paths that stop for undefined behaviour. -/
theorem handle_compress_stack (E : Env)
    (hc : E.CallsFit
      [("copy_output_until_stop", 0), ("isempty_RL", 0), ("prepare_new_block", 0),
       ("copy_input_until_stop", 0), ("flush_RL", 0), ("BZ2_compressBlock", 5312)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.handle_compress
