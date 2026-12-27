import fn.BZ2_bzCompress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! The switch has no local allocations. All three calls to
`handle_compress` can use its full 5312 bytes. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge

private def callBudgets : List (String × Nat) :=
  [("handle_compress", 5312), ("isempty_RL", 0)]

theorem step_within (E : Env) (hc : E.CallsFit callBudgets) :
    ∀ l, StackWithin E 5312 (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; apply StackNeutral.within 5312; stack_neutral
  | .bb3 .. => by unfold step bb3; apply StackNeutral.within 5312; stack_neutral
  | .bb9 .. => by unfold step bb9; apply StackNeutral.within 5312; stack_neutral
  | .bb15 .. => by unfold step bb15; apply StackNeutral.within 5312; stack_neutral
  | .bb19 .. => by unfold step bb19; apply StackNeutral.within 5312; stack_neutral
  | .bb21 .. => by
    unfold step bb21
    refine StackWithin.bind_neutral (P := fun _ => True) ?_ (fun _ _ => by stack_neutral)
    exact StackWithin.bind_neutral
      (StackWithin.call (hc "handle_compress" 5312 (.inl (by decide))) (by decide) _)
      (fun _ _ => by stack_neutral)
  | .bb29 .. => by unfold step bb29; apply StackNeutral.within 5312; stack_neutral
  | .bb36 .. => by unfold step bb36; apply StackNeutral.within 5312; stack_neutral
  | .bb42 .. => by unfold step bb42; apply StackNeutral.within 5312; stack_neutral
  | .bb45 .. => by unfold step bb45; apply StackNeutral.within 5312; stack_neutral
  | .bb54 .. => by
    unfold step bb54
    refine StackWithin.bind_neutral (P := fun _ => True) ?_ (fun _ _ => by stack_neutral)
    exact StackWithin.bind_neutral
      (StackWithin.call (hc "handle_compress" 5312 (.inl (by decide))) (by decide) _)
      (fun _ _ => by stack_neutral)
  | .bb59 .. => by unfold step bb59; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb62 .. => by unfold step bb62; apply StackNeutral.within 5312; stack_neutral
  | .bb69 .. => by unfold step bb69; apply StackNeutral.within 5312; stack_neutral
  | .bb71 .. => by unfold step bb71; apply StackNeutral.within 5312; stack_neutral
  | .bb74 .. => by unfold step bb74; apply StackNeutral.within 5312; stack_neutral
  | .bb83 .. => by
    unfold step bb83
    refine StackWithin.bind_neutral (P := fun _ => True) ?_ (fun _ _ => by stack_neutral)
    exact StackWithin.bind_neutral
      (StackWithin.call (hc "handle_compress" 5312 (.inl (by decide))) (by decide) _)
      (fun _ _ => by stack_neutral)
  | .bb87 .. => by unfold step bb87; apply StackNeutral.within 5312; stack_neutral
  | .bb91 .. => by unfold step bb91; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb94 .. => by unfold step bb94; apply StackNeutral.within 5312; stack_neutral
  | .bb101 .. => by unfold step bb101; apply StackNeutral.within 5312; stack_neutral
  | .bb103 => by unfold step bb103; apply StackNeutral.within 5312; stack_neutral
  | .bb104 .. => by unfold step bb104; apply StackNeutral.within 5312; stack_neutral

theorem lifted_within (E : Env) (hc : E.CallsFit callBudgets) (fuel : Nat) (arg : Ptr) 
    (act : Bits 32) :
    StackWithin E 5312 (fun _ => True) (lifted E fuel arg act) :=
  StackWithin.stepRun (step E) (fun _ => True) (by
    intro l _ m hm
    obtain ⟨h1, h2⟩ := step_within E hc l m hm
    exact ⟨h1, fun r m' hr => ⟨by intro _ _; trivial, (h2 r m' hr).2⟩⟩)
    fuel (.bb arg act) trivial

theorem entry_within (E : Env) (hc : E.CallsFit callBudgets) (fuel : Nat) (args : List Val) :
    StackWithin E 5312 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun y _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x y)
      fun _ _ => StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- Every path of the lifted function stays within its callees' recorded stack bounds, including
paths that stop for undefined behaviour. -/
theorem BZ2_bzCompress_stack (E : Env)
    (hc : E.CallsFit [("handle_compress", 5312), ("isempty_RL", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzCompress
