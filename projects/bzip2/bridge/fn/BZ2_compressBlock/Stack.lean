import fn.BZ2_compressBlock.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! # Stack bound for `BZ2_compressBlock`

The function allocates no local objects. Its largest callee is
`sendMTFValues`, whose bound is 5312 bytes. The other positive bounds are
4704 for `BZ2_blockSort` and 272 for `generateMTFValues`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge

private def callBudgets : List (String × Nat) :=
  [("BZ2_blockSort", 4704), ("BZ2_bsInitWrite", 0),
   ("bsPutUChar", 0), ("bsPutUInt32", 0), ("bsW", 0),
   ("generateMTFValues", 272), ("sendMTFValues", 5312),
   ("bsFinishWrite", 0), ("fprintf", 0)]

theorem step_within (E : Env) (hc : E.CallsFit callBudgets) :
    ∀ l, StackWithin E 5312 (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    apply StackNeutral.within 5312
    stack_neutral
  | .bb4 .. => by
    unfold step bb4
    apply StackNeutral.within 5312
    stack_neutral
  | .bb25 .. => by
    unfold step bb25
    apply StackNeutral.within 5312
    stack_neutral
  | .bb27 .. => by
    unfold step bb27
    apply StackNeutral.within 5312
    stack_neutral
  | .bb31 .. => by unfold step bb31; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb42 .. => by
    unfold step bb42
    exact StackWithin.bind_neutral
      (StackWithin.call (hc "BZ2_blockSort" 4704 (.inl (by decide))) (by decide) _)
      (fun _ _ => by stack_neutral)
  | .bb43 .. => by
    unfold step bb43
    apply StackNeutral.within 5312
    stack_neutral
  | .bb55 .. => by unfold step bb55; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb60 .. => by
    unfold step bb60
    apply StackNeutral.within 5312
    stack_neutral
  | .bb64 .. => by
    unfold step bb64
    repeat' first
      | exact StackWithin.bind_neutral
          (StackWithin.call (hc "sendMTFValues" 5312 (.inl (by decide))) (by decide) _)
          (fun _ _ => by stack_neutral)
      | refine (StackWithin.call
          (hc "generateMTFValues" 272 (.inl (by decide))) (by decide) _).bind (fun _ _ => ?_)
      | refine StackNeutral.bind_within (by stack_neutral_calls hc) (fun _ _ => ?_)
  | .bb69 .. => by
    unfold step bb69
    apply StackNeutral.within 5312
    stack_neutral
  | .bb71 .. => by unfold step bb71; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb77 .. => by unfold step bb77; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb82 .. => by unfold step bb82; apply StackNeutral.within 5312; stack_neutral_calls hc
  | .bb83 => by
    unfold step bb83
    apply StackNeutral.within 5312
    stack_neutral

theorem lifted_within (E : Env) (hc : E.CallsFit callBudgets)
    (fuel : Nat) (arg : Ptr) (last : Bits 8) :
    StackWithin E 5312 (fun _ => True) (lifted E fuel arg last) :=
  StackWithin.stepRun (step E) (fun _ => True) (by
    intro l _ m hm
    obtain ⟨h1, h2⟩ := step_within E hc l m hm
    exact ⟨h1, fun r m' hr => ⟨by intro _ _; trivial, (h2 r m' hr).2⟩⟩)
    fuel (.bb arg last) trivial

theorem entry_within (E : Env) (hc : E.CallsFit callBudgets)
    (fuel : Nat) (args : List Val) :
    StackWithin E 5312 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral 8 _) fun y _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x y) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- Every path of the lifted function stays within its callees' recorded stack
budgets, including paths that stop for undefined behaviour. -/
theorem BZ2_compressBlock_stack (E : Env)
    (hc : E.CallsFit
      [("BZ2_blockSort", 4704), ("BZ2_bsInitWrite", 0),
       ("bsPutUChar", 0), ("bsPutUInt32", 0), ("bsW", 0),
       ("generateMTFValues", 272), ("sendMTFValues", 5312),
       ("bsFinishWrite", 0), ("fprintf", 0)])
    (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_compressBlock
