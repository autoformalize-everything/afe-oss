import fn.BZ2_blockSort.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
Stack bound for `BZ2_blockSort` (`blocksort.c:1031-1089`). Its local `budget`
(`blocksort.c:1040`, `%i` in the IR) uses
`Mem.reserve 4 = 16` bytes; `mainSort` can use 4688 bytes during a call.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge

def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

theorem step_within (E : Env)
    (hc : E.CallsFit [("fallbackSort", 2912), ("mainSort", 4688),
                      ("fprintf", 0), ("BZ2_bz__AssertH__fail", 0)]) :
    ∀ l, AfterEntry l →
      StackWithin E 4688 (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb16 .., _ => by
    unfold step bb16
    repeat' first
      | exact StackWithin.bind_neutral
          (StackWithin.call (hc "fallbackSort" 2912 (.inl (by decide))) (by decide) _)
          (fun _ _ => by stack_neutral)
      | refine StackNeutral.bind_within (by stack_neutral) (fun _ _ => ?_)
  | .bb21 .., _ => by
    unfold step bb21
    repeat' first
      | exact StackWithin.bind_neutral
          (StackWithin.call (hc "mainSort" 4688 (.inl (by decide))) (by decide) _)
          (fun _ _ => by stack_neutral)
      | refine StackNeutral.bind_within (by stack_neutral) (fun _ _ => ?_)
  | .bb41 .., _ => by
    unfold step bb41
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb57 .., _ => by
    unfold step bb57
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb60 .., _ => by
    unfold step bb60
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb62 .., _ => by
    unfold step bb62
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb65 .., _ => by
    unfold step bb65
    repeat' first
      | exact StackWithin.bind_neutral
          (StackWithin.call (hc "fallbackSort" 2912 (.inl (by decide))) (by decide) _)
          (fun _ _ => by stack_neutral)
      | refine StackNeutral.bind_within (by stack_neutral) (fun _ _ => ?_)
  | .bb71 .., _ => by
    unfold step bb71
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb73 .., _ => by
    unfold step bb73
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb77 .., _ => by
    unfold step bb77
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb82 .., _ => by
    unfold step bb82
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb85 .., _ => by
    unfold step bb85
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb87 .., _ => by
    unfold step bb87
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb91, _ => by
    unfold step bb91
    apply StackNeutral.within 4688
    stack_neutral_calls hc
  | .bb92, _ => by
    unfold step bb92
    apply StackNeutral.within 4688
    stack_neutral_calls hc

theorem bb_grows (E : Env) (arg : Ptr) :
    StackGrows E 16 0 (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg) := by
  have h : StackGrows E (Mem.reserve 4 + 0) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg) := by
    unfold bb
    refine StackGrows.alloca_bind fun _ => ?_
    refine StackNeutral.grows ?_
    stack_neutral
  simpa [Mem.reserve] using h

theorem run_grows (E : Env)
    (hc : E.CallsFit [("fallbackSort", 2912), ("mainSort", 4688),
                      ("fprintf", 0), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackGrows E 16 4688 (fun _ => True) (Step.run (step E) fuel (.bb arg)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg) fun s hs => ?_
    cases s with
    | jump l' => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l' (hs l' rfl)
    | ret r => exact (StackNeutral.pure trivial).within 4688

theorem lifted_within (E : Env)
    (hc : E.CallsFit [("fallbackSort", 2912), ("mainSort", 4688),
                      ("fprintf", 0), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackWithin E 4704 (fun _ => True) (lifted E fuel arg) :=
  StackGrows.of_frame (run_grows E hc fuel arg)

theorem entry_within (E : Env)
    (hc : E.CallsFit [("fallbackSort", 2912), ("mainSort", 4688),
                      ("fprintf", 0), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (args : List Val) :
    StackWithin E 4704 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- With 4704 bytes of room, the lifted call never exhausts the stack, on any input. -/
theorem BZ2_blockSort_stack (E : Env)
    (hc : E.CallsFit [("fallbackSort", 2912), ("mainSort", 4688),
                      ("fprintf", 0), ("BZ2_bz__AssertH__fail", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 4704) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_blockSort
