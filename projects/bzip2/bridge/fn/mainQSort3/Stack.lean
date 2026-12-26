import fn.mainQSort3.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
The six arrays in the entry block reserve 1296 bytes:
three arrays of 400 bytes reserve 416 each, and three arrays of 12 bytes
reserve 16 each. All remaining blocks leave the stack alone, provided
their three callees preserve it.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge

def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

theorem step_neutral (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("mainSimpleSort", 0),
      ("mmed3", 0)]) :
    ∀ l, AfterEntry l →
      StackNeutral E (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb33 .., _ => by
    unfold step bb33
    stack_neutral_calls hc
  | .bb35 .., _ => by
    unfold step bb35
    stack_neutral_calls hc
  | .bb37 .., _ => by
    unfold step bb37
    stack_neutral_calls hc
  | .bb38 .., _ => by
    unfold step bb38
    stack_neutral_calls hc
  | .bb53 .., _ => by
    unfold step bb53
    stack_neutral_calls hc
  | .bb58 .., _ => by
    unfold step bb58
    stack_neutral_calls hc
  | .bb84 .., _ => by
    unfold step bb84
    stack_neutral_calls hc
  | .bb85 .., _ => by
    unfold step bb85
    stack_neutral_calls hc
  | .bb88 .., _ => by
    unfold step bb88
    stack_neutral_calls hc
  | .bb99 .., _ => by
    unfold step bb99
    stack_neutral_calls hc
  | .bb112 .., _ => by
    unfold step bb112
    stack_neutral_calls hc
  | .bb115 .., _ => by
    unfold step bb115
    stack_neutral_calls hc
  | .bb117 .., _ => by
    unfold step bb117
    stack_neutral_calls hc
  | .bb118 .., _ => by
    unfold step bb118
    stack_neutral_calls hc
  | .bb121 .., _ => by
    unfold step bb121
    stack_neutral_calls hc
  | .bb132 .., _ => by
    unfold step bb132
    stack_neutral_calls hc
  | .bb145 .., _ => by
    unfold step bb145
    stack_neutral_calls hc
  | .bb148 .., _ => by
    unfold step bb148
    stack_neutral_calls hc
  | .bb150 .., _ => by
    unfold step bb150
    stack_neutral_calls hc
  | .bb153 .., _ => by
    unfold step bb153
    stack_neutral_calls hc
  | .bb166 .., _ => by
    unfold step bb166
    stack_neutral_calls hc
  | .bb168 .., _ => by
    unfold step bb168
    stack_neutral_calls hc
  | .bb177 .., _ => by
    unfold step bb177
    stack_neutral_calls hc
  | .bb188 .., _ => by
    unfold step bb188
    stack_neutral_calls hc
  | .bb190 .., _ => by
    unfold step bb190
    stack_neutral_calls hc
  | .bb204 .., _ => by
    unfold step bb204
    stack_neutral_calls hc
  | .bb216 .., _ => by
    unfold step bb216
    stack_neutral_calls hc
  | .bb218 .., _ => by
    unfold step bb218
    stack_neutral_calls hc
  | .bb232 .., _ => by
    unfold step bb232
    stack_neutral_calls hc
  | .bb262 .., _ => by
    unfold step bb262
    stack_neutral_calls hc
  | .bb281 .., _ => by
    unfold step bb281
    stack_neutral_calls hc
  | .bb293 .., _ => by
    unfold step bb293
    stack_neutral_calls hc
  | .bb312 .., _ => by
    unfold step bb312
    stack_neutral_calls hc
  | .bb324 .., _ => by
    unfold step bb324
    stack_neutral_calls hc
  | .bb343 .., _ => by
    unfold step bb343
    stack_neutral_calls hc
  | .bb383, _ => by
    unfold step bb383
    stack_neutral_calls hc

theorem bb_grows (E : Env) (arg arg14 arg15 : Ptr)
    (arg16 arg17 arg18 arg19 : Bits 32) (arg20 : Ptr) :
    StackGrows E 1296 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg14 arg15 arg16 arg17 arg18 arg19 arg20) := by
  have h : StackGrows E
      (Mem.reserve 400 + (Mem.reserve 400 + (Mem.reserve 400 +
        (Mem.reserve 12 + (Mem.reserve 12 + (Mem.reserve 12 + 0)))))) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg14 arg15 arg16 arg17 arg18 arg19 arg20) := by
    unfold bb
    refine StackGrows.alloca_bind fun i =>
      StackGrows.alloca_bind fun i21 =>
      StackGrows.alloca_bind fun i22 =>
      StackGrows.alloca_bind fun i23 =>
      StackGrows.alloca_bind fun i24 =>
      StackGrows.alloca_bind fun i25 => ?_
    refine StackNeutral.grows ?_
    stack_neutral
  exact h

theorem run_grows (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("mainSimpleSort", 0),
      ("mmed3", 0)])
    (fuel : Nat) (arg arg14 arg15 : Ptr)
    (arg16 arg17 arg18 arg19 : Bits 32) (arg20 : Ptr) :
    StackGrows E 1296 0 (fun _ => True)
      (Step.run (step E) fuel (.bb arg arg14 arg15 arg16 arg17 arg18 arg19 arg20)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within
      (bb_grows E arg arg14 arg15 arg16 arg17 arg18 arg19 arg20) fun s hs => ?_
    cases s with
    | jump l' => exact (StackNeutral.stepRun (step E) AfterEntry
        (step_neutral E hc) n l' (hs l' rfl)).within 0
    | ret r => exact (StackNeutral.pure trivial).within 0

theorem lifted_within (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("mainSimpleSort", 0),
      ("mmed3", 0)])
    (fuel : Nat) (arg arg14 arg15 : Ptr)
    (arg16 arg17 arg18 arg19 : Bits 32) (arg20 : Ptr) :
    StackWithin E 1296 (fun _ => True)
      (lifted E fuel arg arg14 arg15 arg16 arg17 arg18 arg19 arg20) :=
  StackGrows.of_frame
    (run_grows E hc fuel arg arg14 arg15 arg16 arg17 arg18 arg19 arg20)

theorem entry_within (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("mainSimpleSort", 0),
      ("mmed3", 0)])
    (fuel : Nat) (args : List Val) :
    StackWithin E 1296 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x3 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x4 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x5 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x6 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x7 _ => ?_
    exact StackWithin.bind_neutral
      (lifted_within E hc fuel x0 x1 x2 x3 x4 x5 x6 x7) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- On all inputs and at any fuel, 1296 bytes suffice to avoid a stack stop.
A successful return restores the caller's live stack objects. -/
theorem mainQSort3_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("mainSimpleSort", 0),
      ("mmed3", 0)])
    (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 1296) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.mainQSort3
