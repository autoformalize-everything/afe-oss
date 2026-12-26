import fn.generateMTFValues.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# Stack use of `generateMTFValues`

The local `yy[256]` array in `compress.c:122` is the sole allocation. The
bridge reserves 272 bytes for it. The call of `makeMaps_e` has a zero-byte
stack bound. This theorem is independent of the functional proof.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
set_option linter.unusedVariables false

/-- Labels reached after the allocation in the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- All blocks after entry preserve stack use; the only call is to `makeMaps_e`. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("makeMaps_e", 0)]) :
    ∀ l, AfterEntry l →
      StackNeutral E (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb21 .., _ => by
    unfold step bb21
    stack_neutral_calls hc
  | .bb23 .., _ => by
    unfold step bb23
    stack_neutral_calls hc
  | .bb30 .., _ => by
    unfold step bb30
    stack_neutral_calls hc
  | .bb34 .., _ => by
    unfold step bb34
    stack_neutral_calls hc
  | .bb41 .., _ => by
    unfold step bb41
    stack_neutral_calls hc
  | .bb45 .., _ => by
    unfold step bb45
    stack_neutral_calls hc
  | .bb51 .., _ => by
    unfold step bb51
    stack_neutral_calls hc
  | .bb55 .., _ => by
    unfold step bb55
    stack_neutral_calls hc
  | .bb68 .., _ => by
    unfold step bb68
    stack_neutral_calls hc
  | .bb70 .., _ => by
    unfold step bb70
    stack_neutral_calls hc
  | .bb72 .., _ => by
    unfold step bb72
    stack_neutral_calls hc
  | .bb74 .., _ => by
    unfold step bb74
    stack_neutral_calls hc
  | .bb77 .., _ => by
    unfold step bb77
    stack_neutral_calls hc
  | .bb85 .., _ => by
    unfold step bb85
    stack_neutral_calls hc
  | .bb93 .., _ => by
    unfold step bb93
    stack_neutral_calls hc
  | .bb96 .., _ => by
    unfold step bb96
    stack_neutral_calls hc
  | .bb100 .., _ => by
    unfold step bb100
    stack_neutral_calls hc
  | .bb107 .., _ => by
    unfold step bb107
    stack_neutral_calls hc
  | .bb111 .., _ => by
    unfold step bb111
    stack_neutral_calls hc
  | .bb114 .., _ => by
    unfold step bb114
    stack_neutral_calls hc
  | .bb133 .., _ => by
    unfold step bb133
    stack_neutral_calls hc
  | .bb135 .., _ => by
    unfold step bb135
    stack_neutral_calls hc
  | .bb137 .., _ => by
    unfold step bb137
    stack_neutral_calls hc
  | .bb139 .., _ => by
    unfold step bb139
    stack_neutral_calls hc
  | .bb142 .., _ => by
    unfold step bb142
    stack_neutral_calls hc
  | .bb150 .., _ => by
    unfold step bb150
    stack_neutral_calls hc
  | .bb158 .., _ => by
    unfold step bb158
    stack_neutral_calls hc
  | .bb161 .., _ => by
    unfold step bb161
    stack_neutral_calls hc
  | .bb165 .., _ => by
    unfold step bb165
    stack_neutral_calls hc

/-- The entry block reserves the local 256-byte array, then reaches another label. -/
theorem bb_grows (E : Env) (hc : E.CallsFit [("makeMaps_e", 0)]) (arg : Ptr) :
    StackGrows E 272 0 (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg) := by
  have h : StackGrows E (Mem.reserve 256 + 0) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => ?_
    refine StackNeutral.grows ?_
    stack_neutral_calls hc
  simpa [Mem.reserve] using h

/-- The block run needs the array's 272 bytes. -/
theorem run_grows (E : Env) (hc : E.CallsFit [("makeMaps_e", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackGrows E 272 0 (fun _ => True) (Step.run (step E) fuel (.bb arg)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E hc arg) fun s hs => ?_
    cases s with
    | jump l' => exact (StackNeutral.stepRun (step E) AfterEntry (step_neutral E hc) n l'
        (hs l' rfl)).within 0
    | ret r => exact (StackNeutral.pure trivial).within 0

/-- The frame releases the local array after the block run. -/
theorem lifted_within (E : Env) (hc : E.CallsFit [("makeMaps_e", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackWithin E 272 (fun _ => True) (lifted E fuel arg) :=
  StackGrows.of_frame (run_grows E hc fuel arg)

/-- The entry point has the same stack bound. -/
theorem entry_within (E : Env) (hc : E.CallsFit [("makeMaps_e", 0)])
    (fuel : Nat) (args : List Val) :
    StackWithin E 272 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- On any input and with any fuel, the function's frame never escapes and does not
produce a stack exhaustion error when 272 bytes are available. -/
theorem generateMTFValues_stack (E : Env)
    (hc : E.CallsFit [("makeMaps_e", 0)])
    (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 272) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.generateMTFValues
