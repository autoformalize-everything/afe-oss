import fn.copy_input_until_stop.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge

/-- Every block preserves stack use, provided the one library call does too. -/
theorem step_neutral (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral_calls hc
  | .bb4 .. => by unfold step bb4; stack_neutral_calls hc
  | .bb11 .. => by unfold step bb11; stack_neutral_calls hc
  | .bb18 .. => by unfold step bb18; stack_neutral_calls hc
  | .bb28 .. => by unfold step bb28; stack_neutral_calls hc
  | .bb32 .. => by unfold step bb32; stack_neutral_calls hc
  | .bb64 .. => by unfold step bb64; stack_neutral_calls hc
  | .bb68 .. => by unfold step bb68; stack_neutral_calls hc
  | .bb72 .. => by unfold step bb72; stack_neutral_calls hc
  | .bb76 .. => by unfold step bb76; stack_neutral_calls hc
  | .bb77 .. => by unfold step bb77; stack_neutral_calls hc
  | .bb80 .. => by unfold step bb80; stack_neutral_calls hc
  | .bb85 .. => by unfold step bb85; stack_neutral_calls hc
  | .bb106 .. => by unfold step bb106; stack_neutral_calls hc
  | .bb112 .. => by unfold step bb112; stack_neutral_calls hc
  | .bb115 .. => by unfold step bb115; stack_neutral_calls hc
  | .bb122 .. => by unfold step bb122; stack_neutral_calls hc
  | .bb129 .. => by unfold step bb129; stack_neutral_calls hc
  | .bb134 .. => by unfold step bb134; stack_neutral_calls hc
  | .bb144 .. => by unfold step bb144; stack_neutral_calls hc
  | .bb148 .. => by unfold step bb148; stack_neutral_calls hc
  | .bb180 .. => by unfold step bb180; stack_neutral_calls hc
  | .bb184 .. => by unfold step bb184; stack_neutral_calls hc
  | .bb188 .. => by unfold step bb188; stack_neutral_calls hc
  | .bb192 .. => by unfold step bb192; stack_neutral_calls hc
  | .bb193 .. => by unfold step bb193; stack_neutral_calls hc
  | .bb196 .. => by unfold step bb196; stack_neutral_calls hc
  | .bb201 .. => by unfold step bb201; stack_neutral_calls hc
  | .bb222 .. => by unfold step bb222; stack_neutral_calls hc
  | .bb228 .. => by unfold step bb228; stack_neutral_calls hc
  | .bb233 .. => by unfold step bb233; stack_neutral_calls hc

/-- The lifted function does not allocate stack objects. -/
theorem lifted_neutral (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral E hc | stack_neutral_step

/-- The function needs no stack space, on every input and with any fuel. -/
theorem copy_input_until_stop_stack (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.copy_input_until_stop
