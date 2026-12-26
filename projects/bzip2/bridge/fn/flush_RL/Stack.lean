import fn.flush_RL.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.flush_RL

open Bzip2.Bridge

theorem step_neutral (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0), ("init_RL", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral_calls hc
  | .bb3 .. => by unfold step bb3; stack_neutral_calls hc
  | .bb4 .. => by unfold step bb4; stack_neutral_calls hc

theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0), ("init_RL", 0)])
    (fuel : Nat) (args : List Val) : StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first
    | exact StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel _
    | stack_neutral_step

theorem flush_RL_stack (E : Env)
    (hc : E.CallsFit [("add_pair_to_block", 0), ("init_RL", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.flush_RL
