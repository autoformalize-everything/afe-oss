import fn.isempty_RL.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.isempty_RL

open Bzip2.Bridge

theorem step_neutral (E : Env) : ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb3 .. => by unfold step bb3; stack_neutral
  | .bb8 => by unfold step bb8; stack_neutral
  | .bb9 .. => by unfold step bb9; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (p : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel p) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb p)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- No block allocates or calls out. The bound holds even for invalid arguments. -/
theorem isempty_RL_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.isempty_RL
