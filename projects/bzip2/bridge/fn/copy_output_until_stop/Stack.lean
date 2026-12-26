import fn.copy_output_until_stop.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.copy_output_until_stop

open Bzip2.Bridge

/-- Every block only accesses existing objects. In particular, no block allocates a frame. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb1 .. => by unfold step bb1; stack_neutral
  | .bb7 .. => by unfold step bb7; stack_neutral
  | .bb14 .. => by unfold step bb14; stack_neutral
  | .bb49 .. => by unfold step bb49; stack_neutral
  | .bb55 .. => by unfold step bb55; stack_neutral
  | .bb56 .. => by unfold step bb56; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- A zero-byte stack budget suffices for every argument, memory and fuel. -/
theorem copy_output_until_stop_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.copy_output_until_stop
