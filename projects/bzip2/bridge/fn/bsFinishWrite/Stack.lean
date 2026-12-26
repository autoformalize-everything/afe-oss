import fn.bsFinishWrite.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Bridge

/-- Each block uses no stack space and makes no calls. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb1 .. => by unfold step bb1; stack_neutral
  | .bb4 .. => by unfold step bb4; stack_neutral
  | .bb24 => by unfold step bb24; stack_neutral

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first
    | apply StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb _)
    | stack_neutral_step

/-- `bsFinishWrite` needs zero bytes of stack on any input. -/
theorem bsFinishWrite_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.bsFinishWrite
