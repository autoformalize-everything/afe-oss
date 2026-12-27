import fn.BZ2_bzerror.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge

theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (arg arg1 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg1) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg arg1)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- Every run needs zero stack bytes, including runs that stop for another reason. -/
theorem BZ2_bzerror_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzerror
