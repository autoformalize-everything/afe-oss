import fn.mmed3.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.mmed3

open Bzip2.Bridge

theorem step_neutral (E : Env) : ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (a b c : Bits 8) :
    StackNeutral E (fun _ => True) (lifted E fuel a b c) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb a b c)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- The one block allocates nothing and calls nothing. The bound holds on every input,
undefined bytes and wrong arguments included. -/
theorem mmed3_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.mmed3
