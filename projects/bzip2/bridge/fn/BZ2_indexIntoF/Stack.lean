import fn.BZ2_indexIntoF.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! The binary search allocates no stack objects and calls no other function. -/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF

open Bzip2.Bridge

theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb4 .. => by unfold step bb4; stack_neutral
  | .bb16 .. => by unfold step bb16; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Bits 32) (arg3 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg3) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg arg3)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- No run of `BZ2_indexIntoF` needs stack space, including runs that stop for another reason. -/
theorem BZ2_indexIntoF_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.BZ2_indexIntoF
