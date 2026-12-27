import fn.BZ2_bzReadGetUnused.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge

/-- No block allocates stack space or calls another function. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l) := by
  intro l
  cases l <;> simp only [step, bb, bb5, bb7, bb8, bb10, bb13, bb17, bb19, bb20,
    bb22, bb25, bb29, bb31, bb32, bb34, bb37, bb39, bb40, bb42, bb44, bb51] <;>
    stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (arg arg1 arg2 arg3 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg1 arg2 arg3) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg arg1 arg2 arg3)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- The stack bound is zero on every input, including calls that stop with undefined behaviour. -/
theorem BZ2_bzReadGetUnused_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
