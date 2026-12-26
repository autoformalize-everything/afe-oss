import fn.BZ2_bzflush.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzflush` needs no stack

The function has no `alloca` and makes no call, so its bound is 0 bytes (`bridge/README.md`, "The
stack").
-/

namespace Bzip2.Bridge.Fn.BZ2_bzflush

open Bzip2.Bridge

/-- The one block of `BZ2_bzflush` is neutral. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb => by unfold step bb; stack_neutral

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel .bb

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- **`BZ2_bzflush` needs no stack**: in any `Env`, from any memory `m` with `StackRoom E m 0`, on
any arguments and with any fuel, the run never stops with `Stop.stack`, and when it returns the
live stack objects are those of `m`. -/
theorem BZ2_bzflush_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzflush
