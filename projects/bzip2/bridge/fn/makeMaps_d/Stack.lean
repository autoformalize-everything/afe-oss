import fn.makeMaps_d.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `makeMaps_d` needs no stack

`makeMaps_d_stack` is the stack bound of `makeMaps_d` (`bridge/README.md`, "The stack"). The
lifted code has no `alloca` and makes no call, so from a memory with room for `0` bytes of stack
objects (`StackRoom E m 0`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the live stack objects are those it started with.
-/

namespace Bzip2.Bridge.Fn.makeMaps_d

open Bzip2.Bridge

/-- Every block of `makeMaps_d` is neutral: it makes no `alloca` and no call. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb1 .. => by unfold step bb1; stack_neutral
  | .bb3 .. => by unfold step bb3; stack_neutral
  | .bb9 .. => by unfold step bb9; stack_neutral
  | .bb20 .. => by unfold step bb20; stack_neutral
  | .bb22 => by unfold step bb22; stack_neutral

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- **`makeMaps_d` needs no stack**: in any `Env`, from any memory `m` with `StackRoom E m 0`, on
any arguments and with any fuel, the run never stops with `Stop.stack`, and when it returns the
live stack objects take what they took in `m`. -/
theorem makeMaps_d_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.makeMaps_d
