import fn.add_pair_to_block.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `add_pair_to_block` needs no stack

`add_pair_to_block_stack` is the stack bound of `add_pair_to_block` (`bridge/README.md`, "The
stack"). From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every
input, undefined behaviour included, the run never stops with `Stop.stack`, and when it returns
the live stack objects are those it started with.
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block

open Bzip2.Bridge

/-- Every block of `add_pair_to_block` is neutral: it makes no `alloca`, so from a memory with
room it never stops with `Stop.stack` and leaves the live stack objects as they were. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb3 .. => by unfold step bb3; stack_neutral
  | .bb7 .. => by unfold step bb7; stack_neutral
  | .bb23 .. => by unfold step bb23; stack_neutral
  | .bb31 .. => by unfold step bb31; stack_neutral
  | .bb41 .. => by unfold step bb41; stack_neutral
  | .bb60 .. => by unfold step bb60; stack_neutral
  | .bb88 .. => by unfold step bb88; stack_neutral
  | .bb144 .. => by unfold step bb144; stack_neutral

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

/-- **`add_pair_to_block` needs no stack**: in any `Env`, from any memory `m` with `StackRoom E m
0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and when it returns
the live stack objects take what they took in `m`. -/
theorem add_pair_to_block_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom
    E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.add_pair_to_block
