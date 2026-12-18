import fn.myfeof.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `myfeof` needs no stack

`myfeof_stack` is the stack bound of `myfeof` (`bridge/README.md`, "The stack"). From a memory
with room for `0` bytes of stack objects (`StackRoom E m 0`), on every input, undefined behaviour
included, the run never stops with `Stop.stack`, and when it returns the live stack objects are
those it started with.

`myfeof` makes calls, so the theorem assumes of the functions it calls what their own bounds say
(`Env.CallsFit`): the calls use no stack of the semantics' objects.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Every block of `myfeof` is neutral: it makes no `alloca` and its calls fit (`hc`), so from a
memory with room it never stops with `Stop.stack` and leaves the live stack objects as they were. -/
theorem step_neutral (E : Env) (hc : E.CallsFit (· ∈ ["fgetc", "ungetc"])) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | stack_neutral_step
  | .bb3 .. => by
    unfold step bb3
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | stack_neutral_step
  | .bb5 .. => by
    unfold step bb5
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | stack_neutral_step

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit (· ∈ ["fgetc", "ungetc"])) (fuel : Nat) (arg :
    Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit (· ∈ ["fgetc", "ungetc"])) (fuel : Nat) (args :
    List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **`myfeof` needs no stack**: in any `Env` whose calls fit, from any memory `m` with `StackRoom
E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and when it
returns the live stack objects take what they took in `m`. -/
theorem myfeof_stack (E : Env) (hc : E.CallsFit (· ∈ ["fgetc", "ungetc"])) (m : Mem) (args : List
    Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') → Mem.stackUse m' = Mem.stackUse m :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.myfeof
