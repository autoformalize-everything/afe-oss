import fn.BZ2_bz__AssertH__fail.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bz__AssertH__fail` needs no stack

`BZ2_bz__AssertH__fail_stack` is the stack bound of `BZ2_bz__AssertH__fail` (`bridge/README.md`,
"The stack"). From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every
input, undefined behaviour included, the run never stops with `Stop.stack`, and when it returns
the live stack objects are those it started with.

`BZ2_bz__AssertH__fail` makes calls, so the theorem assumes of the functions it calls what their
own bounds say (`Env.CallsFit`): the calls use no stack of the semantics' objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail

open Bzip2.Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Every block of `BZ2_bz__AssertH__fail` is neutral: it makes no `alloca` and its calls fit
(`hc`), so from a memory with room it never stops with `Stop.stack` and leaves the live stack
objects as they were. -/
theorem step_neutral (E : Env) (hc : E.CallsFit (· ∈ ["BZ2_bzlibVersion", "fprintf", "exit"])) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | (apply StackNeutral.CallsFit.neutral hc; decide)
      | stack_neutral_step
  | .bb4 .. => by
    unfold step bb4
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | (apply StackNeutral.CallsFit.neutral hc; decide)
      | stack_neutral_step
  | .bb7 .. => by
    unfold step bb7
    repeat' first
      | (apply StackNeutral.callExt_neutral hc; decide)
      | (apply StackNeutral.CallsFit.neutral hc; decide)
      | stack_neutral_step

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit (· ∈ ["BZ2_bzlibVersion", "fprintf", "exit"]))
    (fuel : Nat) (arg : Bits 32) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit (· ∈ ["BZ2_bzlibVersion", "fprintf", "exit"]))
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

set_option linter.style.nameCheck false in
/-- **`BZ2_bz__AssertH__fail` needs no stack**: in any `Env` whose calls fit, from any memory `m`
with `StackRoom E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`,
and when it returns the live stack objects take what they took in `m`. -/
theorem BZ2_bz__AssertH__fail_stack (E : Env) (hc : E.CallsFit (· ∈ ["BZ2_bzlibVersion",
    "fprintf", "exit"])) (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') → Mem.stackUse m' = Mem.stackUse m :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bz__AssertH__fail
