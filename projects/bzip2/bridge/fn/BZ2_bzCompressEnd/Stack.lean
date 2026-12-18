import fn.BZ2_bzCompressEnd.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzCompressEnd` needs no stack

`BZ2_bzCompressEnd_stack` is the stack bound of `BZ2_bzCompressEnd` (`bridge/README.md`, "The
stack"). From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every
input, undefined behaviour included, the run never stops with `Stop.stack`, and when it returns
the live stack objects are those it started with.

`BZ2_bzCompressEnd` makes calls, so the theorem assumes of the functions it calls what their own
bounds say (`Env.CallsFit`): the calls use no stack of the semantics' objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Every block of `BZ2_bzCompressEnd` is neutral: it makes no `alloca` and its calls fit (`hc`),
so from a memory with room it never stops with `Stop.stack` and leaves the live stack objects as
they were. -/
theorem step_neutral (E : Env) (hc : E.CallsFit fun _ => True) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb2 .. => by
    unfold step bb2
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb8 .. => by
    unfold step bb8
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb13 .. => by
    unfold step bb13
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb17 .. => by
    unfold step bb17
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb25 .. => by
    unfold step bb25
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb29 .. => by
    unfold step bb29
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb37 .. => by
    unfold step bb37
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb41 .. => by
    unfold step bb41
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb49 .. => by
    unfold step bb49
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step
  | .bb57 .. => by
    unfold step bb57
    repeat' first
      | exact StackNeutral.callInd_neutral hc (fun _ => trivial) _ _
      | stack_neutral_step

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit fun _ => True) (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit fun _ => True) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **`BZ2_bzCompressEnd` needs no stack**: in any `Env` whose calls fit, from any memory `m` with
`StackRoom E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and
when it returns the live stack objects take what they took in `m`. -/
theorem BZ2_bzCompressEnd_stack (E : Env) (hc : E.CallsFit fun _ => True) (m : Mem) (args : List
    Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') → Mem.stackUse m' = Mem.stackUse m :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd
