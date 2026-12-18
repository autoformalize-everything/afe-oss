import fn.mainGtU.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `mainGtU` needs no stack

`mainGtU_stack` is the stack bound of `mainGtU` (`bridge/README.md`, "The stack"). From a memory
with room for `0` bytes of stack objects (`StackRoom E m 0`), on every input, undefined behaviour
included, the run never stops with `Stop.stack`, and when it returns the live stack objects are
those it started with.
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Bridge

/-- Every block of `mainGtU` is neutral: it makes no `alloca`, so from a memory with room it never
stops with `Stop.stack` and leaves the live stack objects as they were. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb18 .. => by unfold step bb18; stack_neutral
  | .bb24 .. => by unfold step bb24; stack_neutral
  | .bb36 .. => by unfold step bb36; stack_neutral
  | .bb42 .. => by unfold step bb42; stack_neutral
  | .bb54 .. => by unfold step bb54; stack_neutral
  | .bb60 .. => by unfold step bb60; stack_neutral
  | .bb72 .. => by unfold step bb72; stack_neutral
  | .bb78 .. => by unfold step bb78; stack_neutral
  | .bb90 .. => by unfold step bb90; stack_neutral
  | .bb96 .. => by unfold step bb96; stack_neutral
  | .bb108 .. => by unfold step bb108; stack_neutral
  | .bb114 .. => by unfold step bb114; stack_neutral
  | .bb126 .. => by unfold step bb126; stack_neutral
  | .bb132 .. => by unfold step bb132; stack_neutral
  | .bb144 .. => by unfold step bb144; stack_neutral
  | .bb150 .. => by unfold step bb150; stack_neutral
  | .bb162 .. => by unfold step bb162; stack_neutral
  | .bb168 .. => by unfold step bb168; stack_neutral
  | .bb180 .. => by unfold step bb180; stack_neutral
  | .bb186 .. => by unfold step bb186; stack_neutral
  | .bb198 .. => by unfold step bb198; stack_neutral
  | .bb204 .. => by unfold step bb204; stack_neutral
  | .bb216 .. => by unfold step bb216; stack_neutral
  | .bb222 .. => by unfold step bb222; stack_neutral
  | .bb226 .. => by unfold step bb226; stack_neutral
  | .bb236 .. => by unfold step bb236; stack_neutral
  | .bb242 .. => by unfold step bb242; stack_neutral
  | .bb252 .. => by unfold step bb252; stack_neutral
  | .bb258 .. => by unfold step bb258; stack_neutral
  | .bb270 .. => by unfold step bb270; stack_neutral
  | .bb276 .. => by unfold step bb276; stack_neutral
  | .bb286 .. => by unfold step bb286; stack_neutral
  | .bb292 .. => by unfold step bb292; stack_neutral
  | .bb304 .. => by unfold step bb304; stack_neutral
  | .bb310 .. => by unfold step bb310; stack_neutral
  | .bb320 .. => by unfold step bb320; stack_neutral
  | .bb326 .. => by unfold step bb326; stack_neutral
  | .bb338 .. => by unfold step bb338; stack_neutral
  | .bb344 .. => by unfold step bb344; stack_neutral
  | .bb354 .. => by unfold step bb354; stack_neutral
  | .bb360 .. => by unfold step bb360; stack_neutral
  | .bb372 .. => by unfold step bb372; stack_neutral
  | .bb378 .. => by unfold step bb378; stack_neutral
  | .bb388 .. => by unfold step bb388; stack_neutral
  | .bb394 .. => by unfold step bb394; stack_neutral
  | .bb406 .. => by unfold step bb406; stack_neutral
  | .bb412 .. => by unfold step bb412; stack_neutral
  | .bb422 .. => by unfold step bb422; stack_neutral
  | .bb428 .. => by unfold step bb428; stack_neutral
  | .bb440 .. => by unfold step bb440; stack_neutral
  | .bb446 .. => by unfold step bb446; stack_neutral
  | .bb456 .. => by unfold step bb456; stack_neutral
  | .bb462 .. => by unfold step bb462; stack_neutral
  | .bb474 .. => by unfold step bb474; stack_neutral
  | .bb480 .. => by unfold step bb480; stack_neutral
  | .bb490 .. => by unfold step bb490; stack_neutral
  | .bb496 .. => by unfold step bb496; stack_neutral
  | .bb513 .. => by unfold step bb513; stack_neutral

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Bits 32) (arg5 : Bits 32) (arg6 : Ptr) (arg7
    : Ptr) (arg8 : Bits 32) (arg9 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg5 arg6 arg7 arg8 arg9) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg arg5 arg6 arg7 arg8 arg9)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- **`mainGtU` needs no stack**: in any `Env`, from any memory `m` with `StackRoom E m 0`, on any
arguments and with any fuel, the run never stops with `Stop.stack`, and when it returns the live
stack objects take what they took in `m`. -/
theorem mainGtU_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.mainGtU
