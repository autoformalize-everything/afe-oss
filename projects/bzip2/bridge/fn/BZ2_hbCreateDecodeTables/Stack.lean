import fn.BZ2_hbCreateDecodeTables.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_hbCreateDecodeTables` needs no stack

`BZ2_hbCreateDecodeTables_stack` is the stack bound of `BZ2_hbCreateDecodeTables`
(`bridge/README.md`, "The stack"). From a memory with room for `0` bytes of stack objects
(`StackRoom E m 0`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the live stack objects are those it started with.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge

/-- Every block of `BZ2_hbCreateDecodeTables` is neutral: it makes no `alloca`, so from a memory
with room it never stops with `Stop.stack` and leaves the live stack objects as they were. -/
theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb12 .. => by unfold step bb12; stack_neutral
  | .bb14 .. => by unfold step bb14; stack_neutral
  | .bb16 .. => by unfold step bb16; stack_neutral
  | .bb22 .. => by unfold step bb22; stack_neutral
  | .bb27 .. => by unfold step bb27; stack_neutral
  | .bb30 .. => by unfold step bb30; stack_neutral
  | .bb33 .. => by unfold step bb33; stack_neutral
  | .bb35 .. => by unfold step bb35; stack_neutral
  | .bb41 .. => by unfold step bb41; stack_neutral
  | .bb43 .. => by unfold step bb43; stack_neutral
  | .bb56 .. => by unfold step bb56; stack_neutral
  | .bb58 .. => by unfold step bb58; stack_neutral
  | .bb70 .. => by unfold step bb70; stack_neutral
  | .bb72 .. => by unfold step bb72; stack_neutral
  | .bb78 .. => by unfold step bb78; stack_neutral
  | .bb80 .. => by unfold step bb80; stack_neutral
  | .bb96 .. => by unfold step bb96; stack_neutral
  | .bb98 .. => by unfold step bb98; stack_neutral
  | .bb100 .. => by unfold step bb100; stack_neutral
  | .bb115 .. => by unfold step bb115; stack_neutral

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (fuel : Nat) (arg : Ptr) (arg6 : Ptr) (arg7 : Ptr) (arg8 : Ptr)
    (arg9 : Bits 32) (arg10 : Bits 32) (arg11 : Bits 32) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg6 arg7 arg8 arg9 arg10 arg11) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb arg arg6 arg7 arg8 arg9 arg10 arg11)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- **`BZ2_hbCreateDecodeTables` needs no stack**: in any `Env`, from any memory `m` with
`StackRoom E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and
when it returns the live stack objects take what they took in `m`. -/
theorem BZ2_hbCreateDecodeTables_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat) (hs :
    StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
