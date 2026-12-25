import fn.BZ2_bzDecompressEnd.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzDecompressEnd` needs no stack

`BZ2_bzDecompressEnd_stack` is the stack bound of `BZ2_bzDecompressEnd` (`bridge/README.md`, "The
stack"). From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every
input, undefined behaviour included, the run never stops with `Stop.stack`, and when it returns
the live stack objects are those it started with.

`BZ2_bzDecompressEnd` makes calls, so the theorem assumes of the functions it calls what their own
bounds say (`Env.CallsFit`): the calls use no stack of the semantics' objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressEnd

open Bzip2.Bridge

/-- Every block of `BZ2_bzDecompressEnd` is neutral: it makes no `alloca` and its calls fit (`hc`),
so from a memory with room it never stops with `Stop.stack` and leaves the live stack objects as
they were. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("*", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc
  | .bb2 .. => by
    unfold step bb2
    stack_neutral_calls hc
  | .bb8 .. => by
    unfold step bb8
    stack_neutral_calls hc
  | .bb13 .. => by
    unfold step bb13
    stack_neutral_calls hc
  | .bb17 .. => by
    unfold step bb17
    stack_neutral_calls hc
  | .bb25 .. => by
    unfold step bb25
    stack_neutral_calls hc
  | .bb29 .. => by
    unfold step bb29
    stack_neutral_calls hc
  | .bb37 .. => by
    unfold step bb37
    stack_neutral_calls hc
  | .bb41 .. => by
    unfold step bb41
    stack_neutral_calls hc
  | .bb48 .. => by
    unfold step bb48
    stack_neutral_calls hc
  | .bb56 .. => by
    unfold step bb56
    stack_neutral_calls hc

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("*", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit [("*", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **`BZ2_bzDecompressEnd` needs no stack**: in any `Env` whose calls fit, from any memory `m` with
`StackRoom E m 0`, on any arguments and with any fuel, the run never stops with `Stop.stack`, and
when it returns the live stack objects take what they took in `m`. -/
theorem BZ2_bzDecompressEnd_stack (E : Env) (hc : E.CallsFit [("*", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzDecompressEnd
