import fn.default_bzalloc.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `default_bzalloc` needs no stack

`default_bzalloc_stack` is the stack bound of `default_bzalloc` (`bridge/README.md`, "The stack").
From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every input,
undefined behaviour included, the run never stops with `Stop.stack`, and when it returns the live
stack objects are those it started with.

The function calls `malloc`, so the theorem assumes of it what its bound says (`Env.CallsFit`): an
external function, bound 0.
-/

namespace Bzip2.Bridge.Fn.default_bzalloc

open Bzip2.Bridge

/-- The one block of `default_bzalloc` is neutral: it makes no `alloca` and its call fits (`hc`). -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("malloc", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc

/-- The block, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("malloc", 0)]) (fuel : Nat) (arg : Ptr)
    (arg1 arg2 : Bits 32) : StackNeutral E (fun _ => True) (lifted E fuel arg arg1 arg2) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg1 arg2)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit [("malloc", 0)]) (fuel : Nat)
    (args : List Val) : StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **`default_bzalloc` needs no stack**: in any `Env` whose `malloc` fits, from any memory `m`
with `StackRoom E m 0`, on any arguments and with any fuel, the run never stops with
`Stop.stack`, and when it returns the live stack objects take what they took in `m`. -/
theorem default_bzalloc_stack (E : Env) (hc : E.CallsFit [("malloc", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.default_bzalloc
