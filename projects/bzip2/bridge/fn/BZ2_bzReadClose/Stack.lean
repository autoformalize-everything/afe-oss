import fn.BZ2_bzReadClose.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzReadClose` needs no stack

`BZ2_bzReadClose_stack` is the stack bound (`bridge/README.md`, "The stack"): on every input,
undefined behaviour included, and with any fuel, the run never stops with `Stop.stack`, and when it
returns the live stack objects are those it started with. It assumes of the two callees what their
own bounds say (`Env.CallsFit`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge

/-- Every block preserves the caller's stack when its calls do. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("BZ2_bzDecompressEnd", 0), ("free", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l) := by
  intro l
  cases l <;> simp only [step, bb, bb3, bb4, bb6, bb10, bb12, bb13, bb15, bb22, bb24, bb25, bb27,
    bb30, bb34, bb37, bb39] <;>
    stack_neutral_calls hc

/-- The lifted function has no stack allocation. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("BZ2_bzDecompressEnd", 0), ("free", 0)])
    (fuel : Nat) (arg arg1 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg1) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg arg1)

/-- The entry point preserves the caller's stack for any argument list. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit [("BZ2_bzDecompressEnd", 0), ("free", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **No stack is needed**, on every input and at every fuel. -/
theorem BZ2_bzReadClose_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bzDecompressEnd", 0), ("free", 0)]) (m : Mem) (args : List Val)
    (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzReadClose
