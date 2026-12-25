import fn.default_bzfree.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# Stack bound for `default_bzfree`

The blocks allocate no stack objects. The external call on the non-null path
(`bzlib.c:111`) has a zero-byte bound.
-/

namespace Bzip2.Bridge.Fn.default_bzfree

open Bzip2.Bridge

private theorem step_neutral (E : Env) (hc : E.CallsFit [("free", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb _ => by unfold step bb; stack_neutral
  | .bb2 _ => by unfold step bb2; stack_neutral_calls hc
  | .bb3 => by unfold step bb3; stack_neutral

private theorem lifted_neutral (E : Env) (hc : E.CallsFit [("free", 0)])
    (fuel : Nat) (opaquePtr addr : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel opaquePtr addr) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb addr)

/-- On every input and with any fuel, the entry point uses no additional stack
room and preserves the caller's live stack objects on return. -/
theorem default_bzfree_stack (E : Env) (hc : E.CallsFit [("free", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackNeutral.bound _ hs
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

end Bzip2.Bridge.Fn.default_bzfree
