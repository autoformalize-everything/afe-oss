import fn.bsPutUInt32.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.bsPutUInt32

open Bzip2.Bridge

theorem step_neutral (E : Env) (hc : E.CallsFit [("bsW", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc

theorem lifted_neutral (E : Env) (hc : E.CallsFit [("bsW", 0)]) (fuel : Nat)
    (arg : Ptr) (arg1 : Bits 32) : StackNeutral E (fun _ => True) (lifted E fuel arg arg1) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg arg1)

theorem entry_neutral (E : Env) (hc : E.CallsFit [("bsW", 0)]) (fuel : Nat)
    (args : List Val) : StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- The four calls to `bsW` use at most their callee's zero-byte stack budget. -/
theorem bsPutUInt32_stack (E : Env) (hc : E.CallsFit [("bsW", 0)]) (m : Mem)
    (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.bsPutUInt32
