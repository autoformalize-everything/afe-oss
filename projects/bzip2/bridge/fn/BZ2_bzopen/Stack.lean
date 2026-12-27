import fn.BZ2_bzopen.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzopen

open Bzip2.Bridge

/-- The wrapper has no local stack object; its only call needs 5040 bytes. -/
theorem step_within (E : Env)
    (hc : E.CallsFit [("bzopen_or_bzdopen", 5040)]) :
    ∀ l, StackWithin E 5040 (fun s => ∀ l', s = .jump l' → True) (step E l)
  | .bb .. => by
    unfold step bb
    refine StackWithin.bind_neutral
      (StackWithin.bind_neutral
        (StackWithin.call (d := 5040)
          (hc "bzopen_or_bzdopen" 5040 (.inl (by decide))) (by decide) _)
        (fun _ _ => by stack_neutral))
      (fun _ _ => by stack_neutral)

theorem lifted_within (E : Env)
    (hc : E.CallsFit [("bzopen_or_bzdopen", 5040)]) (fuel : Nat) (path mode : Ptr) :
    StackWithin E 5040 (fun _ => True) (lifted E fuel path mode) := by
  unfold lifted
  exact StackWithin.stepRun (step E) (fun _ => True) (fun l _ => step_within E hc l)
    fuel (.bb path mode) trivial

/-- All inputs and all fuel counts fit when the callee fits its bound. -/
theorem BZ2_bzopen_stack (E : Env)
    (hc : E.CallsFit [("bzopen_or_bzdopen", 5040)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5040) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5040) (m := m) (hm := hs)
  unfold entry
  split
  · refine StackNeutral.bind_within (by stack_neutral) fun _ _ => ?_
    refine StackNeutral.bind_within (by stack_neutral) fun _ _ => ?_
    refine StackWithin.bind_neutral (lifted_within E hc fuel _ _) fun _ _ => ?_
    exact (by stack_neutral)
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5040

end Bzip2.Bridge.Fn.BZ2_bzopen
