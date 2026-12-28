import fn.BZ2_bzWriteClose.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose

open Bzip2.Bridge

/-- The wrapper has no local frame; its only callee requires 5312 bytes. -/
theorem BZ2_bzWriteClose_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bzWriteClose64", 5312)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5312) (m := m) (hm := hs)
  have block : ∀ l, StackWithin E 5312 (fun _ => True) (step E l) := by
    intro l
    cases l
    simp only [step, bb]
    exact StackWithin.bind (P := fun _ => True)
      (StackWithin.call (hc _ 5312 (.inl (by decide))) (by decide) _)
      (fun _ _ => (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312)
  have run : ∀ l, StackWithin E 5312 (fun _ => True) (Step.run (step E) fuel l) :=
    fun l => StackWithin.stepRun (step E) (fun _ => True)
      (fun l _ => by simpa using block l) fuel l trivial
  unfold entry
  split
  · repeat' first
      | exact run _
      | (refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_)
      | exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312

end Bzip2.Bridge.Fn.BZ2_bzWriteClose
