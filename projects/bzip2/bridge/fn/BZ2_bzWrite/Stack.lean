import fn.BZ2_bzWrite.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzWrite`: its stack

No block has an `alloca`. The most that a call borrows is the 5312 bytes of `BZ2_bzCompress`
(`bzlib.c:990`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge

/-- The call of `BZ2_bzCompress` is in the only block that borrows stack space. -/
theorem bb64_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0)]) (arg i : Ptr) :
    StackWithin E 5312 (fun _ => True) (step E (.bb64 arg i)) := by
  unfold step bb64
  repeat' first
    | (refine StackWithin.call (hc _ 5312 (.inl (by decide))) (by decide) _)
    | (refine StackNeutral.within 5312 ?_; stack_neutral; done)
    | (refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_)

/-- Every lifted block stays within the 5312 bytes. -/
theorem step_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0)]) (l : Label) :
    StackWithin E 5312 (fun _ => True) (step E l) := by
  cases l
  case bb64 arg i => exact bb64_within E hc arg i
  all_goals
    apply StackNeutral.within 5312
    simp only [step, bb, bb5, bb6, bb8, bb16, bb18, bb19, bb21, bb24, bb28, bb30, bb31, bb33,
      bb36, bb41, bb43, bb44, bb46, bb49, bb51, bb53, bb54, bb56, bb59, bb74, bb76, bb77, bb79,
      bb82, bb87, bb100, bb105, bb107, bb108, bb110, bb114, bb119, bb121, bb122, bb124, bb128]
    stack_neutral_calls hc

/-- **On every input and with any fuel, 5312 bytes of stack are enough**, and the live stack
objects are as they were on return. -/
theorem BZ2_bzWrite_stack (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5312) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5312) (m := m) (hm := hs)
  have run : ∀ l, StackWithin E 5312 (fun _ => True) (Step.run (step E) fuel l) := fun l =>
    StackWithin.stepRun (step E) (fun _ => True) (fun l _ => by simpa using step_within E hc l)
      fuel l trivial
  unfold entry
  split
  · repeat' first
      | exact run _
      | (refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_)
      | exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312

end Bzip2.Bridge.Fn.BZ2_bzWrite
