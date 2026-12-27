import fn.BZ2_bzRead.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzRead`: its stack

No block has an `alloca`. The most that a call borrows is the 16 bytes of `BZ2_bzDecompress`
(`bzlib.c:1202`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge

/-- The call of `BZ2_bzDecompress` is the only block that borrows stack space. -/
theorem bb103_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("myfeof", 0), ("fread", 0), ("BZ2_bzDecompress", 16)])
    (arg : Ptr) (arg3 : Bits 32) (i : Ptr) :
    StackWithin E 16 (fun _ => True) (step E (.bb103 arg arg3 i)) := by
  unfold step bb103
  apply StackWithin.bind
  · exact (by stack_neutral : StackNeutral E (fun _ => True) (gep i [5016])).within 16
  · intro _ _
    apply StackWithin.bind
    · apply StackWithin.bind
      · exact StackWithin.call (hc _ 16 (.inl (by decide))) (by decide) _
      · intro _ _
        exact (by stack_neutral : StackNeutral E (fun _ => True) (Val.asInt 32 _)).within 16
    · intro _ _
      apply StackNeutral.within 16
      stack_neutral

/-- Every lifted block stays within the 16 bytes. -/
theorem step_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("myfeof", 0), ("fread", 0), ("BZ2_bzDecompress", 16)]) (l : Label) :
    StackWithin E 16 (fun _ => True) (step E l) := by
  cases l
  case bb103 arg arg3 i => exact bb103_within E hc arg arg3 i
  all_goals
    apply StackNeutral.within 16
    simp only [step, bb, bb5, bb6, bb8, bb16, bb18, bb19, bb21, bb24, bb28, bb30, bb31, bb33,
      bb36, bb38, bb40, bb41, bb43, bb46, bb51, bb56, bb58, bb59, bb61, bb64, bb69, bb74, bb85,
      bb87, bb88, bb90, bb93, bb109, bb111, bb112, bb114, bb119, bb125, bb130, bb135, bb137,
      bb138, bb140, bb143, bb145, bb147, bb148, bb150, bb152, bb157, bb162, bb164, bb165, bb167,
      bb171]
    stack_neutral_calls hc

/-- **On every input and with any fuel, 16 bytes of stack are enough**, and the live stack objects
are as they were on return. -/
theorem BZ2_bzRead_stack (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("myfeof", 0), ("fread", 0), ("BZ2_bzDecompress", 16)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 16) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 16) (m := m) (hm := hs)
  have run : ∀ l, StackWithin E 16 (fun _ => True) (Step.run (step E) fuel l) := fun l =>
    StackWithin.stepRun (step E) (fun _ => True) (fun l _ => by simpa using step_within E hc l)
      fuel l trivial
  unfold entry
  split
  · repeat' first
      | exact run _
      | (refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_)
      | exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16

end Bzip2.Bridge.Fn.BZ2_bzRead
