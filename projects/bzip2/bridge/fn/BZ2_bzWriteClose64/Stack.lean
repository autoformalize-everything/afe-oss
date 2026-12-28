import fn.BZ2_bzWriteClose64.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! The close routine has no local stack objects. Its largest callee uses 5312 bytes. -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge

private theorem bb62_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0), ("fflush", 0),
      ("BZ2_bzCompressEnd", 0), ("free", 0)])
    (arg : Ptr) (arg2 : Bits 32) (arg3 arg4 arg5 arg6 i : Ptr) :
    StackWithin E 5312 (fun _ => True) (step E (.bb62 arg arg2 arg3 arg4 arg5 arg6 i)) := by
  unfold step bb62
  repeat' first
    | (refine StackWithin.call (hc _ 5312 (.inl (by decide))) (by decide) _)
    | (refine StackNeutral.within 5312 ?_; stack_neutral; done)
    | (refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ => ?_)

private theorem step_within (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0), ("fflush", 0),
      ("BZ2_bzCompressEnd", 0), ("free", 0)]) (l : Label) :
    StackWithin E 5312 (fun _ => True) (step E l) := by
  cases l
  case bb62 arg arg2 arg3 arg4 arg5 arg6 i =>
    exact bb62_within E hc arg arg2 arg3 arg4 arg5 arg6 i
  all_goals
    apply StackNeutral.within 5312
    simp only [step, bb, bb8, bb10, bb11, bb13, bb16, bb20, bb22, bb23, bb25, bb28,
      bb30, bb35, bb37, bb38, bb40, bb43, bb45, bb46, bb48, bb49, bb51, bb52,
      bb54, bb55, bb57, bb74, bb76, bb77, bb79, bb82, bb87, bb100, bb105, bb107,
      bb108, bb110, bb114, bb119, bb121, bb126, bb134, bb136, bb137, bb139,
      bb143, bb145, bb149, bb151, bb155, bb157, bb161, bb163, bb167, bb169,
      bb170, bb172, bb174, bb178]
    stack_neutral_calls hc

/-- With the callees' stack bounds, every run stays within 5312 bytes and preserves
the caller's live stack objects on return. -/
theorem BZ2_bzWriteClose64_stack (E : Env) (hc : E.CallsFit
    [("ferror", 0), ("BZ2_bzCompress", 5312), ("fwrite", 0), ("fflush", 0),
      ("BZ2_bzCompressEnd", 0), ("free", 0)])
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

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
