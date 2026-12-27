import fn.BZ2_bzWriteOpen.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! The lifted write opener has no local stack objects. Its four call targets use no
bridge stack space when the environment meets their call bounds. -/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge

theorem step_neutral (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzCompressInit", 0), ("free", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l) := by
  intro l
  cases l <;>
    (simp only [step, bb, bb6, bb7, bb9, bb11, bb25, bb27, bb28, bb30,
      bb33, bb36, bb38, bb39, bb41, bb44, bb48, bb50, bb51, bb53,
      bb56, bb58, bb59, bb61, bb63, bb80, bb82, bb83, bb85, bb87, bb89, bb94]
     stack_neutral_calls hc)

theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzCompressInit", 0), ("free", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first
    | exact StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel _
    | stack_neutral_step

theorem BZ2_bzWriteOpen_stack (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzCompressInit", 0), ("free", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
