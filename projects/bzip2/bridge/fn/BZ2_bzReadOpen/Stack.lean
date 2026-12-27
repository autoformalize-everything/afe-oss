import fn.BZ2_bzReadOpen.Lifted
import Bzip2.Bridge.Proofs.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge

/-- Every block preserves the caller's stack when its calls do. -/
theorem step_neutral (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzDecompressInit", 0),
      ("free", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l) := by
  intro l
  cases l <;> simp only [step, bb, bb8, bb9, bb11, bb13, bb15, bb19, bb23,
    bb27, bb29, bb33, bb35, bb36, bb38, bb41, bb44, bb46, bb47, bb49,
    bb52, bb56, bb58, bb59, bb61, bb64, bb66, bb67, bb69, bb71, bb82,
    bb84, bb96, bb100, bb102, bb103, bb105, bb107, bb109, bb120] <;>
    stack_neutral_calls hc

/-- The lifted function has no stack allocation. -/
theorem lifted_neutral (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzDecompressInit", 0),
      ("free", 0)]) (fuel : Nat) (arg arg3 : Ptr) (arg4 arg5 : Bits 32) (arg6 : Ptr)
    (arg7 : Bits 32) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg3 arg4 arg5 arg6 arg7) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel
    (.bb arg arg3 arg4 arg5 arg6 arg7)

/-- The entry point preserves the caller's stack for any argument list. -/
theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzDecompressInit", 0),
      ("free", 0)]) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- Zero stack bytes suffice on every input and at every fuel. -/
theorem BZ2_bzReadOpen_stack (E : Env)
    (hc : E.CallsFit [("ferror", 0), ("malloc", 0), ("BZ2_bzDecompressInit", 0),
      ("free", 0)]) (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
