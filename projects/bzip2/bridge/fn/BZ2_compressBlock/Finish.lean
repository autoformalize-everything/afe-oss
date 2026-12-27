import fn.BZ2_compressBlock.Lifted
import Bzip2.Bridge.Proofs.Ops

/-! # The return after a nonfinal block

Once the header and optional block payload have been written, the branch at
`compress.c:657` returns directly for a nonfinal block. This lemma closes that
path independently of the state established by the preceding callees.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge

/-- The nonfinal branch of `compress.c:657` takes exactly two more block steps
and leaves memory as it was at the end of the block writer. -/
theorem nonfinal_return (E : Env) (p : Ptr) (m : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb69 p (Bits.ofBitVec (0 : BitVec 8)))).run m =
      .ok ((), m) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp [run_step_succ, step, bb69, bb83, bits_simp, Bits.run_branch]
  rfl

/-- A final block enters the trailer writer after the test at `compress.c:657`.
The decision does not access memory, so it applies after either the empty or
nonempty payload path. -/
theorem final_to_trailer (E : Env) (p : Ptr) (m : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb69 p (Bits.ofBitVec (1 : BitVec 8)))).run m =
      (Step.run (step E) fuel (.bb71 p)).run m := by
  rw [run_step_succ]
  simp only [step, bb69, bits_simp]
  rfl

/-- After `bsFinishWrite` succeeds (`compress.c:665`), the final path returns
in two block steps and retains the callee's exact memory. -/
theorem final_return (E : Env) (p : Ptr) (m m' : Mem) (v : Val) (fuel : Nat)
    (hcall : (E.call "bsFinishWrite" [.ptr p]).run m = .ok (v, m')) :
    (Step.run (step E) (fuel + 2) (.bb82 p)).run m = .ok ((), m') := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [run_step_succ, step, bb82, bb83, run_bind, hcall, run_pure]

end Bzip2.Bridge.Fn.BZ2_compressBlock
