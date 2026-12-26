import fn.generateMTFValues.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
Control-flow facts for the two exits of the main loop in `generateMTFValues`.
The first compares the processed-block index with `s->nblock`
(`compress.c:163`); the second skips run encoding when no zero run is pending
(`compress.c:212`). These equalities hold for every memory and environment.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge

/-- At the end of the block scan, the loop head advances to the pending-run test. -/
theorem scan_exit (E : Env) (m : Mem) (fuel : Nat) (arg i i13 i15 i17 p : Ptr)
    (i20 wr pending : Bits 32) (nblock : Nat)
    (hgep : (gep arg [108]).run m = .ok (p, m))
    (hload : (load 32 p 4).run m = .ok (BitVec.ofNat 32 nblock, m)) :
    (Step.run (step E) (fuel + 1)
      (.bb41 wr pending (BitVec.ofNat 32 nblock) arg i i13 i15 i17 i20)).run m =
    (Step.run (step E) fuel (.bb135 arg i17 i20 wr pending)).run m := by
  rw [run_step_succ]
  simp only [step, bb41, run_bind, hgep, hload, bits_simp, Bits.run_branch]
  have hlt : (BitVec.ofNat 32 nblock).slt (BitVec.ofNat 32 nblock) = false := by
    simp [BitVec.slt]
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- When no zero run is pending, the final EOB write is the next block. -/
theorem no_pending (E : Env) (m : Mem) (fuel : Nat) (arg i17 : Ptr)
    (i20 wr : Bits 32) :
    (Step.run (step E) (fuel + 1)
      (.bb135 arg i17 i20 wr (BitVec.ofNat 32 0))).run m =
    (Step.run (step E) fuel (.bb165 wr arg i17 i20)).run m := by
  rw [run_step_succ]
  simp only [step, bb135, bits_simp, Bits.run_branch, run_bind]
  rfl

end Bzip2.Bridge.Fn.generateMTFValues
