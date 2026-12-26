import fn.BZ2_bzBuffToBuffDecompress.Lifted
import fn.BZ2_bzDecompressEnd.Spec
import Bzip2.Bridge.Proofs.Ops

/-!
# Terminal branches of `BZ2_bzBuffToBuffDecompress`

Every path after a completed decompression call closes the stream.  These lemmas
step the lifted blocks at `bzlib.c:1332-1350` using the callee's `Spec`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (Layout Allocator AllocatorState ClosePre
  TeardownSpec)

/-- The common teardown call on a terminal branch. -/
private theorem close_call (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState)
    (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) :
    (E.call "BZ2_bzDecompressEnd" [.ptr d.arg]).run s.memory =
      .ok (.int 32 (Bits.ofBitVec (0 : BitVec 32)), (d.closedState a s).memory) := by
  exact (hend.2 d a s room pre teardown).1

/-- After an error from the decompression call, the wrapper frees the stream and
returns that error (`bzlib.c:1348-1350`). -/
theorem error_suffix (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState)
    (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) (err : BitVec 32) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb53 d.arg (Bits.ofBitVec err))).run s.memory =
      .ok (Bits.ofBitVec err, (d.closedState a s).memory) := by
  simp only [run_step_succ, step, bb53, run_bind, close_call E hend d a s room pre teardown,
    Val.asInt, run_pure, bb55, Bits.phi]
  rfl

/-- When the call returns `BZ_OK` with output space left, the wrapper closes the
stream and reports `BZ_UNEXPECTED_EOF` (`bzlib.c:1340-1343`). -/
theorem eof_suffix (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState)
    (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb49 d.arg)).run s.memory =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (-7)), (d.closedState a s).memory) := by
  simp only [run_step_succ, step, bb49, run_bind, close_call E hend d a s room pre teardown,
    Val.asInt, run_pure, bb55]
  rfl

/-- When the call returns `BZ_OK` with no output space, the wrapper closes the
stream and reports `BZ_OUTBUFF_FULL` (`bzlib.c:1344-1346`). -/
theorem full_suffix (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState)
    (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb51 d.arg)).run s.memory =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (-8)), (d.closedState a s).memory) := by
  simp only [run_step_succ, step, bb51, run_bind, close_call E hend d a s room pre teardown,
    Val.asInt, run_pure, bb55]
  rfl

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
