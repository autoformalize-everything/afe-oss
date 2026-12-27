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

/-- The output-space field read by the `BZ_OK` branch (`bzlib.c:1338-1340`). -/
theorem avail_out_gep (d : Layout) (m : Mem) (obj : Obj)
    (hat : m[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size) :
    (gep d.arg [32]).run m = .ok (.mem d.stream.block (d.stream.offset + 32), m) := by
  unfold Layout.arg BZ2_bzDecompressEnd.Address.ptr
  rw [run_gep hat live]
  · simp
  · simp [inbounds]
    omega

theorem avail_out_read (d : Layout) (m : Mem) (obj : Obj) (n : BitVec 32)
    (hat : m[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size)
    (align : (d.stream.offset + 32) % 8 = 0)
    (value : decode 32 (readBytes obj.bytes (d.stream.offset + 32) 4) = some n) :
    (load 32 (.mem d.stream.block (d.stream.offset + 32)) 8).run m =
      .ok (Bits.ofBitVec n, m) := by
  apply run_load hat live (by omega) (by omega) (by exact_mod_cast align)
  convert value using 1
  congr 1

/-- The successful terminal block subtracts the remaining output space from `*destLen`,
closes the stream, and returns `BZ_OK` (`bzlib.c:1334-1337`). The two memory operations
are stated at the reached memory so this lemma also covers a destination length in a
different object from the stream. -/
theorem stream_end_suffix (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState) (destLen : Ptr)
    (obj : Obj) (remaining original : BitVec 32) (written : Mem)
    (hat : s.memory[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size)
    (align : (d.stream.offset + 32) % 8 = 0)
    (value : decode 32 (readBytes obj.bytes (d.stream.offset + 32) 4) =
      some remaining)
    (readLen : (load 32 destLen 4).run s.memory =
      .ok (Bits.ofBitVec original, s.memory))
    (writeLen : (store (Bits.ofBitVec (original - remaining)) destLen 4).run s.memory =
      .ok ((), written))
    (room : StackRoom E written 0)
    (pre : ClosePre d a { s with memory := written })
    (teardown : TeardownSpec E d a { s with memory := written }) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb39 destLen d.arg)).run s.memory =
      .ok (Bits.ofBitVec (0 : BitVec 32),
        (d.closedState a { s with memory := written }).memory) := by
  have hg := avail_out_gep d s.memory obj hat live fits
  have hl := avail_out_read d s.memory obj remaining hat live fits align value
  have hc := close_call E hend d a { s with memory := written } room pre teardown
  simp only [run_step_succ, step, bb39, run_bind, hg, hl, readLen,
    run_sub (nsw := false) (nuw := false) (by simp) (by simp), writeLen, hc,
    Val.asInt, run_pure, bb55]
  rfl

/-- The first block of the `BZ_OK` path jumps according to `avail_out`. -/
theorem avail_out_branch (E : Env) (d : Layout) (m : Mem) (obj : Obj) (n : BitVec 32)
    (hat : m[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size)
    (align : (d.stream.offset + 32) % 8 = 0)
    (value : decode 32 (readBytes obj.bytes (d.stream.offset + 32) 4) = some n) :
    (step E (.bb45 d.arg)).run m =
      .ok (.jump (if (0 : BitVec 32).ult n then .bb49 d.arg else .bb51 d.arg), m) := by
  have hg : (gep d.arg [32]).run m =
      .ok (.mem d.stream.block (d.stream.offset + 32), m) :=
    avail_out_gep d m obj hat live fits
  have hl : (load 32 (.mem d.stream.block (d.stream.offset + 32)) 8).run m =
      .ok (Bits.ofBitVec n, m) := avail_out_read d m obj n hat live fits align value
  simp only [step, bb45, run_bind, hg, hl, bits_simp, Bits.run_branch]
  split <;> rfl

/-- The `BZ_OK` branch with space remaining reaches `BZ_UNEXPECTED_EOF` after teardown. -/
theorem eof_after_ok (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState) (obj : Obj) (n : BitVec 32)
    (hat : s.memory[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size)
    (align : (d.stream.offset + 32) % 8 = 0)
    (value : decode 32 (readBytes obj.bytes (d.stream.offset + 32) 4) = some n)
    (positive : n ≠ 0) (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (.bb45 d.arg)).run s.memory =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (-7)), (d.closedState a s).memory) := by
  rw [show fuel + 3 = fuel + 2 + 1 by omega, run_step_succ]
  rw [avail_out_branch E d s.memory obj n hat live fits align value]
  have hp : (0 : BitVec 32).ult n = true := by
    have hn : n.toNat ≠ 0 := by
      intro he
      apply positive
      exact BitVec.eq_of_toNat_eq (by simpa using he)
    simp [BitVec.ult]
    omega
  simp only [hp, ↓reduceIte]
  exact eof_suffix E hend d a s room pre teardown fuel

/-- The `BZ_OK` branch without space reaches `BZ_OUTBUFF_FULL` after teardown. -/
theorem full_after_ok (E : Env)
    (hend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (d : Layout) (a : Allocator) (s : AllocatorState) (obj : Obj)
    (hat : s.memory[d.stream.block]? = some obj) (live : obj.live = true)
    (fits : d.stream.offset + 36 ≤ obj.bytes.size)
    (align : (d.stream.offset + 32) % 8 = 0)
    (value : decode 32 (readBytes obj.bytes (d.stream.offset + 32) 4) = some (0 : BitVec 32))
    (room : StackRoom E s.memory 0) (pre : ClosePre d a s)
    (teardown : TeardownSpec E d a s) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (.bb45 d.arg)).run s.memory =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (-8)), (d.closedState a s).memory) := by
  rw [show fuel + 3 = fuel + 2 + 1 by omega, run_step_succ]
  rw [avail_out_branch E d s.memory obj 0 hat live fits align value]
  simp only [show (0 : BitVec 32).ult 0 = false from rfl]
  exact full_suffix E hend d a s room pre teardown fuel

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
