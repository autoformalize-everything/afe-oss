import fn.BZ2_compressBlock.State
import fn.BZ2_compressBlock.Finish
import fn.BZ2_hbCreateDecodeTables.Mem
import Bzip2.Bridge.Proofs.Ops

/-! # Skipping the block payload for an empty block

The `nblock > 0` test at `compress.c:630` skips the block marker and
coding calls when the current block is empty. This lemma connects the
state relation to that branch of the lifted control flow.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32)

/-- An empty block skips CRC finalisation, the combined CRC update, and
`BZ2_blockSort` at the entry test (`compress.c:604-616`). -/
theorem empty_entry_skip {E : Env} {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {m : Mem} {os ob : Obj} {p : Phase} (r : Rep E.glob L s m os ob p)
    (he : s.rl.block.size = 0) (last : Bits 8) (fuel : Nat) :
    (lifted E (fuel + 1) L.state.ptr last).run m =
      (Step.run (step E) fuel (.bb43 L.state.ptr last)).run m := by
  change (Step.run (step E) (fuel + 1) (.bb L.state.ptr last)).run m = _
  rw [run_step_succ]
  have hg : (gep L.state.ptr [108]).run m =
      .ok (.mem L.state.block (L.state.offset + 108), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m) := by
    apply run_load r.state r.sroom.live
    · omega
    · have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · change decode 32 (readBytes os.bytes (L.state.offset + 108) 4) =
        some (BitVec.ofNat 32 0)
      rw [r.nblock, he, decode_encode32]
  simp only [step, bb, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rfl

/-- An empty block takes `bb60` directly to the trailer decision, without
changing memory. The phase is arbitrary because the field is fixed in `Rep`. -/
theorem empty_payload_skip {E : Env} {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {m : Mem} {os ob : Obj} {p : Phase} (r : Rep E.glob L s m os ob p)
    (he : s.rl.block.size = 0) (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb60 L.state.ptr last)).run m =
      (Step.run (step E) fuel (.bb69 L.state.ptr last)).run m := by
  rw [run_step_succ]
  have hg : (gep L.state.ptr [108]).run m =
      .ok (.mem L.state.block (L.state.offset + 108), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m) := by
    apply run_load r.state r.sroom.live
    · omega
    · have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · change decode 32 (readBytes os.bytes (L.state.offset + 108) 4) =
        some (BitVec.ofNat 32 0)
      rw [r.nblock, he, decode_encode32]
  simp only [step, bb60, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rfl

/-- Once the writer has reached the empty payload test, a nonfinal empty
block returns in three block steps and preserves its exact memory. -/
theorem empty_nonfinal_return {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (he : s.rl.block.size = 0) (fuel : Nat) :
    (Step.run (step E) (fuel + 3)
      (.bb60 L.state.ptr (Bits.ofBitVec (0 : BitVec 8)))).run m = .ok ((), m) := by
  rw [show fuel + 3 = (fuel + 2) + 1 by omega,
    empty_payload_skip r he (Bits.ofBitVec (0 : BitVec 8)) (fuel + 2),
    nonfinal_return]

/-- An empty final block skips the payload and starts the trailer in two
block steps. This works before and after the optional first-block header. -/
theorem empty_final_to_trailer {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (he : s.rl.block.size = 0) (fuel : Nat) :
    (Step.run (step E) (fuel + 2)
      (.bb60 L.state.ptr (Bits.ofBitVec (1 : BitVec 8)))).run m =
      (Step.run (step E) fuel (.bb71 L.state.ptr)).run m := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega,
    empty_payload_skip r he (Bits.ofBitVec (1 : BitVec 8)) (fuel + 1),
    final_to_trailer]

end Bzip2.Bridge.Fn.BZ2_compressBlock
