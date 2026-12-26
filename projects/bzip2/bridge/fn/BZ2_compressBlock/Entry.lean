import fn.BZ2_compressBlock.Empty
import fn.BZ2_compressBlock.State
import fn.BZ2_hbCreateDecodeTables.Mem
import Bzip2.Bridge.Proofs.Ops

/-! # The nonempty entry branch of `BZ2_compressBlock` -/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32 slt_ofNat32)

/-- A nonempty block enters the CRC finalisation block (`compress.c:604`).
`Inv` bounds the block count below the signed 32-bit limit tested by the C. -/
theorem nonempty_entry_to_crc {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (hne : 0 < s.rl.block.size) (last : Bits 8) (fuel : Nat) :
    (lifted E (fuel + 1) L.state.ptr last).run m =
      (Step.run (step E) fuel (.bb4 L.state.ptr last)).run m := by
  change (Step.run (step E) (fuel + 1) (.bb L.state.ptr last)).run m = _
  rw [run_step_succ]
  have hg : (gep L.state.ptr [108]).run m =
      .ok (.mem L.state.block (L.state.offset + 108), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.rl.block.size), m) := by
    apply run_load r.state r.sroom.live
    · omega
    · have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · change decode 32 (readBytes os.bytes (L.state.offset + 108) 4) =
        some (BitVec.ofNat 32 s.rl.block.size)
      rw [r.nblock, decode_encode32]
  have hsmall : s.rl.block.size < 2 ^ 31 := by
    have hs := h.blockSize
    have hv := h.level.2
    omega
  simp only [step, bb, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    slt_ofNat32 0 s.rl.block.size (by omega) hsmall]
  simp [hne]
  rfl

/-- The first test of `compress.c:604` is fully determined by the represented
block length, so subsequent proofs may start at the appropriate successor. -/
theorem entry_split {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s) (last : Bits 8) (fuel : Nat) :
    (lifted E (fuel + 1) L.state.ptr last).run m =
      if s.rl.block.size = 0 then
        (Step.run (step E) fuel (.bb43 L.state.ptr last)).run m
      else
        (Step.run (step E) fuel (.bb4 L.state.ptr last)).run m := by
  by_cases he : s.rl.block.size = 0
  · simpa only [ite_eq_left he] using empty_entry_skip r he last fuel
  · simpa only [ite_eq_right he] using nonempty_entry_to_crc r h (by omega) last fuel

/-- A nonempty block reaches the marker and payload writer at `compress.c:630`.
The signed comparison uses the same block-size bound as the entry test. -/
theorem nonempty_payload_to_writer {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (hne : 0 < s.rl.block.size) (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb60 L.state.ptr last)).run m =
      (Step.run (step E) fuel (.bb64 L.state.ptr last)).run m := by
  rw [run_step_succ]
  have hg : (gep L.state.ptr [108]).run m =
      .ok (.mem L.state.block (L.state.offset + 108), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.rl.block.size), m) := by
    apply run_load r.state r.sroom.live
    · omega
    · have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · change decode 32 (readBytes os.bytes (L.state.offset + 108) 4) =
        some (BitVec.ofNat 32 s.rl.block.size)
      rw [r.nblock, decode_encode32]
  have hsmall : s.rl.block.size < 2 ^ 31 := by
    have hs := h.blockSize
    have hv := h.level.2
    omega
  simp only [step, bb60, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    slt_ofNat32 0 s.rl.block.size (by omega) hsmall]
  simp [hne]
  rfl

/-- Once header handling has finished, the represented block length selects
exactly the payload-writing or trailer path (`compress.c:630`). -/
theorem payload_split {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s) (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb60 L.state.ptr last)).run m =
      if s.rl.block.size = 0 then
        (Step.run (step E) fuel (.bb69 L.state.ptr last)).run m
      else
        (Step.run (step E) fuel (.bb64 L.state.ptr last)).run m := by
  by_cases he : s.rl.block.size = 0
  · simpa only [ite_eq_left he] using empty_payload_skip r he last fuel
  · simpa only [ite_eq_right he] using nonempty_payload_to_writer r h (by omega) last fuel

end Bzip2.Bridge.Fn.BZ2_compressBlock
