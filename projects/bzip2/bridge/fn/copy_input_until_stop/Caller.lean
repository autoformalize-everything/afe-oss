import fn.copy_input_until_stop.Spec
import fn.BZ2_compressBlock.State

/-!
# The compressor's state meets the preconditions

`copy_input_until_stop` is called by `handle_compress` (`bzlib.c:383`), while the stream takes
input. `BZ2_compressBlock.Rep` is the relation between memory and the Oracle's stream state that the
compressor's functions share, and `BZ2_bzCompressInit` proves it of a new stream
(`fn/BZ2_bzCompressInit/`). `Rep.copy_hyps`: with the shared invariant `Inv`, it gives every
precondition (`Hyps`) that is about the library's own state. What is left is what `Rep` does not
say of the stream's `next_in` and `avail_in`, which are the user's.
-/

namespace Bzip2.Bridge.Fn.copy_input_until_stop

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks
open Bzip2.Bridge.Fn.BZ2_compressBlock (Rep Layout)

/-- The layout of a call, from the shared layout and `next_in`. -/
def layOf (L : Layout) (s : Stream.Compress.State) (os ob oz : Obj) (ib io : Nat) : Lay where
  sb := L.state.block
  so := L.state.offset
  os := os
  bk := L.arr2.block
  bo := L.arr2.offset
  ob := ob
  zb := L.stream.block
  zo := L.stream.offset
  oz := oz
  ib := ib
  io := io
  n0 := s.rl.block.size

variable {glob : String → Ptr} {L : Layout} {s : Stream.Compress.State} {m : Mem} {os ob oz : Obj}

/-- **`Hyps` from the compressor's shared state relation**, in any mode in which `handle_compress`
runs (`BZ2_bzCompress` returns first in `BZ_M_IDLE`, `bzlib.c:419-420`). -/
theorem Rep.copy_hyps (r : Rep glob L s m os ob) (h : BZ2_compressBlock.Inv s)
    (hi : s.outputting = false) (hmode : s.mode ≠ .idle) (hz : m[L.stream.block]? = some oz)
    {T : Nat} (hlo : L.totalInLo = BitVec.ofNat 32 T)
    (hhi : L.totalInHi = BitVec.ofNat 32 (T / 2 ^ 32))
    {input : ByteArray} {pos ib io : Nat} (hpos : pos ≤ input.size)
    (hlt : input.size - pos < 2 ^ 32)
    (havail : readBytes oz.bytes (L.stream.offset + 8) 4 =
      encode 32 (BitVec.ofNat 32 (input.size - pos)))
    (hin : pos < input.size →
      Input m (layOf L s os ob oz ib io) (nblockMax s.level) input pos) :
    Hyps glob m (layOf L s os ob oz ib io) s input pos T := by
  have x := r.input hi
  have hs := r.sroom.fits
  have hb := r.broom.fits
  unfold BZ2_compressBlock.capacity at hb
  have hl := h.level
  have hd := h.blockSize
  obtain ⟨oz', hz', hf⟩ := r.others.stream
  obtain rfl : oz' = oz := Option.some.inj (hz'.symm.trans hz)
  have hzs := hf.room.fits
  obtain ⟨t, ht⟩ := r.others.table
  have f : BZ2_compressBlock.Fixed L s os.bytes := r.fixed
  have az := r.apart.other L.stream.block (by simp)
  have at' := r.apart.other L.table.block (by simp)
  have hnd := r.apart.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  exact {
    wf := {
      s_obj := r.state, s_live := r.sroom.live, s_writable := r.sroom.writable
      s_align := r.sroom.aligned, s_size := by simp only [layOf]; omega
      strm_ptr := f.back, z_obj := hz, z_live := hf.room.live, z_writable := hf.room.writable
      z_align := hf.room.aligned, z_size := by simp only [layOf]; omega
      block_ptr := f.block, b_obj := r.block, b_live := r.broom.live
      b_writable := r.broom.writable, b_ne := r.apart.arrays, zs_ne := az.1, zb_ne := az.2
      table := ⟨_, _, t, ht, at'.2, Ne.symm hnd.1.2.2⟩ }
    mode_bytes := by
      have := f.mode
      cases hm : s.mode <;> simpa [layOf, hm, modeVal, BZ2_compressBlock.modeCode] using this
    limit_bytes := f.limit
    expect_bytes := fun hr => ⟨h.expect, f.expect (by
      cases hm : s.mode <;> simp_all)⟩
    ch_bytes := by
      refine f.ch.trans ?_
      cases s.rl.ch <;> rfl
    len_bytes := f.len
    run := ⟨h.run.1, fun c hc => ⟨h.len_pos hc, h.len⟩⟩
    nblock_bytes := r.nblock
    nblock_lt := by omega
    crc_bytes := x.crc
    inUse_size := h.flags
    inUse_bytes := x.flags
    n0 := rfl
    room := ⟨by simp only [layOf, nblockMax]; omega, by unfold nblockMax; omega⟩
    pos_le := hpos
    avail_lt := hlt
    avail_bytes := havail
    lo_bytes := hf.inLo.trans (by rw [hlo])
    hi_bytes := hf.inHi.trans (by rw [hhi])
    input := hin }

end Bzip2.Bridge.Fn.copy_input_until_stop
