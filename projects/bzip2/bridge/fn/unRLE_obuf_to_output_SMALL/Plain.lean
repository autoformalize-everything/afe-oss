import fn.unRLE_obuf_to_output_SMALL.RandLoop

/-!
# `unRLE_obuf_to_output_SMALL`: the plain branch, the output bytes

The branch for a block that is not randomised (`bzlib.c:759-803`) has the shape of the
randomised one (`Rand.lean`) without `BZ_RAND_UPD_MASK`: every register is in the `DState` and the
`bz_stream`, so its memory during the loop is `MF r`, with the `DState`'s fields `fastDs` (no
`rNToGo`, `rTPos`).

* `pbb516`-`pbb579`, `pbyte`: one byte of the inner loop (`bzlib.c:766-772`) is `Regs.write 1`.
* `pwrite_loop`: the inner loop, `n` times, is `Regs.write n`.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

section plain
variable {E : Env} {m : Mem} {L : Lay}

/-- The memory during the plain loop. -/
def MF (m : Mem) (L : Lay) (z0 : ZSv) (r : Regs) : Mem :=
  cur m L (fastDs (dR r)) (zsF (zR L z0 r)) r.out.data.toList

theorem loadByte_ch_f (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadByte (.mem L.sb ((L.so : Int) + 12)) 4).run (cur m L (fastDs d) zs out) =
      .ok (.val d.ch, cur m L (fastDs d) zs out) := by
  have := h.s_align
  exact loadByte_s8 h (fastDs_disj d) (c := 12) (by simp [fastDs]) (by norm_num) (by omega) zs
    out

theorem loadPtr_strm_f (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L (fastDs d) zs out) =
      .ok (.mem L.zb L.zo, cur m L (fastDs d) zs out) :=
  loadPtr_strm h (clear_fast d).1 zs out

theorem pbb516 (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 0 8) (z : ZSv)
    (out : List UInt8) :
    (step E (.bb516 (.mem L.sb L.so))).run (cur m L ds (zsF z) out) =
      .ok (.jump (if z.avail == 0 then .bb870 (0 : BitVec 8) else .bb523 (.mem L.sb L.so)),
        cur m L ds (zsF z) out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb516,gep_s0 h, loadPtr_strm h hc,
    gep_z h 32 (by norm_num) (by norm_num), load_avail h]
  split <;> rfl

theorem pbb523 (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb523 (.mem L.sb L.so))).run (cur m L (fastDs d) zs out) =
      .ok (.jump (if d.len == 0 then .bb580 (.mem L.sb L.so) else .bb528 (.mem L.sb L.so)),
        cur m L (fastDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb523,gep_s h 16 (by norm_num) (by norm_num), load_len_f h]
  split <;> rfl

/-- One byte of the run (`bzlib.c:766-772`). -/
theorem pbb528 (h : LayOk E.glob m L) (c : UInt8) (len : Nat) (rn rt tp k0 used : BitVec 32)
    (crc : UInt32) (out : ByteArray) (avail : Nat) (lo hi : BitVec 32) (hl1 : 1 ≤ len)
    (hl : len < 2 ^ 31) (hav : 1 ≤ avail) (hroom : L.oo + out.size + 1 ≤ L.limit) :
    (step E (.bb528 (.mem L.sb L.so))).run
        (cur m L (fastDs ⟨c.toBitVec, BitVec.ofNat 32 len, rn, rt, tp, k0, used, crc.toBitVec⟩)
          (zsF ⟨np L out.size, BitVec.ofNat 32 avail, lo, hi⟩) out.data.toList) =
      .ok (.jump (if lo + 1 == 0 then .bb573 (.mem L.sb L.so) else .bb579 (.mem L.sb L.so)),
        cur m L (fastDs ⟨c.toBitVec, BitVec.ofNat 32 (len - 1), rn, rt, tp, k0, used,
          (Crc.updateByte crc c).toBitVec⟩)
          (zsF ⟨np L (out.size + 1), BitVec.ofNat 32 (avail - 1), lo + 1, hi⟩)
          (out.push c).data.toList) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb528,gep_s h 12 (by norm_num) (by norm_num), loadByte_ch_f h, load_ch_f h,
    gep_s0 h, loadPtr_strm_f h, gep_z h 24 (by norm_num) (by norm_num), loadPtr_next h,
    store_npR h _ _ out (by omega) c, gep_s h 3184 (by norm_num) (by norm_num), load_crc_f h,
    run_shl (show (8 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
    gep_table h _ (idx_lt crc c) _ (cur_cb h _ _ _),
    load_table h _ (idx_lt crc c) _ (cur_cb h _ _ _),
    crc_step, store_crc_f h, gep_s h 16 (by norm_num) (by norm_num), load_len_f h,
    run_add_nsw (by rw [saddOverflow_minus_one len hl1 hl]; simp), ofNat_sub_one32 len hl1,
    store_len_f h, gep_npR h out.size hroom, storePtr_next h,
    gep_z h 32 (by norm_num) (by norm_num), load_avail h, run_add, ofNat_sub_one32 avail hav,
    store_avail h, gep_z h 36 (by norm_num) (by norm_num), load_lo h, store_lo h]
  split <;> rfl

theorem pbb573 (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 0 8) (z : ZSv)
    (out : List UInt8) :
    (step E (.bb573 (.mem L.sb L.so))).run (cur m L ds (zsF z) out) =
      .ok (.jump (.bb579 (.mem L.sb L.so)), cur m L ds (zsF { z with hi := z.hi + 1 }) out) := by
  simp only [bits_simp, run_bind, step, bb573,gep_s0 h, loadPtr_strm h hc,
    gep_z h 40 (by norm_num) (by norm_num), load_hi h, run_add, store_hi h, run_pure]

theorem pbb579 (X : Mem) :
    (step E (.bb579 (.mem L.sb L.so))).run X = .ok (.jump (.bb516 (.mem L.sb L.so)), X) := rfl

theorem pbb515 (X : Mem) :
    (step E (.bb515 (.mem L.sb L.so))).run X = .ok (.jump (.bb516 (.mem L.sb L.so)), X) := rfl


/-- One pass of the inner loop `bzlib.c:763-773`: one byte written, in 4 or 5 blocks. -/
theorem pbyte (h : LayOk E.glob m L) (z0 : ZSv) (r : Regs) (hav : 1 ≤ r.avail)
    (havl : r.avail < 2 ^ 32) (hlen : 1 ≤ r.len) (hlen' : r.len < 2 ^ 31)
    (hroom : L.oo + r.out.size + 1 ≤ L.limit) :
    ∃ k, k ≤ 5 ∧ ∀ fuel, (Step.run (step E) (fuel + k) (.bb516 (.mem L.sb L.so))).run
        (MF m L z0 r) =
      (Step.run (step E) fuel (.bb516 (.mem L.sb L.so))).run (MF m L z0 (r.write 1)) := by
  rcases r with ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩
  simp only at hav havl hlen hlen' hroom
  have e0 : MF m L z0 ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩ =
      cur m L (fastDs ⟨ch.toBitVec, BitVec.ofNat 32 len, BitVec.ofNat 32 rn, BitVec.ofNat 32 rt,
        BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, BitVec.ofNat 32 u, crc.toBitVec⟩)
        (zsF ⟨np L out.size, BitVec.ofNat 32 avail, z0.lo + BitVec.ofNat 32 out.size,
          z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32)⟩) out.data.toList := rfl
  have e1 : MF m L z0 (Regs.write ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩ 1) =
      cur m L (fastDs ⟨ch.toBitVec, BitVec.ofNat 32 (len - 1), BitVec.ofNat 32 rn,
        BitVec.ofNat 32 rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, BitVec.ofNat 32 u,
        (Crc.updateByte crc ch).toBitVec⟩)
        (zsF ⟨np L (out.size + 1), BitVec.ofNat 32 (avail - 1),
          z0.lo + BitVec.ofNat 32 out.size + 1,
          if (z0.lo + BitVec.ofNat 32 out.size + 1 == 0) = true then
            z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32) + 1
          else z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32)⟩)
        (out.push ch).data.toList := by
    rw [hi_step, BitVec.add_assoc, ofNat_add_one32]
    simp only [MF, dR, zR, write_eq, emit_succ, emit_zero, ByteArray.size_push]
  have ca : (BitVec.ofNat 32 avail == 0) = false := by
    rw [zero32, ofNat32_beq _ _ havl (by norm_num)]; simp; omega
  have cl : (BitVec.ofNat 32 len == 0) = false := by
    rw [zero32, ofNat32_beq _ _ (by omega) (by norm_num)]; simp; omega
  rw [e0, e1]
  by_cases hw : (z0.lo + BitVec.ofNat 32 out.size + 1 == 0) = true
  · refine ⟨5, le_refl _, fun fuel => ?_⟩
    rw [show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 from rfl,
      run_jump (pbb516 h (clear_fast _).1 _ _)]
    simp only [ca, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (pbb523 h _ _ _)]
    simp only [cl, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (pbb528 h ch len _ _ _ _ _ crc out avail _ _ hlen hlen' hav hroom)]
    simp only [hw, ↓reduceIte]
    rw [run_jump (pbb573 h (clear_fast _).1 _ _), run_jump (pbb579 _)]
  · refine ⟨4, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
      run_jump (pbb516 h (clear_fast _).1 _ _)]
    simp only [ca, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (pbb523 h _ _ _)]
    simp only [cl, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (pbb528 h ch len _ _ _ _ _ crc out avail _ _ hlen hlen' hav hroom)]
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (pbb579 _)]

theorem pwrite_loop (h : LayOk E.glob m L) (z0 : ZSv) :
    ∀ n (r : Regs), n ≤ r.len → n ≤ r.avail → r.avail < 2 ^ 32 → r.len < 2 ^ 31 →
      L.oo + r.out.size + r.avail ≤ L.limit →
      ∃ k, k ≤ 5 * n ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb516 (.mem L.sb L.so))).run (MF m L z0 r) =
          (Step.run (step E) fuel (.bb516 (.mem L.sb L.so))).run (MF m L z0 (r.write n))
  | 0, r, _, _, _, _, _ => ⟨0, le_refl _, fun fuel => by rw [write_zero]; rfl⟩
  | n + 1, r, hn, ha, hav, hl, hroom => by
    obtain ⟨k1, hk1, e1⟩ := pbyte h z0 r (by omega) hav (by omega) hl (by omega)
    have h1l : (r.write 1).len = r.len - 1 := rfl
    have h1a : (r.write 1).avail = r.avail - 1 := rfl
    have h1o : (r.write 1).out.size = r.out.size + 1 := by
      rw [write_eq]; exact emit_size r.out r.crc r.ch 1
    obtain ⟨k2, hk2, e2⟩ := pwrite_loop h z0 n (r.write 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨k2 + k1, by omega, fun fuel => ?_⟩
    rw [show fuel + (k2 + k1) = (fuel + k2) + k1 by omega, e1 (fuel + k2), e2 fuel, write_succ]

end plain

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
