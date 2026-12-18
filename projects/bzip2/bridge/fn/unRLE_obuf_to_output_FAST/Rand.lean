import fn.unRLE_obuf_to_output_FAST.Fast

/-!
# `unRLE_obuf_to_output_FAST`: the randomised branch, values and the output bytes

The branch for a randomised block (`bzlib.c:540-587`) keeps every register in the `DState` and
the `bz_stream`, so its memory during the loop is `MR r`: the `DState`'s fields from the
registers `r` (`dR r`), the `bz_stream`'s from the bytes written so far (`zR r`), and the bytes.

* `flip_byte`, `flip_k0`: `BZ_RAND_MASK`'s flip (`bzlib_private.h:141`) of a byte and of `k0`.
* `rnums_pos`: every entry of `BZ2_rNums` is between 1 and 999, so `rNToGo` never wraps.
* `rbb35`-`rbb98`, `rbyte`: one byte of the inner loop (`bzlib.c:547-553`) is `Regs.write 1`.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-! ## Values -/

/-- `k1 ^= BZ_RAND_MASK` on a byte (`bzlib.c:566`). -/
theorem flip_byte (b : UInt8) (c : Bool) :
    ((b.toBitVec.setWidth 32) ^^^ (if c = true then (1 : BitVec 32) else 0)).setWidth 8 =
      (if c = true then b ^^^ 1 else b).toBitVec := by
  cases c
  · simp
  · simp only [↓reduceIte, UInt8.toBitVec_xor, BitVec.setWidth_xor]
    rw [BitVec.setWidth_setWidth_of_le _ (by norm_num), BitVec.setWidth_eq]
    rfl

/-- `s->k0 ^= BZ_RAND_MASK` on the `Int32` `k0` (`bzlib.c:586`). -/
theorem flip_k0 (b : UInt8) (c : Bool) :
    BitVec.ofNat 32 b.toNat ^^^ (if c = true then (1 : BitVec 32) else 0) =
      BitVec.ofNat 32 (if c = true then b ^^^ 1 else b).toNat := by
  rw [← setWidth32_byte, ← setWidth32_byte]
  cases c
  · simp
  · simp only [↓reduceIte, UInt8.toBitVec_xor, BitVec.setWidth_xor]
    rfl

set_option maxRecDepth 100000 in
theorem rnums_size : Rand.rNums.size = 512 := by decide

set_option maxRecDepth 100000 in
theorem rnums_all : Rand.rNums.toList.all (fun x => 1 ≤ x && x < 1000) = true := by decide

/-- `BZ2_rNums`'s entries are between 1 and 999 (`randtable.c:26-79`). -/
theorem rnums_pos (i : Nat) (hi : i < 512) : 1 ≤ Rand.rNums[i]! ∧ Rand.rNums[i]! < 1000 := by
  have hs := rnums_size
  have hm : Rand.rNums[i]! ∈ Rand.rNums.toList := by
    rw [getElem!_pos Rand.rNums i (by omega)]
    exact Array.getElem_mem_toList (by omega)
  have := List.all_eq_true.mp rnums_all _ hm
  simpa using this


section rand
variable {E : Env} {m : Mem} {L : Lay}

/-- The `DState`'s fields during the randomised loop, from the registers. -/
def dR (r : Regs) : DSv :=
  ⟨r.ch.toBitVec, BitVec.ofNat 32 r.len, BitVec.ofNat 32 r.walk.rand.rNToGo,
    BitVec.ofNat 32 r.walk.rand.rTPos, BitVec.ofNat 32 r.walk.tPos, BitVec.ofNat 32 r.k0.toNat,
    BitVec.ofNat 32 r.walk.used, r.crc.toBitVec⟩

/-- The `bz_stream`'s fields after `r.out` is written: `total_out` counts the bytes. -/
def zR (L : Lay) (z0 : ZSv) (r : Regs) : ZSv :=
  ⟨np L r.out.size, BitVec.ofNat 32 r.avail, z0.lo + BitVec.ofNat 32 r.out.size,
    z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + r.out.size) / 2 ^ 32)⟩

/-- The memory during the randomised loop. -/
def MR (m : Mem) (L : Lay) (z0 : ZSv) (r : Regs) : Mem :=
  cur m L (randDs (dR r)) (zsF (zR L z0 r)) r.out.data.toList

theorem loadPtr_strm_r (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte))
    (out : List UInt8) :
    (loadPtr (.mem L.sb (L.so : Int)) 8).run (cur m L (randDs d) zs out) =
      .ok (.mem L.zb L.zo, cur m L (randDs d) zs out) :=
  loadPtr_strm h (clear_rand d).1 zs out

theorem store_npR (h : LayOk E.glob m L) (ds zs : List (Nat × List Byte)) (out : ByteArray)
    (hn : L.oo + out.size < L.limit) (x : UInt8) :
    (store (Bits.ofBitVec x.toBitVec) (np L out.size) 1).run (cur m L ds zs out.data.toList) =
      .ok ((), cur m L ds zs (out.push x).data.toList) := by
  have e := store_out h out.data.toList (by simpa using hn) x ds zs
  simp only [Array.length_toList, ByteArray.size_data] at e
  rw [ByteArray.data_push, Array.toList_push]
  exact e

theorem gep_npR (h : LayOk E.glob m L) (n : Nat) (hn : L.oo + n + 1 ≤ L.limit)
    (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (np L n) [1]).run (cur m L ds zs out) = .ok (np L (n + 1), cur m L ds zs out) :=
  gep_out h n hn ds zs out

theorem emit_zero (out : ByteArray) (crc : UInt32) (ch : UInt8) : emit out crc ch 0 = (out, crc) :=
  rfl

/-- `total_out_hi32` after one more byte (`bzlib.c:552-553`). -/
theorem hi_step (lo hi : BitVec 32) (n : Nat) :
    (if (lo + BitVec.ofNat 32 n + 1 == 0) = true then
        hi + BitVec.ofNat 32 ((lo.toNat + n) / 2 ^ 32) + 1
      else hi + BitVec.ofNat 32 ((lo.toNat + n) / 2 ^ 32)) =
      hi + BitVec.ofNat 32 ((lo.toNat + (n + 1)) / 2 ^ 32) := by
  have hl := lo.isLt
  split
  · rename_i hc
    have : (lo.toNat + n + 1) % 2 ^ 32 = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hc)
      simpa [BitVec.toNat_add, Nat.add_mod] using this
    rw [BitVec.add_assoc, ofNat_add_one32]
    congr 2
    omega
  · rename_i hc
    have : (lo.toNat + n + 1) % 2 ^ 32 ≠ 0 := by
      intro e
      apply hc
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.add_mod]
      omega
    congr 2
    omega


theorem rbb35 (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 0 8) (z : ZSv)
    (out : List UInt8) :
    (step E (.bb35 (.mem L.sb L.so))).run (cur m L ds (zsF z) out) =
      .ok (.jump (if z.avail == 0 then .bb652 (0 : BitVec 8) else .bb42 (.mem L.sb L.so)),
        cur m L ds (zsF z) out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb35, run_bind, gep_s0 h, loadPtr_strm h hc,
    gep_z h 32 (by norm_num) (by norm_num), load_avail h]
  split <;> rfl

theorem rbb42 (h : LayOk E.glob m L) (d : DSv) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb42 (.mem L.sb L.so))).run (cur m L (randDs d) zs out) =
      .ok (.jump (if d.len == 0 then .bb99 (.mem L.sb L.so) else .bb47 (.mem L.sb L.so)),
        cur m L (randDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb42, run_bind, gep_s h 16 (by norm_num) (by norm_num), load_len_r h]
  split <;> rfl

/-- One byte of the run (`bzlib.c:547-553`). -/
theorem rbb47 (h : LayOk E.glob m L) (c : UInt8) (len : Nat) (rn rt tp k0 used : BitVec 32)
    (crc : UInt32) (out : ByteArray) (avail : Nat) (lo hi : BitVec 32) (hl1 : 1 ≤ len)
    (hl : len < 2 ^ 31) (hav : 1 ≤ avail) (hroom : L.oo + out.size + 1 ≤ L.limit) :
    (step E (.bb47 (.mem L.sb L.so))).run
        (cur m L (randDs ⟨c.toBitVec, BitVec.ofNat 32 len, rn, rt, tp, k0, used, crc.toBitVec⟩)
          (zsF ⟨np L out.size, BitVec.ofNat 32 avail, lo, hi⟩) out.data.toList) =
      .ok (.jump (if lo + 1 == 0 then .bb92 (.mem L.sb L.so) else .bb98 (.mem L.sb L.so)),
        cur m L (randDs ⟨c.toBitVec, BitVec.ofNat 32 (len - 1), rn, rt, tp, k0, used,
          (Crc.updateByte crc c).toBitVec⟩)
          (zsF ⟨np L (out.size + 1), BitVec.ofNat 32 (avail - 1), lo + 1, hi⟩)
          (out.push c).data.toList) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb47, run_bind, gep_s h 12 (by norm_num) (by norm_num), loadByte_ch_r h, load_ch_r h,
    gep_s0 h, loadPtr_strm_r h, gep_z h 24 (by norm_num) (by norm_num), loadPtr_next h,
    store_npR h _ _ out (by omega) c, gep_s h 3184 (by norm_num) (by norm_num), load_crc_r h,
    run_shl (show (8 : BitVec 32).toNat < 32 by decide),
    run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
    gep_table h _ (idx_lt crc c) _ (cur_cb h _ _ _),
    load_table h _ (idx_lt crc c) _ (cur_cb h _ _ _),
    crc_step, store_crc_r h, gep_s h 16 (by norm_num) (by norm_num), load_len_r h,
    run_add_nsw (by rw [saddOverflow_minus_one len hl1 hl]; simp), ofNat_sub_one32 len hl1,
    store_len_r h, gep_npR h out.size hroom, storePtr_next h,
    gep_z h 32 (by norm_num) (by norm_num), load_avail h, run_add, ofNat_sub_one32 avail hav,
    store_avail h, gep_z h 36 (by norm_num) (by norm_num), load_lo h, store_lo h]
  split <;> rfl

theorem rbb92 (h : LayOk E.glob m L) {ds : List (Nat × List Byte)} (hc : Clear ds 0 8) (z : ZSv)
    (out : List UInt8) :
    (step E (.bb92 (.mem L.sb L.so))).run (cur m L ds (zsF z) out) =
      .ok (.jump (.bb98 (.mem L.sb L.so)), cur m L ds (zsF { z with hi := z.hi + 1 }) out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb92, run_bind, gep_s0 h, loadPtr_strm h hc,
    gep_z h 40 (by norm_num) (by norm_num), load_hi h, run_add, store_hi h, run_pure]

theorem rbb98 (X : Mem) :
    (step E (.bb98 (.mem L.sb L.so))).run X = .ok (.jump (.bb35 (.mem L.sb L.so)), X) := rfl

theorem rbb34 (X : Mem) :
    (step E (.bb34 (.mem L.sb L.so))).run X = .ok (.jump (.bb35 (.mem L.sb L.so)), X) := rfl


/-- One pass of the inner loop `bzlib.c:544-554`: one byte written, in 4 or 5 blocks. -/
theorem rbyte (h : LayOk E.glob m L) (z0 : ZSv) (r : Regs) (hav : 1 ≤ r.avail)
    (havl : r.avail < 2 ^ 32) (hlen : 1 ≤ r.len) (hlen' : r.len < 2 ^ 31)
    (hroom : L.oo + r.out.size + 1 ≤ L.limit) :
    ∃ k, k ≤ 5 ∧ ∀ fuel, (Step.run (step E) (fuel + k) (.bb35 (.mem L.sb L.so))).run
        (MR m L z0 r) =
      (Step.run (step E) fuel (.bb35 (.mem L.sb L.so))).run (MR m L z0 (r.write 1)) := by
  rcases r with ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩
  simp only at hav havl hlen hlen' hroom
  have e0 : MR m L z0 ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩ =
      cur m L (randDs ⟨ch.toBitVec, BitVec.ofNat 32 len, BitVec.ofNat 32 rn, BitVec.ofNat 32 rt,
        BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, BitVec.ofNat 32 u, crc.toBitVec⟩)
        (zsF ⟨np L out.size, BitVec.ofNat 32 avail, z0.lo + BitVec.ofNat 32 out.size,
          z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32)⟩) out.data.toList := rfl
  have e1 : MR m L z0 (Regs.write ⟨len, ch, k0, ⟨t, u, ⟨rn, rt⟩⟩, crc, avail, out⟩ 1) =
      cur m L (randDs ⟨ch.toBitVec, BitVec.ofNat 32 (len - 1), BitVec.ofNat 32 rn,
        BitVec.ofNat 32 rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, BitVec.ofNat 32 u,
        (Crc.updateByte crc ch).toBitVec⟩)
        (zsF ⟨np L (out.size + 1), BitVec.ofNat 32 (avail - 1),
          z0.lo + BitVec.ofNat 32 out.size + 1,
          if (z0.lo + BitVec.ofNat 32 out.size + 1 == 0) = true then
            z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32) + 1
          else z0.hi + BitVec.ofNat 32 ((z0.lo.toNat + out.size) / 2 ^ 32)⟩)
        (out.push ch).data.toList := by
    rw [hi_step, BitVec.add_assoc, ofNat_add_one32]
    simp only [MR, dR, zR, write_eq, emit_succ, emit_zero, ByteArray.size_push]
  have ca : (BitVec.ofNat 32 avail == 0) = false := by
    rw [zero32, ofNat32_beq _ _ havl (by norm_num)]; simp; omega
  have cl : (BitVec.ofNat 32 len == 0) = false := by
    rw [zero32, ofNat32_beq _ _ (by omega) (by norm_num)]; simp; omega
  rw [e0, e1]
  by_cases hw : (z0.lo + BitVec.ofNat 32 out.size + 1 == 0) = true
  · refine ⟨5, le_refl _, fun fuel => ?_⟩
    rw [show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 from rfl,
      run_jump (rbb35 h (clear_rand _).1 _ _)]
    simp only [ca, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb42 h _ _ _)]
    simp only [cl, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb47 h ch len _ _ _ _ _ crc out avail _ _ hlen hlen' hav hroom)]
    simp only [hw, ↓reduceIte]
    rw [run_jump (rbb92 h (clear_rand _).1 _ _), run_jump (rbb98 _)]
  · refine ⟨4, by norm_num, fun fuel => ?_⟩
    rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl,
      run_jump (rbb35 h (clear_rand _).1 _ _)]
    simp only [ca, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb42 h _ _ _)]
    simp only [cl, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb47 h ch len _ _ _ _ _ crc out avail _ _ hlen hlen' hav hroom)]
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    rw [run_jump (rbb98 _)]

theorem write_zero (r : Regs) : r.write 0 = r := rfl

theorem write_succ (r : Regs) (n : Nat) : (r.write 1).write n = r.write (n + 1) := by
  simp only [write_eq, emit_succ, emit_zero, Nat.sub_sub, Nat.add_comm 1 n]

/-- The inner loop `bzlib.c:544-554`, `n` times: `Regs.write n`, in at most `5 * n` blocks. -/
theorem rwrite_loop (h : LayOk E.glob m L) (z0 : ZSv) :
    ∀ n (r : Regs), n ≤ r.len → n ≤ r.avail → r.avail < 2 ^ 32 → r.len < 2 ^ 31 →
      L.oo + r.out.size + r.avail ≤ L.limit →
      ∃ k, k ≤ 5 * n ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb35 (.mem L.sb L.so))).run (MR m L z0 r) =
          (Step.run (step E) fuel (.bb35 (.mem L.sb L.so))).run (MR m L z0 (r.write n))
  | 0, r, _, _, _, _, _ => ⟨0, le_refl _, fun fuel => by rw [write_zero]; rfl⟩
  | n + 1, r, hn, ha, hav, hl, hroom => by
    obtain ⟨k1, hk1, e1⟩ := rbyte h z0 r (by omega) hav (by omega) hl (by omega)
    have h1l : (r.write 1).len = r.len - 1 := rfl
    have h1a : (r.write 1).avail = r.avail - 1 := rfl
    have h1o : (r.write 1).out.size = r.out.size + 1 := by
      rw [write_eq]; exact emit_size r.out r.crc r.ch 1
    obtain ⟨k2, hk2, e2⟩ := rwrite_loop h z0 n (r.write 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨k2 + k1, by omega, fun fuel => ?_⟩
    rw [show fuel + (k2 + k1) = (fuel + k2) + k1 by omega, e1 (fuel + k2), e2 fuel, write_succ]

end rand

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
