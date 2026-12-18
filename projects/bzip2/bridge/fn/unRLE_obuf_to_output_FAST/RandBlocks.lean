import fn.unRLE_obuf_to_output_FAST.Rand

/-!
# `unRLE_obuf_to_output_FAST`: the randomised branch, block by block

One lemma per block of the randomised loop after its writes (`bzlib.c:557-586`), at the `DState`
the proof gives it (`cur m L (randDs d)`); generated from one template per kind of block:

* `BZ_GET_FAST` (`bzlib_private.h:444-449`): the bound check (`rbb115`, `rbb193`, `rbb267`,
  `rbb341`, `rbb384`) and the read of `tt` (`rbb128`, `rbb202`, `rbb276`, `rbb349`, `rbb409`);
* `BZ_RAND_UPD_MASK` (`bzlib_private.h:143-149`): the reload of `rNToGo` (`rbb147`, ...) and the
  wrap of `rTPos` (`rbb160`, ...);
* the decrement, the flip by `BZ_RAND_MASK` and `nblock_used++` (`rbb163`, ..., `rbb446`);
* the comparisons with `k0` (`rbb185`, ...) and `s->k0 = k1` (`rbb190`, ...).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

theorem beq0 (a : Nat) (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a == (0 : BitVec 32)) = (a == 0) := by
  rw [zero32]; exact bv_beq a 0 ha (by norm_num)

theorem beq1 (a : Nat) (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a == (1 : BitVec 32)) = (a == 1) := by
  rw [one32]; exact bv_beq a 1 ha (by norm_num)

theorem beq512 (a : Nat) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a == (512 : BitVec 32)) = (a == 512) :=
  bv_beq a 512 ha (by norm_num)

section blocks
variable {E : Env} {m : Mem} {L : Lay}

/-- `if (s->nblock_used == s->save_nblock+1) return False;` (`bzlib.c:557`). -/
theorem rbb99 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb99 (.mem L.sb L.so))).run (cur m L (randDs d) zs out) =
      .ok (.jump (if u == nb + 1 then .bb652 (0 : BitVec 8) else .bb107 (.mem L.sb L.so)),
          cur m L (randDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb99, run_bind, gep_s h 1092 (by norm_num) (by norm_num), load_used_r h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, bv_beq u (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- `if (s->nblock_used > s->save_nblock+1) return True;` (`bzlib.c:560-561`). -/
theorem rbb107 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb107 (.mem L.sb L.so))).run (cur m L (randDs d) zs out) =
      .ok (.jump (if decide (nb + 1 < u) then .bb652 (1 : BitVec 8) else .bb115 (.mem L.sb L.so)),
        cur m L (randDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb107, run_bind, gep_s h 1092 (by norm_num) (by norm_num), load_used_r h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, slt_ofNat32 (nb + 1) u (by omega) hu]
  split <;> rfl

/-- `s->state_out_len = 1; s->state_out_ch = s->k0;` and the bound check of the first
`BZ_GET_FAST` (`bzlib.c:563-565`). -/
theorem rbb115 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (k0 : UInt8)
    (len rn rt used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb115 (.mem L.sb L.so))).run
        (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used,
            crc⟩) zs out) =
      .ok (.jump (.bb128 (.mem L.sb L.so)), cur m L (randDs ⟨k0.toBitVec, BitVec.ofNat 32 1, rn,
          rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb115, run_bind, gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 64 (by norm_num) (by norm_num), load_k0_r h, setWidth8_byte,
    gep_s h 12 (by norm_num) (by norm_num), store_ch_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb128`-`bb193` -/

theorem rbb128 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb128 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb147 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb163 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hs := htt.size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb128, run_bind, gep_s h 3152 (by norm_num) (by norm_num),
    loadPtr_tt h (clear_rand ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩).2.2.2.1,
        gep_s h 60 (by norm_num) (by norm_num),
    load_tpos_r h, gep_tt h t (by omega) (by omega) _ hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) _ hX, store_tpos_r h, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, link_of_entry,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb147 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb147 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb160 (.mem L.sb L.so) kb else .bb163 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb147, run_bind, gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb160 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb160 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb163 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb160, run_bind, gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb163 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb163 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb34 (.mem L.sb L.so)
          else .bb185 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb163, run_bind, gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega), flip_byte,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h, gep_s h 64080 (by norm_num) (by norm_num),
    load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

theorem rbb185 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb185 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb190 (.mem L.sb L.so) b.toBitVec else .bb193 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb185, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb190 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb190 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb34 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb190, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

theorem rbb193 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb193 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb202 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, BitVec.ofNat 32 2, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb193, run_bind, gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb202`-`bb267` -/

theorem rbb202 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb202 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb221 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb237 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hs := htt.size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb202, run_bind, gep_s h 3152 (by norm_num) (by norm_num),
    loadPtr_tt h (clear_rand ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩).2.2.2.1,
        gep_s h 60 (by norm_num) (by norm_num),
    load_tpos_r h, gep_tt h t (by omega) (by omega) _ hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) _ hX, store_tpos_r h, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, link_of_entry,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb221 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb221 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb234 (.mem L.sb L.so) kb else .bb237 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb221, run_bind, gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb234 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb234 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb237 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb234, run_bind, gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb237 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb237 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb34 (.mem L.sb L.so)
          else .bb259 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb237, run_bind, gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega), flip_byte,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h, gep_s h 64080 (by norm_num) (by norm_num),
    load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

theorem rbb259 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb259 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb264 (.mem L.sb L.so) b.toBitVec else .bb267 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb259, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb264 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb264 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb34 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb264, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

theorem rbb267 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb267 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb276 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, BitVec.ofNat 32 3, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb267, run_bind, gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb276`-`bb341` -/

theorem rbb276 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb276 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb295 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb311 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hs := htt.size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb276, run_bind, gep_s h 3152 (by norm_num) (by norm_num),
    loadPtr_tt h (clear_rand ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩).2.2.2.1,
        gep_s h 60 (by norm_num) (by norm_num),
    load_tpos_r h, gep_tt h t (by omega) (by omega) _ hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) _ hX, store_tpos_r h, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, link_of_entry,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb295 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb295 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb308 (.mem L.sb L.so) kb else .bb311 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb295, run_bind, gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb308 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb308 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb311 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb308, run_bind, gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb311 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb311 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb34 (.mem L.sb L.so)
          else .bb333 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb311, run_bind, gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega), flip_byte,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h, gep_s h 64080 (by norm_num) (by norm_num),
    load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

theorem rbb333 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb333 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb338 (.mem L.sb L.so) b.toBitVec else .bb341 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb333, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb338 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb338 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb34 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb338, run_bind, setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

/-- The bound check of the fourth `BZ_GET_FAST` (`bzlib.c:582`). -/
theorem rbb341 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb341 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb349 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
          k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb341, run_bind, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb349`-`bb446`: the count and the next `k0` -/

theorem rbb349 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb349 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb368 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb384 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hs := htt.size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb349, run_bind, gep_s h 3152 (by norm_num) (by norm_num),
    loadPtr_tt h (clear_rand ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩).2.2.2.1,
        gep_s h 60 (by norm_num) (by norm_num),
    load_tpos_r h, gep_tt h t (by omega) (by omega) _ hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) _ hX, store_tpos_r h, byte_of_entry,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, link_of_entry,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb368 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb368 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb381 (.mem L.sb L.so) kb else .bb384 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb368, run_bind, gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb381 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb381 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb384 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb381, run_bind, gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

/-- `k1 ^= BZ_RAND_MASK; s->nblock_used++; s->state_out_len = ((Int32)k1) + 4;` and the bound
check of the fifth `BZ_GET_FAST` (`bzlib.c:583-585`). -/
theorem rbb384 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x)
    (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rt k0 crc : BitVec 32) (zs : List
        (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb384 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb409 (.mem L.sb L.so)), cur m L (randDs ⟨ch,
          BitVec.ofNat 32 ((if (x - 1 == 1) = true then b ^^^ 1 else b).toNat + 4),
              BitVec.ofNat 32 (x - 1), rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 (u + 1),
                  crc⟩) zs out) := by
  have hk := (if (x - 1 == 1) = true then b ^^^ 1 else b).toNat_lt
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb384, run_bind, gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega),
    gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h, setWidth32_byte, flip_k0, setWidth8_byte,
    run_add_nsw (a := BitVec.ofNat 32 (if (x - 1 == 1) = true then b ^^^ 1 else b).toNat) (b :=
        BitVec.ofNat 32 4)
      (by rw [saddOverflow_ofNat32 _ 4 (by omega)]; simp),
    show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_add32,
    gep_s h 16 (by norm_num) (by norm_num), store_len_r h, gep_s h 60 (by norm_num) (by norm_num),
        load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem rbb409 (h : LayOk E.glob m L) {tt : Array UInt32} {nb : Nat} (htt : TT L tt nb)
    (hnb : nb < 2 ^ 31) (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb409 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb430 (.mem L.sb L.so) else .bb446 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat,
            BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, used, crc⟩) zs out) := by
  have hs := htt.size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb409, run_bind, gep_s h 3152 (by norm_num) (by norm_num),
    loadPtr_tt h (clear_rand ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩).2.2.2.1,
        gep_s h 60 (by norm_num) (by norm_num),
    load_tpos_r h, gep_tt h t (by omega) (by omega) _ hX,
    load_tt h t ht (by omega) _ (htt.entries t ht) _ hX, store_tpos_r h, byte_of_entry,
        setWidth32_byte, gep_s h 64 (by norm_num) (by norm_num), store_k0_r h,
    run_lshr (show (8 : BitVec 32).toNat < 32 by decide),
    show (8 : BitVec 32).toNat = 8 from rfl, link_of_entry,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb430 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List
        UInt8) :
    (step E (.bb430 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb443 (.mem L.sb L.so) else .bb446 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb430, run_bind, gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb443 (h : LayOk E.glob m L) (ch : BitVec 8) (len rn rt tp k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb443 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb446 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0, tp,
          k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb443, run_bind, gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

/-- `s->k0 ^= BZ_RAND_MASK; s->nblock_used++;` (`bzlib.c:586`). -/
theorem rbb446 (h : LayOk E.glob m L) (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31)
    (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rt tp crc : BitVec 32) (zs : List (Nat × List Byte))
        (out : List UInt8) :
    (step E (.bb446 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 x, rt, tp,
        BitVec.ofNat 32 b.toNat, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb34 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt,
          tp, BitVec.ofNat 32 (if (x - 1 == 1) = true then b ^^^ 1 else b).toNat,
              BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, step, bb446, run_bind, gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega), gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, flip_k0, store_k0_r h, gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h]
  rfl

end blocks

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
