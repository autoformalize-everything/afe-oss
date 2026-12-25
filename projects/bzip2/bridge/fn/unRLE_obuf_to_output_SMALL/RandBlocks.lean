import fn.unRLE_obuf_to_output_SMALL.Rand

/-!
# `unRLE_obuf_to_output_SMALL`: the randomised branch, block by block

One lemma per block of the randomised loop after its writes (`bzlib.c:727-756`), at the `DState`
the proof gives it (`cur m L (randDs d)`); generated from one template per kind of block:

* `BZ_GET_SMALL` (`bzlib_private.h:475-479`): the bound check (`rbb85`, `rbb180`, `rbb271`,
  `rbb362`, `rbb422`) and the call of `BZ2_indexIntoF` with the read of `ll16` and `ll4` (`rbb98`, `rbb189`, `rbb280`, `rbb370`, `rbb447`);
* `BZ_RAND_UPD_MASK` (`bzlib_private.h:143-149`): the reload of `rNToGo` (`rbb134`, ...) and the
  wrap of `rTPos` (`rbb147`, ...);
* the decrement, the flip by `BZ_RAND_MASK` and `nblock_used++` (`rbb150`, ..., `rbb499`);
* the comparisons with `k0` (`rbb172`, ...) and `s->k0 = k1` (`rbb177`, ...).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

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

/-- `if (s->nblock_used == s->save_nblock+1) return False;` (`bzlib.c:727`). -/
theorem rbb69 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb69 (.mem L.sb L.so))).run (cur m L (randDs d) zs out) =
      .ok (.jump (if u == nb + 1 then .bb870 (0 : BitVec 8) else .bb77 (.mem L.sb L.so)),
          cur m L (randDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb69,gep_s h 1092 (by norm_num) (by norm_num), load_used_r h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, bv_beq u (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- `if (s->nblock_used > s->save_nblock+1) return True;` (`bzlib.c:730-731`). -/
theorem rbb77 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb77 (.mem L.sb L.so))).run (cur m L (randDs d) zs out) =
      .ok (.jump (if decide (nb + 1 < u) then .bb870 (1 : BitVec 8) else .bb85 (.mem L.sb L.so)),
        cur m L (randDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb77,gep_s h 1092 (by norm_num) (by norm_num), load_used_r h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_rand _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, slt_ofNat32 (nb + 1) u (by omega) hu]
  split <;> rfl

/-- `s->state_out_len = 1; s->state_out_ch = s->k0;` and the bound check of the first
`BZ_GET_SMALL` (`bzlib.c:733-735`). -/
theorem rbb85 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (k0 : UInt8)
    (len rn rt used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb85 (.mem L.sb L.so))).run
        (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used,
            crc⟩) zs out) =
      .ok (.jump (.bb98 (.mem L.sb L.so)), cur m L (randDs ⟨k0.toBitVec, BitVec.ofNat 32 1, rn,
          rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb85,gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 64 (by norm_num) (by norm_num), load_k0_r h, setWidth8_byte,
    gep_s h 12 (by norm_num) (by norm_num), store_ch_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb98`-`bb180` -/

theorem rbb98 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb ≤ 2 ^ 20)
    (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb98 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb134 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb150 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb98, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_rand' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_rand _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_rand' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links hnb t ht), store_tpos_r h,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb134 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb134 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb147 (.mem L.sb L.so) kb else .bb150 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb134,gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb147 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb147 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb150 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb147,gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb150 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb150 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb4 (.mem L.sb L.so)
          else .bb172 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_select, run_bind, step,
    bb150,gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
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

theorem rbb172 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb172 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb177 (.mem L.sb L.so) b.toBitVec else .bb180 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb172,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb177 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb177 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb4 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb177,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

theorem rbb180 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb180 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb189 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, BitVec.ofNat 32 2, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb180,gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb189`-`bb271` -/

theorem rbb189 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb ≤ 2 ^ 20)
    (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb189 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb225 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb241 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb189, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_rand' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_rand _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_rand' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links hnb t ht), store_tpos_r h,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb225 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb225 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb238 (.mem L.sb L.so) kb else .bb241 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb225,gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb238 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb238 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb241 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb238,gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb241 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb241 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb4 (.mem L.sb L.so)
          else .bb263 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_select, run_bind, step,
    bb241,gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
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

theorem rbb263 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb263 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb268 (.mem L.sb L.so) b.toBitVec else .bb271 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb263,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb268 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb268 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb4 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb268,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

theorem rbb271 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb271 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb280 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, BitVec.ofNat 32 3, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb271,gep_s h 16 (by norm_num) (by norm_num), store_len_r h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb280`-`bb362` -/

theorem rbb280 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb ≤ 2 ^ 20)
    (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb280 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb316 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb332 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb280, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_rand' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_rand _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_rand' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links hnb t ht), store_tpos_r h,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb316 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb316 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb329 (.mem L.sb L.so) kb else .bb332 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb316,gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb329 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb329 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb332 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb329,gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

theorem rbb332 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31)
    (ch : BitVec 8) (len rt tp k0 crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8)
        :
    (step E (.bb332 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, tp, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb4 (.mem L.sb L.so)
          else .bb354 (.mem L.sb L.so) (if (x - 1 == 1) = true then b ^^^ 1 else b).toBitVec),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt, tp, k0, BitVec.ofNat 32 (u + 1),
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_select, run_bind, step,
    bb332,gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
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

theorem rbb354 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb354 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb359 (.mem L.sb L.so) b.toBitVec else .bb362 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb354,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, byte_ne]
  split <;> rfl

theorem rbb359 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb359 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb4 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb359,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_r h]
  rfl

/-- The bound check of the fourth `BZ_GET_SMALL` (`bzlib.c:752`). -/
theorem rbb362 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb362 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb370 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
          k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb362,gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_rand _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb370`-`bb499`: the count and the next `k0` -/

theorem rbb370 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb ≤ 2 ^ 20)
    (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb370 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb406 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec
          else .bb422 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, used,
            crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, used, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb370, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_rand' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_rand _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_rand' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links hnb t ht), store_tpos_r h,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb406 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (kb : BitVec 8) (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb406 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt,
        tp, k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb419 (.mem L.sb L.so) kb else .bb422 (.mem L.sb L.so) kb),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb406,gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb419 (h : LayOk E.glob m L) (kb : BitVec 8) (ch : BitVec 8) (len rn rt tp k0 used crc :
    BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb419 (.mem L.sb L.so) kb)).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb422 (.mem L.sb L.so) kb), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0,
          tp, k0, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb419,gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

/-- `k1 ^= BZ_RAND_MASK; s->nblock_used++; s->state_out_len = ((Int32)k1) + 4;` and the bound
check of the fifth `BZ_GET_SMALL` (`bzlib.c:753-755`). -/
theorem rbb422 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x)
    (hx : x < 2 ^ 31) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rt k0 crc : BitVec 32) (zs : List
        (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb422 (.mem L.sb L.so) b.toBitVec)).run (cur m L (randDs ⟨ch, len,
        BitVec.ofNat 32 x, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb447 (.mem L.sb L.so)), cur m L (randDs ⟨ch,
          BitVec.ofNat 32 ((if (x - 1 == 1) = true then b ^^^ 1 else b).toNat + 4),
              BitVec.ofNat 32 (x - 1), rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 (u + 1),
                  crc⟩) zs out) := by
  have hk := (if (x - 1 == 1) = true then b ^^^ 1 else b).toNat_lt
  simp only [bits_simp, Bits.run_branch, Bits.run_select, run_bind, step,
    bb422,gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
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

theorem rbb447 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb ≤ 2 ^ 20)
    (t : Nat) (ht : t < nb) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb447 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rn == 0 then .bb483 (.mem L.sb L.so) else .bb499 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat,
            BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, used, crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
    BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, used, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (randDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
      BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, used, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb447, gep_s h 60 (by norm_num) (by norm_num), load_tpos_r h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_rand' _).2, asInt_int, k0_of_bucket,
    gep_s h 64 (by norm_num) (by norm_num), store_k0_r h,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_rand _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_rand' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links hnb t ht), store_tpos_r h,
    gep_s h 24 (by norm_num) (by norm_num), load_rn_r h]
  split <;> rfl

theorem rbb483 (h : LayOk E.glob m L) (hr : RandOk E.glob m L) (rt : Nat) (hrt : rt < 512)
    (ch : BitVec 8) (len rn tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List
        UInt8) :
    (step E (.bb483 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp,
        k0, used, crc⟩) zs out) =
      .ok (.jump (if rt + 1 == 512 then .bb496 (.mem L.sb L.so) else .bb499 (.mem L.sb L.so)),
        cur m L (randDs ⟨ch, len, BitVec.ofNat 32 Rand.rNums[rt]!, BitVec.ofNat 32 (rt + 1), tp,
            k0, used, crc⟩) zs out) := by
  have hX := cur_rb hr (randDs ⟨ch, len, rn, BitVec.ofNat 32 rt, tp, k0, used, crc⟩) zs out
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb483,gep_s h 28 (by norm_num) (by norm_num), load_rt_r h,
    gep_rnums hr rt hrt _ hX, load_rnums hr rt hrt _ hX,
    gep_s h 24 (by norm_num) (by norm_num), store_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 rt) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 rt 1 (by omega)]; simp),
    ofNat_add_one32, store_rt_r h, beq512 (rt + 1) (by omega)]
  split <;> rfl

theorem rbb496 (h : LayOk E.glob m L) (ch : BitVec 8) (len rn rt tp k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb496 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, rn, rt, tp, k0, used,
        crc⟩) zs out) =
      .ok (.jump (.bb499 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, rn, BitVec.ofNat 32 0, tp,
          k0, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb496,gep_s h 28 (by norm_num) (by norm_num), store_rt_r h]
  rfl

/-- `s->k0 ^= BZ_RAND_MASK; s->nblock_used++;` (`bzlib.c:756`). -/
theorem rbb499 (h : LayOk E.glob m L) (b : UInt8) (x u : Nat) (hx1 : 1 ≤ x) (hx : x < 2 ^ 31)
    (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rt tp crc : BitVec 32) (zs : List (Nat × List Byte))
        (out : List UInt8) :
    (step E (.bb499 (.mem L.sb L.so))).run (cur m L (randDs ⟨ch, len, BitVec.ofNat 32 x, rt, tp,
        BitVec.ofNat 32 b.toNat, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb4 (.mem L.sb L.so)), cur m L (randDs ⟨ch, len, BitVec.ofNat 32 (x - 1), rt,
          tp, BitVec.ofNat 32 (if (x - 1 == 1) = true then b ^^^ 1 else b).toNat,
              BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_select, run_bind, step,
    bb499,gep_s h 24 (by norm_num) (by norm_num), load_rn_r h,
    run_add_nsw (a := BitVec.ofNat 32 x) (b := BitVec.ofInt 32 (-1))
      (by rw [saddOverflow_minus_one x hx1 hx]; simp), ofNat_sub_one32 x hx1,
    store_rn_r h, beq1 (x - 1) (by omega), gep_s h 64 (by norm_num) (by norm_num),
    load_k0_r h, flip_k0, store_k0_r h, gep_s h 1092 (by norm_num) (by norm_num), load_used_r h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_r h]
  rfl

end blocks

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
