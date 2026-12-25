import fn.unRLE_obuf_to_output_SMALL.Plain

/-!
# `unRLE_obuf_to_output_SMALL`: the randomised branch, block by block

One lemma per block of the randomised loop after its writes (`bzlib.c:557-586`), at the `DState`
the proof gives it (`cur m L (fastDs d)`); generated from one template per kind of block:

* `BZ_GET_FAST` (`bzlib_private.h:444-449`): the bound check (`pbb596`, `pbb660`, `pbb720`,
  `pbb780`, `pbb422`) and the read of `tt` (`pbb609`, `pbb669`, `pbb729`, `pbb788`, `pbb834`);
* `BZ_RAND_UPD_MASK` (`bzlib_private.h:143-149`): the reload of `rNToGo` (`pbb134`, ...) and the
  wrap of `rTPos` (`pbb147`, ...);
* the decrement, the flip by `BZ_RAND_MASK` and `nblock_used++` (`pbb150`, ..., `pbb499`);
* the comparisons with `k0` (`pbb652`, ...) and `s->k0 = k1` (`pbb657`, ...).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

section blocks
variable {E : Env} {m : Mem} {L : Lay}

/-- `if (s->nblock_used == s->save_nblock+1) return False;` (`bzlib.c:557`). -/
theorem pbb580 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb580 (.mem L.sb L.so))).run (cur m L (fastDs d) zs out) =
      .ok (.jump (if u == nb + 1 then .bb870 (0 : BitVec 8) else .bb588 (.mem L.sb L.so)),
          cur m L (fastDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb580,gep_s h 1092 (by norm_num) (by norm_num), load_used_f h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, bv_beq u (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- `if (s->nblock_used > s->save_nblock+1) return True;` (`bzlib.c:560-561`). -/
theorem pbb588 (h : LayOk E.glob m L) (nb : Nat) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (u : Nat) (hu : u < 2 ^ 31) (d : DSv) (hd : d.used = BitVec.ofNat 32 u) (zs : List (Nat × List
        Byte)) (out : List UInt8) :
    (step E (.bb588 (.mem L.sb L.so))).run (cur m L (fastDs d) zs out) =
      .ok (.jump (if decide (nb + 1 < u) then .bb870 (1 : BitVec 8) else .bb596 (.mem L.sb L.so)),
        cur m L (fastDs d) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb588,gep_s h 1092 (by norm_num) (by norm_num), load_used_f h, hd,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    ofNat_add_one32, slt_ofNat32 (nb + 1) u (by omega) hu]
  split <;> rfl

/-- `s->state_out_len = 1; s->state_out_ch = s->k0;` and the bound check of the first
`BZ_GET_FAST` (`bzlib.c:563-565`). -/
theorem pbb596 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (k0 : UInt8)
    (len rn rt used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb596 (.mem L.sb L.so))).run
        (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used,
            crc⟩) zs out) =
      .ok (.jump (.bb609 (.mem L.sb L.so)), cur m L (fastDs ⟨k0.toBitVec, BitVec.ofNat 32 1, rn,
          rt, BitVec.ofNat 32 t, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb596,gep_s h 16 (by norm_num) (by norm_num), store_len_f h,
    gep_s h 64 (by norm_num) (by norm_num), load_k0_f h, setWidth8_byte,
    gep_s h 12 (by norm_num) (by norm_num), store_ch_f h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb609`-`bb660` -/

theorem pbb652 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb652 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb657 (.mem L.sb L.so) b.toBitVec else .bb660 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb652,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_f h, byte_ne]
  split <;> rfl

theorem pbb657 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb657 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb515 (.mem L.sb L.so)), cur m L (fastDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb657,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_f h]
  rfl

theorem pbb660 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb660 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb669 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, BitVec.ofNat 32 2, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb660,gep_s h 16 (by norm_num) (by norm_num), store_len_f h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb669`-`bb720` -/

theorem pbb712 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb712 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb717 (.mem L.sb L.so) b.toBitVec else .bb720 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb712,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_f h, byte_ne]
  split <;> rfl

theorem pbb717 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb717 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb515 (.mem L.sb L.so)), cur m L (fastDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb717,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_f h]
  rfl

theorem pbb720 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb720 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb729 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, BitVec.ofNat 32 3, rn, rt, BitVec.ofNat 32 t, k0, used,
            crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb720,gep_s h 16 (by norm_num) (by norm_num), store_len_f h,
    gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb729`-`bb780` -/

theorem pbb772 (h : LayOk E.glob m L) (b k0 : UInt8) (ch : BitVec 8)
    (len rn rt tp used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb772 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp,
        BitVec.ofNat 32 k0.toNat, used, crc⟩) zs out) =
      .ok (.jump (if b != k0 then .bb777 (.mem L.sb L.so) b.toBitVec else .bb780 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, len, rn, rt, tp, BitVec.ofNat 32 k0.toNat, used, crc⟩) zs
          out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step, bb772,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    load_k0_f h, byte_ne]
  split <;> rfl

theorem pbb777 (h : LayOk E.glob m L) (b : UInt8) (ch : BitVec 8)
    (len rn rt tp k0 used crc : BitVec 32) (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb777 (.mem L.sb L.so) b.toBitVec)).run (cur m L (fastDs ⟨ch, len, rn, rt, tp, k0,
        used, crc⟩) zs out) =
      .ok (.jump (.bb515 (.mem L.sb L.so)), cur m L (fastDs ⟨ch, len, rn, rt, tp,
          BitVec.ofNat 32 b.toNat, used, crc⟩) zs out) := by
  simp only [bits_simp, run_bind, step, bb777,setWidth32_byte,
    gep_s h 64 (by norm_num) (by norm_num),
    store_k0_f h]
  rfl

/-- The bound check of the fourth `BZ_GET_FAST` (`bzlib.c:582`). -/
theorem pbb780 (h : LayOk E.glob m L) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs)) (t : Nat)
    (ht : t < 100000 * bs) (ch : BitVec 8) (len rn rt k0 used crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb780 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, used, crc⟩) zs out) =
      .ok (.jump (.bb788 (.mem L.sb L.so)), cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
          k0, used, crc⟩) zs out) := by
  simp only [bits_simp, Bits.run_branch, run_bind, step,
    bb780,gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast _).2.2.1 hbsv, run_mul,
    ule_bs bs t hbs ht, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### `bb788`-`bb499`: the count and the next `k0` -/

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` and the test for the end of the block
(`bzlib.c:781-782`), from `bb609`. -/
theorem pbb609 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rn rt k0 crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb609 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb515 (.mem L.sb L.so)
          else .bb652 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0,
            BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb609, gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_fast' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_fast _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_fast' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links h20 t ht), store_tpos_f h,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_f h,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` and the test for the end of the block
(`bzlib.c:781-782`), from `bb669`. -/
theorem pbb669 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rn rt k0 crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb669 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb515 (.mem L.sb L.so)
          else .bb712 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0,
            BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb669, gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_fast' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_fast _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_fast' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links h20 t ht), store_tpos_f h,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_f h,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- `BZ_GET_SMALL(k1); s->nblock_used++;` and the test for the end of the block
(`bzlib.c:781-782`), from `bb729`. -/
theorem pbb729 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 1 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (t u : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rn rt k0 crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb729 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (if u + 1 == nb + 1 then .bb515 (.mem L.sb L.so)
          else .bb772 (.mem L.sb L.so) ((tt[t]! &&& 0xff).toUInt8).toBitVec),
        cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0,
            BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb729, gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_fast' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_fast _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_fast' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links h20 t ht), store_tpos_f h,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_f h,
    gep_s h 64080 (by norm_num) (by norm_num), load_nb h (clear_fast _).2.2.2.2 hnbv,
    run_add_nsw (a := BitVec.ofNat 32 nb) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 nb 1 (by omega)]; simp),
    bv_beq (u + 1) (nb + 1) (by omega) (by omega)]
  split <;> rfl

/-- The count: `BZ_GET_SMALL(k1); s->nblock_used++; s->state_out_len = ((Int32)k1) + 4;` and the
bound check of the next `BZ_GET_SMALL` (`bzlib.c:796-798`), from `bb788`. -/
theorem pbb788 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs)
    (t u : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rn rt k0 crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb788 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb834 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8.toNat + 4), rn, rt,
            BitVec.ofNat 32 (tt[t]! >>> 8).toNat, k0, BitVec.ofNat 32 (u + 1), crc⟩) zs out) := by
  have hk := ((tt[t]! &&& 0xff).toUInt8).toNat_lt
  have hl := htt.links t ht
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, k0, BitVec.ofNat 32 u, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb788, gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_fast' _).2, asInt_int, setWidth8_ofNat32,
    byte_of_bucket,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_fast _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_fast' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, show (BitVec.ofNat 32 t <<< 2) &&& BitVec.ofNat 32 4 =
      BitVec.ofNat 32 (4 * (t % 2)) from shift_amt t, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links h20 t ht), store_tpos_f h,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_f h, setWidth32_byte,
    run_add_nsw (a := BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat) (b :=
        BitVec.ofNat 32 4)
      (by rw [saddOverflow_ofNat32 _ 4 (by omega)]; simp),
    show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_add32,
    gep_s h 16 (by norm_num) (by norm_num), store_len_f h,
    gep_s h 40 (by norm_num) (by norm_num), load_bs h (clear_fast _).2.2.1 hbsv, run_mul,
    ule_bs bs (tt[t]! >>> 8).toNat hbs (by omega), Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `BZ_GET_SMALL(s->k0); s->nblock_used++;` (`bzlib.c:799`), from `bb834`, back to the top. -/
theorem pbb834 (hix : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20)
    (t u : Nat) (ht : t < nb) (hu : u + 1 < 2 ^ 31) (ch : BitVec 8) (len rn rt k0 crc : BitVec 32)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (step E (.bb834 (.mem L.sb L.so))).run (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t,
        k0, BitVec.ofNat 32 u, crc⟩) zs out) =
      .ok (.jump (.bb515 (.mem L.sb L.so)),
        cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 (tt[t]! >>> 8).toNat,
            BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, BitVec.ofNat 32 (u + 1), crc⟩)
          zs out) := by
  have hls := htt.l_size
  have hqs := htt.q_size
  have hX := cur_tb h htt (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, BitVec.ofNat 32 u, crc⟩) zs out
  obtain ⟨v, d, hbits, hd, hv⟩ := htt.q_entries t ht
  obtain ⟨tag, hq⟩ := load_ll4 h t ht (by omega) hbits _ hX
  obtain ⟨Z, hZ, hZ'⟩ := nib_and v d _ tag (4 * (t % 2)) (by omega) hd hv
    (cur m L (fastDs ⟨ch, len, rn, rt, BitVec.ofNat 32 t, BitVec.ofNat 32 ((tt[t]! &&& 0xff).toUInt8).toNat, BitVec.ofNat 32 u, crc⟩) zs out)
  simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step,
    bb834, gep_s h 60 (by norm_num) (by norm_num), load_tpos_f h,
    gep_s h 1096 (by norm_num) (by norm_num), gep_cf h,
    call_F hix h hs htt (by omega) t ht (clear_fast' _).2, asInt_int, k0_of_bucket,
    gep_s h 64 (by norm_num) (by norm_num), store_k0_f h,
    gep_s h 3160 (by norm_num) (by norm_num), loadPtr_ll16 h (clear_fast _).2.2.2.1,
    gep_ll16 h t (by omega) (by omega) _ hX,
    load_ll16 h t ht (by omega) _ (htt.l_entries t ht) _ hX,
    gep_s h 3168 (by norm_num) (by norm_num), loadPtr_ll4 h (clear_fast' _).1,
    run_lshr (show (1 : BitVec 32).toNat < 32 by decide), lshr_one t (by omega),
    gep_ll4 h t (by omega) (by omega) _ hX, hq,
    run_shl (show (2 : BitVec 32).toNat < 32 by decide), show (2 : BitVec 32).toNat = 2 from rfl,
    shift_amt, hZ, hZ',
    run_shl (show (16 : BitVec 32).toNat < 32 by decide),
    show (16 : BitVec 32).toNat = 16 from rfl,
    link_of _ (link_lt htt.links h20 t ht), store_tpos_f h,
    gep_s h 1092 (by norm_num) (by norm_num), load_used_f h,
    run_add_nsw (a := BitVec.ofNat 32 u) (b := 1)
      (by rw [one32, saddOverflow_ofNat32 u 1 hu]; simp),
    ofNat_add_one32, store_used_f h]
  rfl

end blocks

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
