import unRLE_obuf_to_output_FAST.Step

/-!
# `unRLE_obuf_to_output_FAST`: loads from the three tables

* `ld_tt`: `c_tt[c_tPos]` (`BZ_GET_FAST_C`, `bzlib_private.h:454`) and `s->tt[s->tPos]`
  (`BZ_GET_FAST`, `bzlib_private.h:447`): the word at index `i < tt.size` of the block `tt` is the
  Oracle's `tt[i]!`.
* `ld_crc`: `BZ2_crc32Table[(crc >> 24) ^ ch]` (`BZ_UPDATE_CRC`, `bzlib_private.h:167-172`), and
  `crc_bits`: with the shift and the `xor` the nodes compute, the Oracle's `Crc.updateByte`.
  `crc_idx` and `updateByte_bits` are `fn/add_pair_to_block/Steps.lean`'s, copied (a function task
  imports only its callees).
* `ld_rn`: `BZ2_rNums[s->rTPos]` (`BZ_RAND_UPD_MASK`, `bzlib_private.h:145`), for `rTPos < 512`.
-/

namespace Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST

open LeanMLIR Bzip2LeanMLIR.CFG

section
variable {c : Ctx} {rb : BitVec 8} {s : GlobalState}

/-- The byte offset of word `i` of a table at offset `o`. -/
theorem off_word (o : BitVec 64) (x : BitVec 64) (i : Nat) (hx : x.toNat = i)
    (h : o.toNat + 4 * i < 2 ^ 64) :
    (o + x * BitVec.ofInt 64 4).toNat = o.toNat + 4 * i := by
  have h4 : (BitVec.ofInt 64 4).toNat = 4 := by simp
  rw [BitVec.toNat_add, BitVec.toNat_mul, h4, hx]
  rw [Nat.mod_eq_of_lt (by omega : i * 4 < 2 ^ 64), Nat.mul_comm i 4, Nat.mod_eq_of_lt h]

/-- A word of a table at `⟨b, o⟩`, `4 * i` bytes in, through `ptradd`. -/
theorem ld_word {b : BlockId} {o : BitVec 64} {x : BitVec 64} {i : Nat} (hx : x.toNat = i)
    (h : o.toNat + 4 * i < 2 ^ 64) (hin : InB s b (8 * (o.toNat + 4 * i)) 32) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value (⟨b, o⟩ : Pointer))
      (PoisonOr.value (x * BitVec.ofInt 64 4))) 32) : EffectM (LLVM.IntW 32)) s =
      .value (.value (rdB s b (8 * (o.toNat + 4 * i)) 32), s) := by
  rw [ptradd_val]
  have e := off_word o x i hx h
  have := load_rd (s := s) (b := b) (o := o + x * BitVec.ofInt 64 4) (w := 32) (by rw [e]; exact hin)
  rw [e] at this
  exact this

theorem toNat_zext64 (i : Nat) (h : i < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 i)).toNat = i := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem toNat_sext64 (j : Nat) (h : j < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 j)).toNat = j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

/-- `tt[i]`, for `i < tt.size` (`bzlib_private.h:447`, `454`). -/
theorem ld_tt (hc : c.Ok) (hK : Const c rb s) (i : Nat) (hi : i < c.tt.size) (h32 : i < 2 ^ 32) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value c.pt)
      (PoisonOr.value (BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 4))) 32) :
      EffectM (LLVM.IntW 32)) s = .value (.value (c.tt[i]!).toBitVec, s) := by
  have hT := hc.sT
  rcases hp : c.pt with ⟨b, o⟩
  have ho : o = c.pt.offset := by rw [hp]
  have hb : b = c.pt.id := by rw [hp]
  subst ho hb
  rw [ld_word (toNat_zext64 i h32) (by omega) (hK.tt i hi).1, (hK.tt i hi).2]

/-- `BZ2_rNums[j]`, for `j < 512` (`bzlib_private.h:145`). -/
theorem ld_rn (hc : c.Ok) (hK : Const c rb s) (j : Nat) (hj : j < 512) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value c.pr)
      (PoisonOr.value (BitVec.signExtend 64 (BitVec.ofNat 32 j) * BitVec.ofInt 64 4))) 32) :
      EffectM (LLVM.IntW 32)) s =
      .value (.value (BitVec.ofNat 32 Bzip2.Oracle.Decompress.Block.Rand.rNums[j]!), s) := by
  have hR := hc.sR
  rcases hp : c.pr with ⟨b, o⟩
  have ho : o = c.pr.offset := by rw [hp]
  have hb : b = c.pr.id := by rw [hp]
  subst ho hb
  rw [ld_word (toNat_sext64 j (by omega)) (by omega) (hK.rn j hj).1, (hK.rn j hj).2]

/-! ### `BZ_UPDATE_CRC` -/

/-- The index `BZ_UPDATE_CRC` computes, `(crc >> 24) ^ ch` (`bzlib_private.h:167-172`), as the IR
computes it, is a byte, and it is the one `Crc.updateByte` looks up (`add_pair_to_block`'s). -/
theorem crc_idx (crc : UInt32) (c : UInt8) :
    ((crc >>> 24) ^^^ c.toUInt32).toNat &&& 0xff =
      (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat ∧
    (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat < 256 := by
  have h24 : (BitVec.ofInt 32 24).toNat = 24 := by simp
  have h24' : (UInt32.toBitVec 24 % 32).toNat = 24 := by decide
  have hlt : (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
      BitVec.zeroExtend 32 c.toBitVec).toNat < 256 := by
    rw [BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h24]
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have h1 : crc.toBitVec.toNat >>> 24 < 2 ^ 8 := by
      rw [Nat.shiftRight_eq_div_pow]; have := crc.toBitVec.isLt; omega
    have h2 : c.toNat % 2 ^ 32 < 2 ^ 8 := by have := c.toNat_lt; omega
    exact Nat.xor_lt_two_pow h1 h2
  refine ⟨?_, hlt⟩
  rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have e : ((crc >>> 24) ^^^ c.toUInt32).toNat =
      (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat := by
    show ((crc >>> 24) ^^^ c.toUInt32).toBitVec.toNat = _
    rw [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32]
    rw [BitVec.toNat_xor, BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
      h24, h24']
  rw [e, Nat.mod_eq_of_lt hlt]

/-- One `BZ_UPDATE_CRC` as the IR computes it is the Oracle's `Crc.updateByte`
(`add_pair_to_block`'s). -/
theorem updateByte_bits (crc : UInt32) (c : UInt8) :
    (Bzip2.Oracle.Crc.updateByte crc c).toBitVec =
      crc.toBitVec <<< BitVec.ofInt 32 8 ^^^ (Bzip2.Oracle.Crc.table[
        (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
          BitVec.zeroExtend 32 c.toBitVec).toNat]!).toBitVec := by
  unfold Bzip2.Oracle.Crc.updateByte
  rw [(crc_idx crc c).1, UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft]
  congr 1

/-- `BZ2_crc32Table[(crc >> 24) ^ ch]`. -/
theorem ld_crc (hc : c.Ok) (hK : Const c rb s) (crc : UInt32) (ch : UInt8) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value c.pc)
      (PoisonOr.value (BitVec.zeroExtend 64 (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
        BitVec.zeroExtend 32 ch.toBitVec) * BitVec.ofInt 64 4))) 32) :
      EffectM (LLVM.IntW 32)) s =
      .value (.value (Bzip2.Oracle.Crc.table[(crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
          BitVec.zeroExtend 32 ch.toBitVec).toNat]!).toBitVec, s) := by
  have hC := hc.sC
  have hlt := (crc_idx crc ch).2
  rcases hp : c.pc with ⟨b, o⟩
  have ho : o = c.pc.offset := by rw [hp]
  have hb : b = c.pc.id := by rw [hp]
  subst ho hb
  have hx : (BitVec.zeroExtend 64 (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
      BitVec.zeroExtend 32 ch.toBitVec)).toNat = (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
      BitVec.zeroExtend 32 ch.toBitVec).toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  rw [ld_word hx (by omega) (hK.crc _ hlt).1, (hK.crc _ hlt).2]

/-- The new CRC after `BZ_UPDATE_CRC`: `(crc << 8) ^ table[…]`. -/
theorem crc_bits (crc : UInt32) (ch : UInt8) :
    crc.toBitVec <<< BitVec.ofInt 32 8 ^^^ (Bzip2.Oracle.Crc.table[(crc.toBitVec >>>
      BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 ch.toBitVec).toNat]!).toBitVec =
      (Bzip2.Oracle.Crc.updateByte crc ch).toBitVec :=
  (updateByte_bits crc ch).symm

theorem ge32_24 : (BitVec.ofInt 32 24 ≥ ((32 : Nat) : BitVec 32)) = False := eq_false (by decide)
theorem ge32_8 : (BitVec.ofInt 32 8 ≥ ((32 : Nat) : BitVec 32)) = False := eq_false (by decide)

end

end Bzip2LeanMLIR.Fn.unRLE_obuf_to_output_FAST
