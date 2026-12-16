import bsW.Mem

/-!
# `bsW`: tools for the proof

* `bsw_denote`: the track's `sllvm_denote` (`Bzip2LeanMLIR/CFG.lean`), which also unfolds
  `select` and `xor`. Upstream, `InstCombine.LLVM.Op.select` and `.xor` are compositions
  (`MOp.select ∘ .concrete`), like `icmp`, and the denotation's `match` does not reduce until they
  are unfolded. (The same as `BZ2_hbAssignCodes`'s `hb_denote`; a candidate for the shared
  library.)
* The byte offsets of the four `EState` fields `bsW` uses (`ir.ll`: `getelementptr` of
  `%struct.EState` fields 11, 19, 24 and 25): `zbits` at 80, `numZ` at 116, `bsBuff` at 640 and
  `bsLive` at 644 (`bzlib_private.h:219`, `232`, `241`, `242`).
* `ptrBits q`: the 64 bits by which the memory holds the pointer `q` (patch `0004`: block id in
  bits 40-63, offset in bits 0-39); `intToPtr` reads it back as `q`.
* 32-bit arithmetic on small naturals, in the forms the nodes produce.
-/

namespace Bzip2LeanMLIR.Fn.bsW

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Unfold a node's denotation into `EffectM` code (`sllvm_denote`, plus `select` and `xor`). -/
macro "bsw_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-! ### Pointers -/

theorem ptradd_val (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value ({ id := p.id, offset := p.offset + x } : Pointer) := rfl

/-- The 64 bits by which the memory holds the pointer `q`: patch `0004`'s `ptrToInt`, block id in
bits 40 to 63 and offset in bits 0 to 39. -/
def ptrBits (q : Pointer) : BitVec 64 := BitVec.ofNat 64 (q.id.id * 2 ^ 40 + q.offset.toNat)

/-- A pointer with an encoding (block id `< 2^24`, offset `< 2^40`) is stored as `ptrBits`. -/
theorem ptrToInt_value (q : Pointer) (hid : q.id.id < 2 ^ 24) (hoff : q.offset.toNat < 2 ^ 40) :
    SLLVM.ptrToInt (PoisonOr.value q) = PoisonOr.value (ptrBits q) := by
  have h : q.id.id < 2 ^ (64 - 40) ∧ q.offset.toNat < 2 ^ 40 := ⟨by simpa using hid, hoff⟩
  simp only [SLLVM.ptrToInt, SLLVM.ptrOffsetBits, ptrBits, PoisonOr.value_bind, h, and_self,
    ite_true]
  rfl

/-- `intToPtr` reads `ptrBits q` back as `q`. -/
theorem intToPtr_ptrBits (q : Pointer) (hid : q.id.id < 2 ^ 24) (hoff : q.offset.toNat < 2 ^ 40) :
    SLLVM.intToPtr (PoisonOr.value (ptrBits q)) = PoisonOr.value q := by
  have hlt : q.id.id * 2 ^ 40 + q.offset.toNat < 2 ^ 64 := by omega
  have ht : (ptrBits q).toNat = q.id.id * 2 ^ 40 + q.offset.toNat := by
    simp only [ptrBits, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  simp only [SLLVM.intToPtr, SLLVM.ptrOffsetBits, PoisonOr.value_bind, ht]
  have h1 : (q.id.id * 2 ^ 40 + q.offset.toNat) / 2 ^ 40 = q.id.id := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hoff, Nat.zero_add]
  have h2 : (q.id.id * 2 ^ 40 + q.offset.toNat) % 2 ^ 40 = q.offset.toNat := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  rw [h1, h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-! ### Field offsets -/

theorem off80 (o : BitVec 64) (h : o.toNat + 648 ≤ 2 ^ 64) :
    (o + BitVec.ofInt 64 80).toNat = o.toNat + 80 := by
  have : (BitVec.ofInt 64 80).toNat = 80 := by decide
  rw [BitVec.toNat_add, this]; omega

theorem off116 (o : BitVec 64) (h : o.toNat + 648 ≤ 2 ^ 64) :
    (o + BitVec.ofInt 64 116).toNat = o.toNat + 116 := by
  have : (BitVec.ofInt 64 116).toNat = 116 := by decide
  rw [BitVec.toNat_add, this]; omega

theorem off640 (o : BitVec 64) (h : o.toNat + 648 ≤ 2 ^ 64) :
    (o + BitVec.ofInt 64 640).toNat = o.toNat + 640 := by
  have : (BitVec.ofInt 64 640).toNat = 640 := by decide
  rw [BitVec.toNat_add, this]; omega

theorem off644 (o : BitVec 64) (h : o.toNat + 648 ≤ 2 ^ 64) :
    (o + BitVec.ofInt 64 644).toNat = o.toNat + 644 := by
  have : (BitVec.ofInt 64 644).toNat = 644 := by decide
  rw [BitVec.toNat_add, this]; omega

/-- The byte offset of `getelementptr i8, zbits, (sext numZ)`. -/
theorem off_sext (o : BitVec 64) (i : Nat) (h : i < 2 ^ 31) (ho : o.toNat + i < 2 ^ 64) :
    (o + BitVec.signExtend 64 (BitVec.ofNat 32 i)).toNat = o.toNat + i := by
  have hs : BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
      simp; omega
  rw [hs, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt ho]

/-! ### 32-bit arithmetic on naturals below `2^31` -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem toInt_ofInt32 (z : Int) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) :
    (BitVec.ofInt 32 z).toInt = z :=
  BitVec.toInt_ofInt_eq_self (by decide) h1 h2

/-- `bsLive >= 8` (`compress.c:60`, `ir.ll` `bb3`). -/
theorem sle8 (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofInt 32 8 ≤ₛ BitVec.ofNat 32 x) = decide (8 ≤ x) := by
  simp only [BitVec.sle, toInt_ofNat32 x hx, toInt_ofInt32 8 (by decide) (by decide)]
  by_cases h : 8 ≤ x <;> simp [h]

/-- `numZ++` (`compress.c:63`) does not overflow. -/
theorem saddOverflow_one {i : Nat} (h : i + 1 < 2 ^ 31) :
    (BitVec.ofNat 32 i).saddOverflow (BitVec.ofInt 32 1) = false := by
  simp only [BitVec.saddOverflow, toInt_ofNat32 i (by omega),
    toInt_ofInt32 1 (by decide) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem add_one32 (i : Nat) : BitVec.ofNat 32 i + BitVec.ofInt 32 1 = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.ofInt 32 1).toNat = 1 := by decide
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, this]
  omega

/-- `bsLive -= 8` (`compress.c:65`) does not overflow. -/
theorem ssubOverflow_eight {i : Nat} (h8 : 8 ≤ i) (h : i < 2 ^ 31) :
    (BitVec.ofNat 32 i).ssubOverflow (BitVec.ofInt 32 8) = false := by
  simp only [BitVec.ssubOverflow, toInt_ofNat32 i h, toInt_ofInt32 8 (by decide) (by decide),
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem sub_eight32 (i : Nat) (h8 : 8 ≤ i) :
    BitVec.ofNat 32 i - BitVec.ofInt 32 8 = BitVec.ofNat 32 (i - 8) := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.ofInt 32 8).toNat = 8 := by decide
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, this]
  omega

/-- The shift amounts 24 and 8 of `compress.c:62` and `64` are below the width. -/
theorem shift24_ok : ¬ (BitVec.ofInt 32 24 ≥ ((32 : Nat) : BitVec 32)) := by decide
theorem shift8_ok : ¬ (BitVec.ofInt 32 8 ≥ ((32 : Nat) : BitVec 32)) := by decide

theorem shl8 (x : BitVec 32) : x <<< BitVec.ofInt 32 8 = x <<< (8 : Nat) := by
  have : (BitVec.ofInt 32 8).toNat = 8 := by decide
  rw [BitVec.shiftLeft_eq', this]

/-- `(UChar)(bsBuff >> 24)` (`compress.c:62`), as a byte. -/
theorem trunc_top (x : BitVec 32) :
    BitVec.truncate 8 (x >>> BitVec.ofInt 32 24) = BitVec.ofNat 8 (x.toNat / 2 ^ 24) := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.ofInt 32 24).toNat = 24 := by decide
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.ushiftRight_eq', this,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-! The last block, `compress.c:76-77`: `32 - bsLive - n`, the shift, `bsLive + n`. -/

theorem ssubOverflow_32 {r : Nat} (h : r < 8) :
    (BitVec.ofInt 32 32).ssubOverflow (BitVec.ofNat 32 r) = false := by
  simp only [BitVec.ssubOverflow, toInt_ofNat32 r (by omega),
    toInt_ofInt32 32 (by decide) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem sub_32 (r : Nat) (h : r ≤ 32) :
    BitVec.ofInt 32 32 - BitVec.ofNat 32 r = BitVec.ofNat 32 (32 - r) := by
  apply BitVec.eq_of_toNat_eq
  have : (BitVec.ofInt 32 32).toNat = 32 := by decide
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, this]
  omega

theorem ssubOverflow_n {a n : Nat} (ha : a ≤ 32) (hn : n ≤ 32) :
    (BitVec.ofNat 32 a).ssubOverflow (BitVec.ofNat 32 n) = false := by
  simp only [BitVec.ssubOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 n (by omega),
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem sub_n (a n : Nat) (h : n ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 n = BitVec.ofNat 32 (a - n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem shift_ok {t : Nat} (h : t < 32) : ¬ (BitVec.ofNat 32 t ≥ ((32 : Nat) : BitVec 32)) := by
  simp only [ge_iff_le, BitVec.le_def]
  simp only [BitVec.toNat_ofNat, BitVec.natCast_eq_ofNat]
  omega

theorem shl_nat (x : BitVec 32) (t : Nat) (h : t < 32) : x <<< BitVec.ofNat 32 t = x <<< (t : Nat) := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem saddOverflow_n {r n : Nat} (hr : r < 2 ^ 30) (hn : n < 2 ^ 30) :
    (BitVec.ofNat 32 r).saddOverflow (BitVec.ofNat 32 n) = false := by
  simp only [BitVec.saddOverflow, toInt_ofNat32 r (by omega), toInt_ofNat32 n (by omega),
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem add_n32 (r n : Nat) : BitVec.ofNat 32 r + BitVec.ofNat 32 n = BitVec.ofNat 32 (r + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Bzip2LeanMLIR.Fn.bsW
