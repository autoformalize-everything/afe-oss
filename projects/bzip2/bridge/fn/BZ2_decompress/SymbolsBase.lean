import fn.BZ2_decompress.SymbolsBlocks

/-!
# What the proofs of the symbol loop share

`Steps E K l m l' m'`: from the block `l` with memory `m`, after at most `K` blocks, the run is
at `l'` with `m'`. The rest is arithmetic on the C's `Int32`s, as fully defined `Bits 32`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

namespace Sym

/-! ## Runs of blocks -/

/-- At most `K` blocks from `l` to `l'`. -/
def Steps (E : Env) (K : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ K, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

theorem Steps.one {E l m l' m'} (h : (step E l).run m = .ok (.jump l', m')) :
    Steps E 1 l m l' m' :=
  ⟨1, le_refl _, fun fuel => by rw [run_step_succ, h]⟩

theorem Steps.refl (E l m) : Steps E 0 l m l m := ⟨0, le_refl _, fun _ => rfl⟩

theorem Steps.trans {E a b l m l' m' l'' m''} (h1 : Steps E a l m l' m')
    (h2 : Steps E b l' m' l'' m'') : Steps E (a + b) l m l'' m'' := by
  obtain ⟨k1, b1, r1⟩ := h1
  obtain ⟨k2, b2, r2⟩ := h2
  refine ⟨k2 + k1, by omega, fun fuel => ?_⟩
  rw [show fuel + (k2 + k1) = (fuel + k2) + k1 by omega, r1, r2]

theorem Steps.mono {E a b l m l' m'} (h : Steps E a l m l' m') (le : a ≤ b) :
    Steps E b l m l' m' := by
  obtain ⟨k, hk, r⟩ := h
  exact ⟨k, hk.trans le, r⟩

/-! ## `Int32` arithmetic -/

/-- The C `Int32` with the natural value `k`. -/
abbrev n32 (k : Nat) : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 k)

/-- The C `Int32` with the value `z`. -/
abbrev i32 (z : Int) : Bits 32 := Bits.ofBitVec (BitVec.ofInt 32 z)

theorem i32_natCast (k : Nat) : i32 (k : Int) = n32 k := by
  unfold i32 n32
  rw [BitVec.ofInt_natCast]

theorem toInt_i32 (z : Int) (h0 : -2147483648 ≤ z) (h1 : z < 2147483648) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem toInt_n32 (k : Nat) (h : k < 2147483648) : (BitVec.ofNat 32 k).toInt = k := by
  rw [← BitVec.ofInt_natCast, toInt_i32] <;> omega

theorem add_i32 (a b : Int) (m : Mem) (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (h : -2147483648 ≤ a + b ∧ a + b < 2147483648) (nsw : Bool) :
    (add nsw false (i32 a) (i32 b)).run m = .ok (i32 (a + b), m) := by
  have e : BitVec.ofInt 32 a + BitVec.ofInt 32 b = BitVec.ofInt 32 (a + b) :=
    (BitVec.ofInt_add ..).symm
  unfold add i32
  simp only [Bits.ofBitVec_mask, and_self, ↓reduceIte, Bits.ofBitVec_val, Bool.false_eq_true,
    false_and]
  have no : ¬ (nsw = true ∧ BitVec.saddOverflow (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = true) := by
    rintro ⟨_, c⟩
    simp only [BitVec.saddOverflow, toInt_i32 a ha.1 ha.2, toInt_i32 b hb.1 hb.2,
      Bool.or_eq_true, decide_eq_true_eq] at c
    omega
  rw [ite_neg no, e]
  rfl

theorem sub_i32 (a b : Int) (m : Mem) (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648)
    (h : -2147483648 ≤ a - b ∧ a - b < 2147483648) (nsw : Bool) :
    (sub nsw false (i32 a) (i32 b)).run m = .ok (i32 (a - b), m) := by
  have e : BitVec.ofInt 32 a - BitVec.ofInt 32 b = BitVec.ofInt 32 (a - b) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, toInt_i32 a ha.1 ha.2, toInt_i32 b hb.1 hb.2,
      toInt_i32 _ h.1 h.2]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have no : ¬ (nsw = true ∧ BitVec.ssubOverflow (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) = true) := by
    rintro ⟨_, c⟩
    simp only [BitVec.ssubOverflow, toInt_i32 a ha.1 ha.2, toInt_i32 b hb.1 hb.2,
      Bool.or_eq_true, decide_eq_true_eq] at c
    omega
  unfold sub i32
  simp only [Bits.ofBitVec_tag, Bits.ofBitVec_mask, and_self, ↓reduceIte, Bits.ofBitVec_val,
    Bool.false_eq_true, false_and, run_bind, run_pure, ok_bind]
  rw [ite_neg no, e]
  rfl

theorem mul_n32 (a b : Nat) (m : Mem) (h : a * b < 2147483648) (ha : a < 2147483648)
    (hb : b < 2147483648) : (mul true false (n32 a) (n32 b)).run m = .ok (n32 (a * b), m) := by
  have no : ¬ (BitVec.smulOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = true) := by
    intro c
    have p : (0 : Int) ≤ (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega)
    have q : (a : Int) * (b : Int) < 2147483648 := by exact_mod_cast h
    simp only [BitVec.smulOverflow, toInt_n32 a ha, toInt_n32 b hb, Bool.or_eq_true,
      decide_eq_true_eq] at c
    omega
  unfold mul n32
  simp only [Bits.ofBitVec_mask, and_self, ↓reduceIte, Bits.ofBitVec_val, Bool.false_eq_true,
    false_and, true_and]
  rw [ite_neg no, ← BitVec.ofNat_mul]
  rfl

theorem add_n32 (a b : Nat) (m : Mem) (h : a + b < 2147483648) (nsw : Bool) :
    (add nsw false (n32 a) (n32 b)).run m = .ok (n32 (a + b), m) := by
  rw [← i32_natCast, ← i32_natCast, add_i32 _ _ _ (by omega) (by omega) (by omega), ← i32_natCast]
  congr 2

/-- `x--` and `x - 1` on a positive `x`. -/
theorem add_neg_one (a : Nat) (m : Mem) (h0 : 0 < a) (h : a < 2147483648) (nsw : Bool) :
    (add nsw false (n32 a) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (n32 (a - 1), m) := by
  rw [← i32_natCast, ← i32_natCast]
  rw [add_i32 _ _ _ (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem sub_n32 (a b : Nat) (m : Mem) (hb : b ≤ a) (h : a < 2147483648) (nsw : Bool) :
    (sub nsw false (n32 a) (n32 b)).run m = .ok (n32 (a - b), m) := by
  rw [← i32_natCast, ← i32_natCast, sub_i32 _ _ _ (by omega) (by omega) (by omega),
    ← i32_natCast]
  congr 3
  omega

theorem lit (k : Nat) : (BitVec.ofNat 32 k : BitVec 32) = BitVec.ofNat 32 k := rfl

theorem slt_i32 (a b : Int) (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648) :
    Bits.slt (i32 a) (i32 b) = Bits.ofBool (decide (a < b)) := by
  unfold i32
  rw [Bits.slt_ofBitVec]
  congr 1
  rw [BitVec.slt, toInt_i32 a ha.1 ha.2, toInt_i32 b hb.1 hb.2]

theorem sle_i32 (a b : Int) (ha : -2147483648 ≤ a ∧ a < 2147483648)
    (hb : -2147483648 ≤ b ∧ b < 2147483648) :
    Bits.sle (i32 a) (i32 b) = Bits.ofBool (decide (a ≤ b)) := by
  unfold i32
  rw [Bits.sle_ofBitVec]
  congr 1
  rw [BitVec.sle, toInt_i32 a ha.1 ha.2, toInt_i32 b hb.1 hb.2]

theorem slt_n32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    Bits.slt (n32 a) (n32 b) = Bits.ofBool (decide (a < b)) := by
  rw [← i32_natCast, ← i32_natCast, slt_i32 _ _ (by omega) (by omega)]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem sle_n32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    Bits.sle (n32 a) (n32 b) = Bits.ofBool (decide (a ≤ b)) := by
  rw [← i32_natCast, ← i32_natCast, sle_i32 _ _ (by omega) (by omega)]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem ult_n32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    Bits.ult (n32 a) (n32 b) = Bits.ofBool (decide (a < b)) := by
  unfold n32
  rw [Bits.ult_ofBitVec]
  congr 1
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem eq_n32 (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    Bits.eq (n32 a) (n32 b) = Bits.ofBool (decide (a = b)) := by
  unfold n32
  rw [Bits.eq_ofBitVec]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- An index from an `Int32`. -/
theorem index_i32 (z : Int) (h0 : -2147483648 ≤ z) (h1 : z < 2147483648) (m : Mem) :
    ((i32 z).signExtend 64).index.run m = .ok (z, m) := by
  unfold i32
  rw [Bits.signExtend_ofBitVec, Bits.run_index,
    BitVec.toInt_signExtend_of_le (by omega), toInt_i32 z h0 h1]

theorem index_n32 (k : Nat) (h : k < 2147483648) (m : Mem) :
    ((n32 k).signExtend 64).index.run m = .ok ((k : Int), m) := by
  rw [← i32_natCast, index_i32 _ (by omega) (by omega)]

/-- An index from a `zext`ed `Int32`. -/
theorem index_zext (k : Nat) (h : k < 4294967296) (m : Mem) :
    ((n32 k).setWidth 64).index.run m = .ok ((k : Int), m) := by
  unfold n32
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-- An index from a `zext`ed byte. -/
theorem index_byte (v : BitVec 8) (m : Mem) :
    ((Bits.ofBitVec v).setWidth 64).index.run m = .ok ((v.toNat : Int), m) := by
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rw [BitVec.toNat_setWidth]
    omega
  · rw [BitVec.toNat_setWidth]
    omega

theorem zext_byte32 (v : BitVec 8) : (Bits.ofBitVec v).setWidth 32 = n32 v.toNat := by
  unfold n32
  rw [Bits.setWidth_ofBitVec]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
