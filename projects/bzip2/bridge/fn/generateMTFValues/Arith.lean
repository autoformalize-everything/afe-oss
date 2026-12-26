import fn.generateMTFValues.Mem

/-!
# `BitVec` facts for `generateMTFValues`, as `Nat` facts

Every `i32` the function computes is `BitVec.ofNat 32 v` for a `v < 2 ^ 31`: the comparisons,
increments, decrements and halvings of `compress.c:151-230`, stated once here.
Several are copies of `fn/makeMaps_e/Proof.lean`'s (`toInt_ofNat32`, `slt_ofNat32`,
`toInt_signExtend_ofNat32`, `saddOverflow_one`, `ofNat_add_one32`, `setWidth_ofNat32`).
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem saddOverflow_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.saddOverflow, h1, toInt_ofNat32 v (by omega), toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem nov_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    ¬ BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = true := by
  rw [saddOverflow_one v h]; simp

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem setWidth_ofNat32 (j : Nat) : (BitVec.ofNat 32 j).setWidth 8 = BitVec.ofNat 8 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd j (by decide)

theorem setWidth16_ofNat32 (j : Nat) : (BitVec.ofNat 32 j).setWidth 16 = BitVec.ofNat 16 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd j (by decide)

/-- `zPend--` (`compress.c:173`, `compress.c:213`): `add nsw z, -1`. -/
theorem saddOverflow_m1 (z : Nat) (h : 0 < z) (h2 : z < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 z) (BitVec.ofInt 32 (-1)) = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32 z h2]
  simp
  omega

theorem add_m1 (z : Nat) (h : 0 < z) (h2 : z < 2 ^ 31) :
    BitVec.ofNat 32 z + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (z - 1) := by
  bv_omega

/-- `zPend & 1` (`compress.c:176`). -/
theorem and1_ne (v : Nat) (h2 : v < 2 ^ 31) :
    (BitVec.ofNat 32 v &&& 1 != 0) = decide (v % 2 = 1) := by
  have e : (BitVec.ofNat 32 v &&& 1).toNat = v % 2 := by
    rw [BitVec.toNat_and]
    simp [Nat.and_one_is_mod]
  by_cases hv : v % 2 = 1
  · simp only [hv, decide_true, bne_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [e] at this
    simp at this; omega
  · simp only [hv, decide_false, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [e]; simp; omega

theorem two32 : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl

/-- `zPend - 2` (`compress.c:186`): `sub nsw`, from `zPend ≥ 2`. -/
theorem ssubOverflow_two (v : Nat) (h : 2 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofNat 32 v) (BitVec.ofNat 32 2) = false := by
  rw [BitVec.ssubOverflow, toInt_ofNat32 v h2, toInt_ofNat32 2 (by omega)]
  simp
  omega

theorem sub_two (v : Nat) (h : 2 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.ofNat 32 v - BitVec.ofNat 32 2 = BitVec.ofNat 32 (v - 2) := by
  bv_omega

/-- `/ 2` (`compress.c:186`): `sdiv` of a nonnegative `i32`. -/
theorem sdiv_two (w : Nat) (h2 : w < 2 ^ 31) :
    (BitVec.ofNat 32 w).sdiv (BitVec.ofNat 32 2) = BitVec.ofNat 32 (w / 2) := by
  have : (BitVec.ofNat 32 w).msb = false := by
    rw [BitVec.msb_eq_decide]; simp; omega
  have h2' : (BitVec.ofNat 32 2).msb = false := by decide
  simp only [BitVec.sdiv, this, h2']
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv]
  omega

theorem two_ne_zero32 : BitVec.ofNat 32 2 ≠ 0 := by decide

theorem not_intMin (w : Nat) (h2 : w < 2 ^ 31) :
    ¬ (BitVec.ofNat 32 w = BitVec.intMin 32 ∧ BitVec.ofNat 32 2 = -1) := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- `ptr[i] - 1` (`compress.c:166`): `sub` without flags. -/
theorem sub_one (v : Nat) (h : 1 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.ofNat 32 v - 1 = BitVec.ofNat 32 (v - 1) := by
  bv_omega

theorem one32 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl

/-- `j < 0` for `j = ptr[i] - 1` with `ptr[i] = 0`, then `j += nblock`. -/
theorem neg1_slt : BitVec.slt (BitVec.ofNat 32 0 - 1) (BitVec.ofNat 32 0) = true := by decide

theorem neg1_add (n : Nat) (h : 1 ≤ n) (h2 : n < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 0 - 1) (BitVec.ofNat 32 n) = false ∧
      (BitVec.ofNat 32 0 - 1) + BitVec.ofNat 32 n = BitVec.ofNat 32 (n - 1) := by
  constructor
  · rw [BitVec.saddOverflow, toInt_ofNat32 n h2]
    simp
    omega
  · bv_omega

/-- The byte comparisons of `compress.c:169` and `compress.c:198`, on values below 256. -/
theorem eq8 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    ((BitVec.ofNat 8 a).setWidth 32 == (BitVec.ofNat 8 b).setWidth 32) = decide (a = b) := by
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]; bv_omega

theorem ne8 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    ((BitVec.ofNat 8 a).setWidth 32 != (BitVec.ofNat 8 b).setWidth 32) = !decide (a = b) := by
  rw [bne, eq8 a b ha hb]

theorem toBitVec_u8 (x : UInt8) : x.toBitVec = BitVec.ofNat 8 x.toNat := by simp

/-- A byte, zero-extended, as a `getelementptr` index (`compress.c:167`). -/
theorem toInt_setWidth8 (v : Nat) (h : v < 256) : ((BitVec.ofNat 8 v).setWidth 64).toInt = v := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

theorem toInt_setWidth8' (x : BitVec 8) : (x.setWidth 64).toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; simp; omega

/-- `ryy_j - &(yy[0])` (`compress.c:204`), the difference of the two addresses. -/
theorem ptrdiff (a t : Nat) (h : a + t < 2 ^ 64) :
    (BitVec.ofNat 64 (a + t) - BitVec.ofNat 64 (a + 0)).setWidth 32 = BitVec.ofNat 32 t := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

end Bzip2.Bridge.Fn.generateMTFValues
