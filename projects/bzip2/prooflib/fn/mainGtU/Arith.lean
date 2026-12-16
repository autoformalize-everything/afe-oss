module

public import fn.mainGtU.Model
public import ProofLib.VDec.V2

/-!
# The machine's numbers for `mainGtU` (`blocksort.c:345-469`)

The values the blocks of `Decomp.lean` compute, as the numbers of `Model.lean`:

* places: `w0 + k`, `w9 + m` are 32-bit adds, zero-extended into addresses (`ldrb w8, [x2, w8, uxtw]`)
  or shifted for the 16-bit entries (`ldrh w11, [x3, w11, uxtw #1]`): `zext_ofNat32`,
  `zext_add32`, `trunc_ofNat64`, `shl1_ofNat64`;
* reads: a byte of `block` is `bAt`, an entry of `quadrant` is `qAt` (`byte_at`, `quad_at`);
* compares: `cmp` then `b.ne` (`ofNat32_ne`), and `cset w0, hi` (`cset_hi`), the C's
  `return (c1 > c2)` and `return (s1 > s2)`;
* the end of a round (`blocksort.c:460-466`): `csel` with `lo` and `sub` bring a place back
  (`wrap32`), `sub w8, w8, #8; cmp w8, #7; b.gt` is `k -= 8; while (k >= 0)` with `w8 = k + 8`
  (`kstep32`, `kgt32`), and `(*budget)--` is mod `2 ^ 32` (`budget_dec`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 AtomSep VDec.IR

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.reducePow]
  split <;> omega

theorem zext_ofNat32 (x : Nat) (h : x < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A place `x + k` formed by a 32-bit add (`add w8, w0, #k`), zero-extended (`uxtw`). -/
theorem zext_add32 (x k : Nat) (h : x + k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 x + BitVec.ofNat 32 k) = BitVec.ofNat 64 (x + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem trunc_ofNat64 (i : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The byte offset of `quadrant[i]` (`lsl #1`). -/
theorem shl1_ofNat64 (i : Nat) :
    BitVec.ofNat 64 i <<< 1 = BitVec.ofNat 64 (2 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem bAt_lt (B : List (BitVec 8)) (i : Nat) : bAt B i < 256 := by
  unfold bAt; exact (B.getD i 0).isLt

theorem qAt_lt (Q : List (BitVec 16)) (i : Nat) : qAt Q i < 65536 := by
  unfold qAt; exact (Q.getD i 0).isLt

/-- What `ldrb` reads at `block + i` (the byte `iFocusRo` takes out of `B`): `block[i]`. -/
theorem byte_at (B : List (BitVec 8)) (i : Nat) (h : i < B.length) :
    BitVec.zeroExtend 32 ((List.take 1 (List.drop i B)).headD 0#8) = BitVec.ofNat 32 (bAt B i) := by
  rw [take1_drop B i h, bAt_eq B i h]
  apply BitVec.eq_of_toNat_eq
  simp only [List.headD_cons, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- What `ldrh` reads at `quadrant + 2 i`: `quadrant[i]`. -/
theorem quad_at (Q : List (BitVec 16)) (i : Nat) (h : i < Q.length) :
    BitVec.zeroExtend 32 Q[i] = BitVec.ofNat 32 (qAt Q i) := by
  rw [qAt_eq Q i h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `cmp` then `b.ne` on two numbers below `2 ^ 32`. -/
theorem ofNat32_ne (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    ConditionHolds CondCode.NE (subPState (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) =
      decide (x ≠ y) := by
  rw [conditionHolds_NE_subPState]
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [h, this]

/-- `cset w0, hi` (`csinc w0, wzr, wzr, ls`) after `cmp x, y`: whether `x > y`, as the C `Bool`. -/
theorem cset_hi (x y : BitVec 32) :
    BitVec.zeroExtend 64 (if ConditionHolds CondCode.LS (subPState x y) = true then 0#32
      else 0#32 + 1#32) = boolRet (decide (y.toNat < x.toNat)) := by
  rw [conditionHolds_LS_subPState]
  by_cases hxy : y.toNat < x.toNat
  · have : ¬ (x ≤ y) := by rw [BitVec.le_def]; omega
    simp [this, hxy, boolRet]
  · have : (x ≤ y) := by rw [BitVec.le_def]; omega
    simp [this, hxy, boolRet]

/-- `add w9, w9, #8; cmp w9, w4; csel w12, wzr, w4, lo; sub w9, w9, w12`:
`i1 += 8` (`blocksort.c:458`, with the seven of the round before it) and
`if (i1 >= nblock) i1 -= nblock;` (`blocksort.c:460`). -/
theorem wrap32 (n i : Nat) (hn : n < 2 ^ 32) (hi : i + 8 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i + 8#32 -
      if ConditionHolds CondCode.CC (subPState (BitVec.ofNat 32 i + 8#32) (BitVec.ofNat 32 n)) = true
      then 0#32 else BitVec.ofNat 32 n) = BitVec.ofNat 64 (wrap n (i + 8)) := by
  rw [conditionHolds_CC_subPState]
  have h8 : BitVec.ofNat 32 i + 8#32 = BitVec.ofNat 32 (i + 8) := by rw [BitVec.ofNat_add]
  rw [h8]
  unfold wrap
  apply BitVec.eq_of_toNat_eq
  by_cases hlt : i + 8 < n
  · have hb : BitVec.ofNat 32 (i + 8) < BitVec.ofNat 32 n := by
      rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
    simp only [hb, decide_true, ite_true, show ¬ (n ≤ i + 8) by omega, ite_false,
      BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have hb : ¬ (BitVec.ofNat 32 (i + 8) < BitVec.ofNat 32 n) := by
      rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega
    simp only [hb, decide_false, Bool.false_eq_true, ite_false, show n ≤ i + 8 by omega, ite_true,
      BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- `sub w8, w8, #8` (`k -= 8`, `blocksort.c:463`, with `w8 = k + 8`). -/
theorem kstep32 (n r : Nat) (hr : n % 8 + 8 * (r + 1) < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (n % 8 + 8 * (r + 1)) - 8#32) =
      BitVec.ofNat 64 (n % 8 + 8 * r) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `cmp w8, #7; b.gt` after `sub w8, w8, #8` (`while (k >= 0)`, `blocksort.c:466`): with
`k = n % 8 + 8 r` there is another round exactly when `r > 0`. -/
theorem kgt32 (n r : Nat) (hr : n % 8 + 8 * r < 2 ^ 31) :
    ConditionHolds CondCode.GT
      (subPState (BitVec.ofNat 32 (n % 8 + 8 * (r + 1)) - 8#32) 7#32) = decide (0 < r) := by
  rw [conditionHolds_GT_subPState]
  have h : BitVec.ofNat 32 (n % 8 + 8 * (r + 1)) - 8#32 = BitVec.ofNat 32 (n % 8 + 8 * r) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [h, BitVec.slt, toInt_ofNat32 7 (by omega), toInt_ofNat32 _ hr]
  by_cases h0 : 0 < r
  · simp only [h0, decide_true]; simp only [decide_eq_true_eq]; omega
  · simp only [h0, decide_false]; simp only [decide_eq_false_iff_not]; omega

/-- `sub w11, w11, #1` (`(*budget)--`, `blocksort.c:464`), mod `2 ^ 32`. -/
theorem budget_dec (bud : Int) : BitVec.ofInt 32 bud - 1#32 = BitVec.ofInt 32 (bud - 1) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.sub_eq_add_neg]
  rfl

end Bzip2ProofLib.Fn.mainGtU

end
