module

public import ProofLib
import ProofLib.VDec.High.Norm

/-!
# Machine-word facts used by the proof of `BZ2_hbCreateDecodeTables`

* signed 32-bit comparisons of small non-negative values (`slt_ofNat32`, `sle_ofNat32`, from
  round 0's `fn/BZ2_hbAssignCodes/Proof.lean`);
* `sxtw` and `sbfiz x, w, #2, #32` of a non-negative `Int32` (`sxtw_ofNat`, `sbfiz2_ofNat`):
  clang's sign extensions of `minLen` and `maxLen` (`huffman.c:193`, `198`);
* the halves of a 64-bit load of two words (`trunc_append`, `trunc_append_shift`);
* the `Int32` arithmetic of `huffman.c:194-195` and `199` mod `2 ^ 32` (`ofInt_*`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64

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

theorem ofNat32_inj (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem ofNat64_inj (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem ofNat64_succ_sub_one (r : Nat) : BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem ofNat32_succ_sub_one (r : Nat) : BitVec.ofNat 32 (r + 1) - 1#32 = BitVec.ofNat 32 r := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem setWidth_zeroExtend (v : BitVec 32) : (BitVec.zeroExtend 64 v).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
  omega

/-- `sxtw` of a non-negative `Int32`. -/
theorem sxtw_ofNat (a : BitVec 64) (n : Nat) (ha : a.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) : evalBitfield .W64 .SBFM 0#64 a 0 31 = BitVec.ofNat 64 n := by
  rw [VDec.High.evalBitfield_w64_sbfm_sxtw, BitVec.truncate_eq_setWidth, ha,
    BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega

/-- `sbfiz x, w, #2, #32` (sign-extend, times 4) of a non-negative `Int32`. -/
theorem sbfiz2_ofNat (a : BitVec 64) (n : Nat) (ha : a.setWidth 32 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 31) : evalBitfield .W64 .SBFM 0#64 a 62 31 = BitVec.ofNat 64 (4 * n) := by
  have hbit : a.getLsbD 31 = false := by
    have h := congrArg (fun x : BitVec 32 => x.getLsbD 31) ha
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat] at h
    simp only [show (31 : Nat) < 32 from by omega, decide_true, Bool.true_and] at h
    rw [h]
    exact Nat.testBit_lt_two_pow hn
  simp only [evalBitfield, hbit]
  simp (config := { decide := true }) only [↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  have hm : Nat.shiftLeft 1 (31 % 64 + 1) - 1 = 2 ^ 32 - 1 := by decide
  have hs : 64 - 62 % 64 = 2 := by decide
  rw [hm, hs]
  have hn' : a.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat ha
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, hn',
    Nat.shiftLeft_eq]
  omega

/-- The low word of a 64-bit load of two words. -/
theorem trunc_append (y x : BitVec 32) : BitVec.truncate 32 (y ++ x) = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_append_eq_right]

/-- The high word of a 64-bit load of two words. -/
theorem trunc_append_shift (y x : BitVec 32) : BitVec.truncate 32 ((y ++ x) >>> 32) = y := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_left]

theorem ofInt_sub (x y : Int) :
    BitVec.ofInt 32 (x - y) = BitVec.ofInt 32 x - BitVec.ofInt 32 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- `huffman.c:199` mod `2 ^ 32`, as clang computes it (`lsl`, `sub`, `add #2`). -/
theorem ofInt_baseStep (x y : Int) :
    BitVec.ofInt 32 x <<< 1 - BitVec.ofInt 32 y + 2#32 = BitVec.ofInt 32 ((x + 1) * 2 - y) := by
  rw [ofInt_sub, BitVec.ofInt_mul, BitVec.ofInt_add]
  have h1 : BitVec.ofInt 32 1 = 1#32 := rfl
  have h2 : BitVec.ofInt 32 2 = 2#32 := rfl
  rw [h1, h2]
  generalize BitVec.ofInt 32 x = X
  generalize BitVec.ofInt 32 y = Y
  bv_omega

/-- `0xfffffffffffffffc` is `-4` (`ldp ..., [x9, #-4]`). -/
theorem ofNat64_neg4 : BitVec.ofNat 64 18446744073709551612 = -(4#64) := by decide

/-- A pointer one `Int32` back, in the form `wp_step` leaves `x9 + (-4)` in. Stated without
`toNat` (`omega` on the 64-bit literal does not terminate in reasonable memory). -/
theorem addr_back4 (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (4 * (i + 1) + 18446744073709551612) = a + BitVec.ofNat 64 (4 * i) := by
  rw [BitVec.ofNat_add, ofNat64_neg4, ← BitVec.sub_eq_add_neg,
    show 4 * (i + 1) = 4 * i + 4 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- `huffman.c:194-195` mod `2 ^ 32`: the word stored to `limit[i]`. -/
theorem ofInt_limitStore (v x y : Int) :
    BitVec.ofInt 32 y - BitVec.ofInt 32 x + BitVec.ofInt 32 v - 1#32 =
      BitVec.ofInt 32 (v + (y - x) - 1) := by
  rw [ofInt_sub, BitVec.ofInt_add, ofInt_sub]
  have h1 : BitVec.ofInt 32 1 = 1#32 := rfl
  rw [h1]
  generalize BitVec.ofInt 32 x = X
  generalize BitVec.ofInt 32 y = Y
  generalize BitVec.ofInt 32 v = V
  bv_omega

/-- `huffman.c:194, 196` mod `2 ^ 32`: `vec` after `vec <<= 1`. -/
theorem ofInt_limitVec (v x y : Int) :
    (BitVec.ofInt 32 y - BitVec.ofInt 32 x + BitVec.ofInt 32 v) <<< 1 =
      BitVec.ofInt 32 ((v + (y - x)) * 2) := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_add, ofInt_sub]
  have h2 : BitVec.ofInt 32 2 = 2#32 := rfl
  rw [h2]
  generalize BitVec.ofInt 32 x = X
  generalize BitVec.ofInt 32 y = Y
  generalize BitVec.ofInt 32 v = V
  bv_omega

/-- Zero-extending a small `Int32` count (`mov w8, w6`, `mov w9, w6`). -/
theorem zext_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
