import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Huffman proofs: the weight words of `makeCodeLengths`

`BZ2_hbMakeCodeLengths` keeps a count in the upper 24 bits of a node's weight and a height in the
low byte (`huffman.c:25-27`), so that the heap, which orders by the whole word, prefers the
shallower of two equal counts. Merging two nodes adds the counts and takes one more than the
greater height (`ADDWEIGHTS`, `huffman.c:29-31`). This module is the arithmetic of that:

* `addWeights_eq`: for words below `2 ^ 32` and a height that fits in the byte, the masks and
  the `|||` of `ADDWEIGHTS` are `256 * (count sum) + (1 + greater height)`;
* `height_le_15`, `growth_merge`: a node whose count is at least `(3 / 2) ^ height` has height
  at most 15 when the count is at most 516 (the counts of 258 leaves of weight 1 or 2), and the
  merge of two nodes with counts within a factor of 2 keeps that growth.
-/

namespace Bzip2.Proofs.Huffman.Weights

/-- `w &&& 0xffffff00` keeps the upper 24 bits of a 32-bit word. -/
theorem and_mask_hi (w : Nat) (hw : w < 2 ^ 32) : w &&& 0xffffff00 = 256 * (w / 256) := by
  have h : w &&& 0xffffff00 = 256 * (w >>> 8) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hc : (0xffffff00 : Nat) = (2 ^ 24 - 1) <<< 8 := by decide
    have h256 : 256 * (w >>> 8) = (w >>> 8) <<< 8 := by
      rw [Nat.shiftLeft_eq]; ring
    rw [Nat.testBit_and, h256, Nat.testBit_shiftLeft, hc, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases h1 : i < 8
    · have : ¬ (i ≥ 8) := by omega
      simp only [this, decide_false, Bool.false_and, Bool.and_false]
    · have e : 8 + (i - 8) = i := by omega
      rw [e]
      by_cases h2 : i < 32
      · have h3 : i - 8 < 24 := by omega
        simp only [ge_iff_le, show 8 ≤ i by omega, decide_true, h3, Bool.and_self, Bool.and_true,
          Bool.true_and]
      · have h3 : ¬ (i - 8 < 24) := by omega
        have hb : w.testBit i = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hb, Bool.false_and, Bool.and_false]
  rw [h, Nat.shiftRight_eq_div_pow]

/-- `w &&& 0xff` is the low byte. -/
theorem and_mask_lo (w : Nat) : w &&& 0xff = w % 256 := by
  have : (0xff : Nat) = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- The weight `ADDWEIGHTS` gives (`huffman.c:29-31`) the sum of the counts shifted by 8 and one
more than the greater height in the low byte. -/
theorem addWeights_eq (w1 w2 : Nat) (hw1 : w1 < 2 ^ 32) (hw2 : w2 < 2 ^ 32)
    (hh : 1 + max (w1 % 256) (w2 % 256) < 256) :
    (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff))) =
      256 * (w1 / 256 + w2 / 256) + (1 + max (w1 % 256) (w2 % 256)) := by
  rw [and_mask_hi w1 hw1, and_mask_hi w2 hw2, and_mask_lo, and_mask_lo]
  have e : 256 * (w1 / 256) + 256 * (w2 / 256) = (w1 / 256 + w2 / 256) <<< 8 := by
    rw [Nat.shiftLeft_eq]; ring
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hh), Nat.shiftLeft_eq]
  ring

/-- Past 15 steps `(3 / 2) ^ h` is beyond `516`. -/
theorem pow_516_lt (k : Nat) (hk : 16 ≤ k) : 2 ^ k * 516 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have e2 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
    have hp := Nat.two_pow_pos k
    rw [e1, e2]
    linarith

/-- A node of height `h` and count `W` below `3 ^ h ≤ 2 ^ h * W` has a bounded height. -/
theorem height_le_15 (h W : Nat) (hg : 3 ^ h ≤ 2 ^ h * W) (hW : W ≤ 516) : h ≤ 15 := by
  by_contra hlt
  have h1 := pow_516_lt h (by omega)
  have h2 : 2 ^ h * W ≤ 2 ^ h * 516 := Nat.mul_le_mul_left _ hW
  have hp := Nat.two_pow_pos h
  linarith

/-- The growth inequality survives a merge of two roots whose counts are within a factor of 2. -/
theorem growth_merge (Ha Hb Wa Wb : Nat) (ha : 3 ^ Ha ≤ 2 ^ Ha * Wa) (hb : 3 ^ Hb ≤ 2 ^ Hb * Wb)
    (hab : Wa ≤ 2 * Wb) (hba : Wb ≤ 2 * Wa) :
    3 ^ (1 + max Ha Hb) ≤ 2 ^ (1 + max Ha Hb) * (Wa + Wb) := by
  rcases le_total Hb Ha with h | h
  · rw [max_eq_left h, pow_add, pow_add, pow_one, pow_one]
    have hp := Nat.two_pow_pos Ha
    have : 2 ^ Ha * Wa ≤ 2 ^ Ha * (2 * Wb) := Nat.mul_le_mul_left _ hab
    nlinarith
  · rw [max_eq_right h, pow_add, pow_add, pow_one, pow_one]
    have hp := Nat.two_pow_pos Hb
    have : 2 ^ Hb * Wb ≤ 2 ^ Hb * (2 * Wa) := Nat.mul_le_mul_left _ hba
    nlinarith

end Bzip2.Proofs.Huffman.Weights
