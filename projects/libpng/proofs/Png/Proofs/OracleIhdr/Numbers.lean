import Png.Spec.Header
import Png.Proofs.OracleIhdr.Check

/-!
# Proofs: libpng's tests on machine words are the standard's conditions on numbers

`Png.Proofs.OracleIhdr.Check.TestsPass` is the conjunction of libpng's tests of the header
(`png.c:1969-2110`) on `UInt32` and `UInt8` values, with their `Bool` operators.
`Png.Spec.Header.parse` states the standard's conditions (`png-3.md §11.2.1`) on `Nat`s. This module
connects them:

* `uint32_bytes`: the four bytes of a `UInt32` in network byte order (`png-3.md §7.1`), most
  significant first, are that number for `Png.Spec.Header.uint32`;
* `size_test`: the test of the size of a row (`png.c:1989-2009`) never fires: with `width + 7`
  taken in 32 bits first, the masked value is below `2 ^ 32`, and the limit is about `2 ^ 61`;
* `valid_depth_iff`: the three tests of the bit depth and the colour type (`png.c:2044-2065`) are
  `Png.Spec.Header.validDepth`, Table 12 of `png-3.md §11.2.1`;
* `testsPass_iff`: for the default user limits of 1,000,000 (`png.c:276-277`), all the tests pass
  exactly when the standard's conditions of `Png.Spec.Header.parse` hold and the width and the
  height are within the limits.

## What the proof does

Each `UInt8` and `UInt32` comparison becomes a comparison of `toNat`s (`UInt8.toNat_inj`,
`UInt32.lt_iff_toNat_lt`...), and the rest is linear arithmetic over the numbers, for `omega`. The
colour type has the 256 values of a byte, of which `Png.Spec.Header.validDepth` knows five: the
proof goes by cases on `ct.toNat` being 0 to 6 or above.

## Edge cases

* The width and the height must be below `2 ^ 31`, as `Png.Spec.Header.parse` has it (`png-3.md
  §7.1`), and libpng tests `width > PNG_UINT_31_MAX` (`png.c:1975`) as well as the user limit; the
  user limit, 1,000,000, is the smaller of the two, so it is the one that decides.
* Interlace methods 0 and 1 are valid, `interlace_type >= PNG_INTERLACE_LAST` (`png.c:2067`) is
  `2 ≤ il`.
-/

namespace Png.Proofs.OracleIhdr.Numbers

open Png.Oracle.Chunk Png.Oracle.Ihdr Png.Proofs.OracleIhdr.Check Png.Spec

/-- The four bytes of `w`, most significant first, as `Png.Spec.Header.uint32` reads them
(`png-3.md §7.1`): the number `w`. -/
theorem uint32_bytes (w : UInt32) :
    Header.uint32 (w >>> 24).toUInt8 (w >>> 16).toUInt8 (w >>> 8).toUInt8 w.toUInt8 =
      w.toNat := by
  have h24 : (24 : UInt32).toNat = 24 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h8 : (8 : UInt32).toNat = 8 := rfl
  simp only [Header.uint32, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, h24, h16, h8,
    Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  have := w.toNat_lt
  omega

/-- The test of the size of a row (`png.c:1989-2009`) never fires, whatever the width: `width + 7`
is computed in 32 bits, the mask only clears bits, and `(PNG_SIZE_MAX - 48 - 1) / 8 - 1` is above
`2 ^ 32` for a 64-bit `size_t`. -/
theorem size_test (w : UInt32) :
    ¬ ((w + 7).toUInt64 &&& ~~~(7 : UInt64)) > (((0xffffffffffffffff - 48 - 1) / 8) - 1) := by
  rw [UInt64.not_lt, UInt64.le_iff_toNat_le]
  have h1 : (w + 7).toUInt64.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]
    exact (w + 7).toNat_lt
  have h2 : 2 ^ 32 ≤ (((0xffffffffffffffff - 48 - 1) / 8) - 1 : UInt64).toNat := by decide
  rw [UInt64.toNat_and]
  exact Nat.and_le_left.trans (le_trans h1.le h2)

/-- The three tests of the bit depth and the colour type (`png.c:2044-2065`) pass exactly when the
pair is one of Table 12 of `png-3.md §11.2.1`. -/
theorem valid_depth_iff (ct bd : UInt8) :
    Header.validDepth ct.toNat bd.toNat = true ↔
      (¬ (bd != 1 && bd != 2 && bd != 4 && bd != 8 && bd != 16) = true ∧
      ¬ (ct == 1 || ct == 5 || decide (ct > 6)) = true ∧
      ¬ ((ct == colorTypePalette && decide (bd > 8)) ||
        ((ct == colorTypeRgb || ct == colorTypeGrayAlpha || ct == colorTypeRgbAlpha) &&
          decide (bd < 8))) = true) := by
  have hc := ct.toNat_lt
  have hb := bd.toNat_lt
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq,
    ← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, colorTypePalette, colorTypeRgb, colorTypeGrayAlpha,
    colorTypeRgbAlpha, UInt8.reduceToNat]
  generalize ct.toNat = c at *
  generalize bd.toNat = d at *
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ 7 ≤ c) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · simp [Header.validDepth]
    omega
  · simp [Header.validDepth]
  · simp [Header.validDepth]
    omega
  · simp [Header.validDepth]
    omega
  · simp [Header.validDepth]
    omega
  · simp [Header.validDepth]
  · simp [Header.validDepth]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, c = k + 7 := ⟨c - 7, by omega⟩
    have hv : Header.validDepth (k + 7) d = false := rfl
    rw [hv, Bool.false_eq_true, false_iff]
    omega

/-- With the default user limits of 1,000,000 (`png.c:276-277`), all the tests of `png_check_IHDR`
pass exactly when the width and the height are in `1 .. 2 ^ 31 - 1`, the bit depth and the colour
type go together, the compression and filter methods are 0 and the interlace method is 0 or 1
(the conditions of `Png.Spec.Header.parse`, `png-3.md §11.2.1`), and the width and the height are
at most 1,000,000. -/
theorem testsPass_iff (w h : UInt32) (bd ct il cm fm : UInt8) :
    TestsPass 1000000 1000000 w h bd ct il cm fm ↔
      ((1 ≤ w.toNat ∧ w.toNat < 2 ^ 31 ∧ 1 ≤ h.toNat ∧ h.toNat < 2 ^ 31 ∧
        Header.validDepth ct.toNat bd.toNat = true ∧ cm = 0 ∧ fm = 0 ∧ il ≤ 1) ∧
        w ≤ 1000000 ∧ h ≤ 1000000) := by
  unfold TestsPass
  rw [valid_depth_iff ct bd]
  simp only [size_test w, not_false_eq_true, true_and, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq, decide_eq_true_eq, ne_eq, ← UInt8.toNat_inj, ← UInt32.toNat_inj,
    UInt8.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le,
    ge_iff_le, gt_iff_lt, colorTypePalette, colorTypeRgb, colorTypeGrayAlpha, colorTypeRgbAlpha,
    uint31Max, UInt8.reduceToNat, UInt32.reduceToNat]
  omega

end Png.Proofs.OracleIhdr.Numbers
