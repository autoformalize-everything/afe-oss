import Png.Oracle.Rows
import Png.Spec.Adam7
import Png.Proofs.OracleAdam7.Passes

/-!
# Proofs: the oracle's pass arithmetic is the spec's `passWidth` and `passHeight`

libpng finds the width and the height of a pass with `unsigned int` arithmetic on four tables of
bytes (`pngrutil.c:29-35`): `(width + inc - 1 - start) / inc` for `iwidth` and
`(height + yinc - 1 - ystart) / yinc` for `num_rows` (`pngrutil.c:4426-4435`,
`pngpread.c:865-868`, `pngpread.c:873-876`). The oracle's `readStartRow` and `readPushFinishRow`
do the same on `UInt32`s read from the oracle's tables (`Png.Oracle.Interlace.passStart` and the
others). The spec's `Png.Spec.Adam7.passWidth` and `passHeight` do it on `Nat`s, from
`Png.Spec.Adam7.passParams` (`png-3.md §8.1`).

* `uint32_formula`: for an image smaller than `2 ^ 31`, the `UInt32` computation does not wrap
  around and is the `Nat` one. This is where `visited_eq_spec` needs `w < 2 ^ 31` and `h < 2 ^ 31`.
* `tables`, `tables_bounds`: the oracle's four tables are the spec's `passParams` (checked
  for the seven passes), and the steps are 1 to 8 and the starts are less than the steps.
* `iwidth_toNat`, `numRows_toNat`: the oracle's `iwidth` and `num_rows` of pass `q` (0 to 6) are
  `passWidth w q` and `passHeight h q`.
* `nonempty_iff`: the loop condition of libpng, `iwidth == 0 || num_rows == 0`
  (`pngpread.c:878`), is the spec's `Skipped w h q`: the loop goes on exactly then.
-/

namespace Png.Proofs.OracleAdam7.Tables

open Png.Oracle.State Png.Oracle.Rows Png.Oracle.Interlace
open Png.Spec.Adam7 (passWidth passHeight passParams)
open Png.Proofs.OracleAdam7.Passes (Skipped)

/-- `(w + a - 1 - b) / a` on `UInt32`s, for an image of less than `2 ^ 31` and a step `a` from 1 to
8 greater than the start `b`, is the same on `Nat`s: nothing wraps around. -/
theorem uint32_formula (w a b : Nat) (hw : w < 2 ^ 31) (ha : 1 ≤ a) (ha8 : a ≤ 8) (hb : b < a) :
    ((w.toUInt32 + a.toUInt32 - 1 - b.toUInt32) / a.toUInt32).toNat = (w + a - 1 - b) / a := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h2 : (w.toUInt32 + a.toUInt32 - 1 - b.toUInt32).toNat = w + a - 1 - b := by
    simp only [UInt32.toNat_sub, UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']
    omega
  rw [UInt32.toNat_div, h2]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]

/-- The oracle's tables `passStart`, `passYStart`, `passInc` and `passYInc` hold the spec's
`passParams` (`pngrutil.c:29-35`, `png-3.md §8.1`). -/
theorem tables (q : Nat) (hq : q < 7) :
    (passStart.getD q 0).toNat = (passParams q).1 ∧
    (passYStart.getD q 0).toNat = (passParams q).2.1 ∧
    (passInc.getD q 1).toNat = (passParams q).2.2.1 ∧
    (passYInc.getD q 1).toNat = (passParams q).2.2.2 := by
  revert q
  decide

/-- The steps of `passParams` are from 1 to 8 and the starts are less than the steps. -/
theorem tables_bounds (q : Nat) (hq : q < 7) :
    1 ≤ (passParams q).2.2.1 ∧ (passParams q).2.2.1 ≤ 8 ∧
      (passParams q).1 < (passParams q).2.2.1 ∧
    1 ≤ (passParams q).2.2.2 ∧ (passParams q).2.2.2 ≤ 8 ∧
      (passParams q).2.1 < (passParams q).2.2.2 := by
  revert q
  decide

/-- A byte widened to a `UInt32` is the widening of its value. -/
theorem toUInt32_getD (a : UInt8) (n : Nat) (h : a.toNat = n) : a.toUInt32 = n.toUInt32 := by
  rw [← UInt32.ofNat_uInt8ToNat, h]

/-- The oracle's `iwidth` of pass `q` (0 to 6): the spec's `passWidth`. -/
theorem iwidth_toNat (w : Nat) (q : UInt8) (hw : w < 2 ^ 31) (hq : q.toNat < 7) :
    ((w.toUInt32 + passIncAt q - 1 - (passStart.getD q.toNat 0).toUInt32) / passIncAt q).toNat =
      passWidth w q.toNat := by
  obtain ⟨h1, -, h3, -⟩ := tables q.toNat hq
  obtain ⟨b1, b2, b3, -, -, -⟩ := tables_bounds q.toNat hq
  rw [passIncAt, toUInt32_getD _ _ h3, toUInt32_getD _ _ h1, uint32_formula w _ _ hw b1 b2 b3]
  simp only [passWidth, hq, ite_true]

/-- The oracle's `num_rows` of pass `q` (0 to 6), without `PNG_INTERLACE`: the spec's
`passHeight`. -/
theorem numRows_toNat (h : Nat) (q : UInt8) (hh : h < 2 ^ 31) (hq : q.toNat < 7) :
    ((h.toUInt32 + (passYInc.getD q.toNat 1).toUInt32 - 1 -
        (passYStart.getD q.toNat 0).toUInt32) / (passYInc.getD q.toNat 1).toUInt32).toNat =
      passHeight h q.toNat := by
  obtain ⟨-, h2, -, h4⟩ := tables q.toNat hq
  obtain ⟨-, -, -, b4, b5, b6⟩ := tables_bounds q.toNat hq
  rw [toUInt32_getD _ _ h4, toUInt32_getD _ _ h2, uint32_formula h _ _ hh b4 b5 b6]
  simp only [passHeight, hq, ite_true]

/-- libpng's loop ends when not `iwidth == 0 || num_rows == 0` (`pngpread.c:878`): that is, when
the pass is not the spec's `Skipped`. -/
theorem nonempty_iff (w h : Nat) (x : UInt8) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31)
    (hq : x.toNat < 7) :
    (¬ ((w.toUInt32 + passIncAt x - 1 - (passStart.getD x.toNat 0).toUInt32) / passIncAt x) = 0 ∧
      ¬ ((h.toUInt32 + (passYInc.getD x.toNat 1).toUInt32 - 1 -
          (passYStart.getD x.toNat 0).toUInt32) / (passYInc.getD x.toNat 1).toUInt32) = 0) ↔
      ¬ Skipped w h x.toNat := by
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj, iwidth_toNat w x hw hq, numRows_toNat h x hh hq]
  simp only [Skipped, UInt32.toNat_zero, not_or]

end Png.Proofs.OracleAdam7.Tables
