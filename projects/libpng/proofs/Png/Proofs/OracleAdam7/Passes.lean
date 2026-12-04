import Png.Spec.Adam7

/-!
# Proofs: the rows of the non-empty Adam7 passes, as a list

What `Png.Proofs.OracleAdam7.visited_eq_spec` says libpng visits, as a list of `(pass, row)`
pairs, and the facts about that list that the proof uses. Nothing here is about the oracle: it is
the spec's `Png.Spec.Adam7.passWidth` and `passHeight` (`png-3.md §8.1`), which number the passes
0 to 6 as libpng does.

* `Skipped w h p`: pass `p` of a `w` x `h` image is empty, so that it has no scanline and no
  filter type byte (`png-3.md §8.1`, `png-3.md §9.1`): it has no column or no row.
* `rowsOf w h p`: the rows of pass `p`, each as `(p, r)` for `r` from 0, none if the pass is
  skipped; `rowsFrom w h p`: those of the passes `p` to 6, in order. `rowsFrom w h 0` is the list
  of `visited_eq_spec`.
* `rowsFrom_of_lt`, `rowsFrom_seven`: the list is the rows of pass `p`, then the list from the
  next pass, and empty after pass 6. `rowsFrom_skip`: it does not change across passes that are
  skipped, which is how libpng's search for the next pass (`pngpread.c:851-878`) lands on the
  next pass that is not.
* `rowsAfter w h p r`: the rows from row `r` of pass `p` on (`rowsAfter_cons`, `rowsAfter_last`,
  `rowsAfter_zero`), which is the list that the reader still has to deliver when it is in row `r`
  of pass `p`.
* `length_rowsFrom_zero_le`: an image of `h` rows has at most `2 * h + 7` rows in its passes.

An image of `w` columns and `h` rows (`0 < w`, `0 < h`) always has pixel `(0, 0)` in pass 0, so
that pass is never skipped (`not_skipped_zero`).
-/

namespace Png.Proofs.OracleAdam7.Passes

open Png.Spec.Adam7 (passWidth passHeight)

/-- Pass `p` of an image `w` pixels wide and `h` rows high is empty: it has no column or no row
(`png-3.md §8.1`). -/
def Skipped (w h p : Nat) : Prop := passWidth w p = 0 ∨ passHeight h p = 0

/-- `Skipped` is decidable, so that `simp` can rewrite the condition of an `if` to it. -/
instance (w h p : Nat) : Decidable (Skipped w h p) :=
  inferInstanceAs (Decidable (passWidth w p = 0 ∨ passHeight h p = 0))

/-- The rows of pass `p` as `(pass, row)` pairs, rows numbered from 0; none for a skipped
pass. -/
def rowsOf (w h p : Nat) : List (Nat × Nat) :=
  if passWidth w p = 0 ∨ passHeight h p = 0 then []
  else (List.range (passHeight h p)).map fun r => (p, r)

/-- The rows of the passes `p` to 6, pass by pass. -/
def rowsFrom (w h p : Nat) : List (Nat × Nat) :=
  (List.range' p (7 - p)).flatMap (rowsOf w h)

/-- The rows from row `r` of pass `p` on: the rest of the pass, `(p, r)` to
`(p, passHeight h p - 1)`, then the rows of the passes after it. -/
def rowsAfter (w h p r : Nat) : List (Nat × Nat) :=
  (List.range' r (passHeight h p - r)).map (fun i => (p, i)) ++ rowsFrom w h (p + 1)

/-- A pass that is not skipped has the rows `(p, 0)` to `(p, passHeight h p - 1)`. -/
theorem rowsOf_of_not_skipped {w h p : Nat} (hp : ¬ Skipped w h p) :
    rowsOf w h p = (List.range (passHeight h p)).map fun r => (p, r) := by
  simp only [rowsOf, Skipped] at hp ⊢
  simp [hp]

/-- A skipped pass has no rows. -/
theorem rowsOf_of_skipped {w h p : Nat} (hp : Skipped w h p) : rowsOf w h p = [] := by
  simp only [rowsOf, Skipped] at hp ⊢
  simp [hp]

/-- The list of `visited_eq_spec`: the rows of the passes 0 to 6. -/
theorem rowsFrom_zero (w h : Nat) : rowsFrom w h 0 = (List.range 7).flatMap (rowsOf w h) := by
  simp [rowsFrom, List.range_eq_range']

/-- After pass 6 there is no pass. -/
theorem rowsFrom_seven (w h : Nat) : rowsFrom w h 7 = [] := by
  simp [rowsFrom]

/-- The rows from pass `p` (at most 6) are those of pass `p`, then those from the next pass. -/
theorem rowsFrom_of_lt {w h p : Nat} (hp : p < 7) :
    rowsFrom w h p = rowsOf w h p ++ rowsFrom w h (p + 1) := by
  have : 7 - p = (7 - (p + 1)) + 1 := by omega
  simp [rowsFrom, this, List.range'_succ]

/-- Passes that are skipped add no rows: the rows from pass `p + 1` are those from the pass `q`
(at most 7) when every pass from `p + 1` up to `q - 1` is skipped. -/
theorem rowsFrom_skip {w h : Nat} :
    ∀ (n p : Nat), p + 1 + n ≤ 7 → (∀ j, p < j → j < p + 1 + n → Skipped w h j) →
      rowsFrom w h (p + 1) = rowsFrom w h (p + 1 + n)
  | 0, _, _, _ => rfl
  | n + 1, p, hn, hs => by
    have h1 : Skipped w h (p + 1) := hs (p + 1) (by omega) (by omega)
    rw [rowsFrom_of_lt (by omega : p + 1 < 7), rowsOf_of_skipped h1, List.nil_append]
    rw [rowsFrom_skip n (p + 1) (by omega) (fun j hj1 hj2 => hs j (by omega) (by omega))]
    have : p + 1 + 1 + n = p + 1 + (n + 1) := by omega
    rw [this]

/-- Passes that are skipped add no rows, in the form of `rowsFrom_skip`: the passes between `p` and
`q` are skipped, so that the rows from `p + 1` are those from `q` (at most 7). -/
theorem rowsFrom_next {w h p q : Nat} (hpq : p < q) (hq : q ≤ 7)
    (hs : ∀ j, p < j → j < q → Skipped w h j) : rowsFrom w h (p + 1) = rowsFrom w h q := by
  have := rowsFrom_skip (w := w) (h := h) (q - (p + 1)) p (by omega)
    (fun j hj1 hj2 => hs j hj1 (by omega))
  rwa [show p + 1 + (q - (p + 1)) = q by omega] at this

/-- Row `r` of a pass with a row `r` is first on the list from it. -/
theorem rowsAfter_cons {w h p r : Nat} (hr : r < passHeight h p) :
    rowsAfter w h p r = (p, r) :: rowsAfter w h p (r + 1) := by
  have : passHeight h p - r = (passHeight h p - (r + 1)) + 1 := by omega
  simp [rowsAfter, this, List.range'_succ]

/-- The last row of a pass is followed by the rows of the next passes. -/
theorem rowsAfter_last {w h p r : Nat} (hr : r + 1 = passHeight h p) :
    rowsAfter w h p r = (p, r) :: rowsFrom w h (p + 1) := by
  have : passHeight h p - r = 1 := by omega
  simp [rowsAfter, this]

/-- The rows from the first row of a pass (at most 6) that is not skipped are the rows from the
pass. -/
theorem rowsAfter_zero {w h p : Nat} (hp : p < 7) (hns : ¬ Skipped w h p) :
    rowsAfter w h p 0 = rowsFrom w h p := by
  rw [rowsFrom_of_lt hp, rowsOf_of_not_skipped hns, rowsAfter, Nat.sub_zero,
    List.range_eq_range']

/-- A pass has no more rows in the list than it has scanlines. -/
theorem length_rowsOf_le (w h p : Nat) : (rowsOf w h p).length ≤ passHeight h p := by
  unfold rowsOf
  split_ifs <;> simp

/-- The heights of the seven passes of an image of `h` rows, bounded by the rows of the image
(`png-3.md §8.1`): each pass takes every 8th, 4th or 2nd row from its first, so `h` rows give it
at most `(h + 7) / 8`, `(h + 3) / 8`, `(h + 3) / 4`, `(h + 1) / 4`, `(h + 1) / 2` or `h / 2`
of them. Linear, so that `omega` adds the seven up without dividing. -/
theorem passHeight_bounds (h : Nat) :
    8 * passHeight h 0 ≤ h + 7 ∧ 8 * passHeight h 1 ≤ h + 7 ∧ 8 * passHeight h 2 ≤ h + 3 ∧
    4 * passHeight h 3 ≤ h + 3 ∧ 4 * passHeight h 4 ≤ h + 1 ∧ 2 * passHeight h 5 ≤ h + 1 ∧
    2 * passHeight h 6 ≤ h := by
  simp only [passHeight, Png.Spec.Adam7.passParams, Nat.reduceLT, ↓reduceIte]
  omega

/-- An image of `h` rows has at most `2 * h + 7` scanlines in its seven passes. -/
theorem length_rowsFrom_zero_le (w h : Nat) : (rowsFrom w h 0).length ≤ 2 * h + 7 := by
  have key : (rowsFrom w h 0).length =
      (rowsOf w h 0).length + (rowsOf w h 1).length + (rowsOf w h 2).length +
      (rowsOf w h 3).length + (rowsOf w h 4).length + (rowsOf w h 5).length +
      (rowsOf w h 6).length := by
    simp only [rowsFrom, List.range'_succ, List.length_flatMap, List.map_cons, List.sum_cons]
    simp
    omega
  have := length_rowsOf_le w h 0
  have := length_rowsOf_le w h 1
  have := length_rowsOf_le w h 2
  have := length_rowsOf_le w h 3
  have := length_rowsOf_le w h 4
  have := length_rowsOf_le w h 5
  have := length_rowsOf_le w h 6
  have := passHeight_bounds h
  omega

/-- Pass 0 of an image with a pixel is not skipped: it has the pixel at the upper left corner,
`(0, 0)` (`png-3.md §8.1`). -/
theorem not_skipped_zero {w h : Nat} (hw : 0 < w) (hh : 0 < h) : ¬ Skipped w h 0 := by
  simp only [Skipped, passWidth, passHeight, Png.Spec.Adam7.passParams, Nat.reduceLT,
    ↓reduceIte]
  omega

end Png.Proofs.OracleAdam7.Passes
