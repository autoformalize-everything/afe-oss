import Png.Oracle.Rows
import Png.Spec.Adam7
import Png.Proofs.OracleAdam7.Wp
import Png.Proofs.OracleAdam7.Passes
import Png.Proofs.OracleAdam7.Tables

/-!
# Proofs: what the oracle's `readStartRow` and `readPushFinishRow` do to the pass and the row

The progressive reader's stepping (`pngpread.c:838-881`, `pngrutil.c:4423-4441`) in the terms of
the spec's passes. The state the proofs follow is `AtRow w h p r s`: `s` is the state of a `w` x
`h` image (`Consts`) in row `r` of pass `p`, which is not skipped and which `num_rows` counts
correctly.

* `finishRow_within`: `readPushFinishRow` on a row that is not the last of its pass makes the
  next row of the same pass: `AtRow w h p (r + 1) s'`.
* `finishRow_next`: `readPushFinishRow` on the last row of pass `p` ends in the first row of the
  next pass `q` that is not skipped (`AtRow w h q 0 s'`) after the passes in between, all
  skipped, or, when there is none, in `AtEnd w h s'`: `pass` is 7.
* `startRow_spec`: `readStartRow` on a state that has the header fields of a `w` x `h` image,
  before pass 0, makes `AtRow w h 0 0 s'`.

The loop of `readPushFinishRow` (`pngpread.c:851-878`) is the main work: `finishRow_end` proves it
with the invariant `LoopInv` (the passes counted so far are all skipped) and the postcondition
`LoopDone`.
-/

namespace Png.Proofs.OracleAdam7.Steps

open Png.Oracle.State Png.Oracle.Rows Png.Oracle.Zlib Png.Oracle.Interlace
open Png.Spec.Adam7 (passWidth passHeight)
open Png.Proofs.OracleAdam7.Wp
open Png.Proofs.OracleAdam7.Passes (Skipped)
open Png.Proofs.OracleAdam7.Tables

variable {I : Impl}

/-- The fields of the header state that no row and no pass changes: the size of the image, that it
is interlaced, and that no transformation is set (`PNG_INTERLACE` in particular). -/
def Consts (w h : Nat) (s : PngStruct I) : Prop :=
  s.width = w.toUInt32 ∧ s.height = h.toUInt32 ∧ s.interlaced = 1 ∧ s.transformations = 0

/-- The reader is in row `r` of pass `p` of a `w` x `h` image: `pass` is `p` and `row_number` is
`r`, a row of a pass that has rows (`¬ Skipped w h p`), of which `num_rows` counts `passHeight h p`.
-/
def AtRow (w h p r : Nat) (s : PngStruct I) : Prop :=
  Consts w h s ∧ s.pass.toNat = p ∧ p < 7 ∧ ¬ Skipped w h p ∧
    s.numRows.toNat = passHeight h p ∧ s.rowNumber.toNat = r ∧ r < passHeight h p

/-- The reader is after the last pass: `pass` is 7. -/
def AtEnd (w h : Nat) (s : PngStruct I) : Prop :=
  Consts w h s ∧ 7 ≤ s.pass.toNat

/-- What holds of a state in the loop of `readPushFinishRow`, at the start of a round, when the
loop started in pass `p`: the passes after `p` that it has gone through, up to the one `pass` is
now, are skipped. -/
def LoopInv (w h p : Nat) (s : PngStruct I) : Prop :=
  Consts w h s ∧ s.rowNumber = 0 ∧ p ≤ s.pass.toNat ∧ s.pass.toNat ≤ 6 ∧
    ∀ j, p < j → j ≤ s.pass.toNat → Skipped w h j

/-- What holds of the state that the loop of `readPushFinishRow` ends in, when it started in pass
`p`: `pass` is a pass `q` after `p`, the passes in between are skipped and, if it is not 7, `q` is
not skipped and `iwidth` and `num_rows` are its width and its height. -/
def LoopDone (w h p : Nat) (s : PngStruct I) : Prop :=
  Consts w h s ∧ s.rowNumber = 0 ∧
    ∃ q, p < q ∧ q ≤ 7 ∧ (∀ j, p < j → j < q → Skipped w h j) ∧ s.pass.toNat = q ∧
      (q < 7 → ¬ Skipped w h q ∧ s.iwidth.toNat = passWidth w q ∧
        s.numRows.toNat = passHeight h q)

/-- Passes that are skipped one after another: the passes from `p + 1` to `c` are skipped, and so is
`c + 1`, so the passes from `p + 1` to `c + 1` are. -/
theorem extend_skipped {w h p c : Nat} (hemp : ∀ j, p < j → j ≤ c → Skipped w h j)
    (he : Skipped w h (c + 1)) : ∀ j, p < j → j ≤ c + 1 → Skipped w h j := by
  intro j hj1 hj2
  by_cases hj : j ≤ c
  · exact hemp j hj1 hj
  · have : j = c + 1 := by omega
    subst this
    exact he

/-- libpng's skip conditions (`pngpread.c:854-857`) skip passes that are empty: pass 1 of an image
less than 5 columns wide, pass 3 of one less than 3 and pass 5 of one less than 2
(`png-3.md §8.1`). -/
theorem skip_skipped (w h c : Nat)
    (hs : (c + 1 = 1 ∧ w < 5) ∨ (c + 1 = 3 ∧ w < 3) ∨ (c + 1 = 5 ∧ w < 2)) :
    Skipped w h (c + 1) := by
  left
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; simp [passWidth, Png.Spec.Adam7.passParams]; omega
  · rw [h1]; simp [passWidth, Png.Spec.Adam7.passParams]; omega
  · rw [h1]; simp [passWidth, Png.Spec.Adam7.passParams]; omega

/-- The loop of `readPushFinishRow` (`pngpread.c:851-878`), at the end of pass `p` (the last row,
`row_number + 1 = num_rows`): it ends in the first pass after `p` that is not skipped, or in 7. -/
theorem finishRow_end (w h p : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) (s : PngStruct I)
    (hc : Consts w h s) (hp : s.pass.toNat = p) (hp7 : p < 7)
    (hlast : ¬ s.rowNumber + 1 < s.numRows) :
    Runs (readPushFinishRow : M I Unit) s (fun _ s' => LoopDone w h p s') := by
  have hint : ((1 : UInt8) != 0) = true := by decide
  simp only [readPushFinishRow, Std.Legacy.Range.forIn_eq_forIn_range',
    Runs.bind_iff, Runs.get_iff, Runs.modify_iff, Runs.ite_iff, Runs.pure_iff]
  simp only [hlast, ite_false, hc.2.2.1, hint, ite_true]
  refine Runs.forIn_list _ (fun l _ s' => LoopInv w h p s' ∧ 8 ≤ s'.pass.toNat + l.length)
    (fun _ s' => LoopDone w h p s') ?_ ?_ _ _ _ ?_
  · intro a l b s' ⟨⟨hc', hrow, hp1, hp6, hemp⟩, hlen⟩
    obtain ⟨hcw, hch, hci, hct⟩ := hc'
    have htr : (0 : UInt32) &&& Transformation.interlace = 0 := by decide
    simp only [Runs.bind_iff, Runs.get_iff, Runs.modify_iff, Runs.ite_iff, Runs.pure_iff]
    simp only [LoopDone, LoopInv, Consts, hcw, hch, hct, hci, htr, true_and, and_true,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, gt_iff_lt, ge_iff_le,
      not_true_eq_false, ite_false]
    rw [List.length_cons] at hlen
    have u1 : (1 : UInt8).toNat = 1 := rfl
    have e1 : (s'.pass + 1).toNat = s'.pass.toNat + 1 := by
      simp only [UInt8.toNat_add]; omega
    have e2 : (s'.pass + 1 + 1).toNat = s'.pass.toNat + 2 := by
      simp only [UInt8.toNat_add]; omega
    have hwn : w.toUInt32.toNat = w := UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    have c5 : (5 : UInt32).toNat = 5 := rfl
    have c3 : (3 : UInt32).toNat = 3 := rfl
    have c2 : (2 : UInt32).toNat = 2 := rfl
    have c7 : (7 : UInt8).toNat = 7 := rfl
    have u3 : (3 : UInt8).toNat = 3 := rfl
    have u5 : (5 : UInt8).toNat = 5 := rfl
    by_cases hskip : (s'.pass + 1 = 1 ∧ w.toUInt32 < 5 ∨ s'.pass + 1 = 3 ∧ w.toUInt32 < 3) ∨
        s'.pass + 1 = 5 ∧ w.toUInt32 < 2
    · have hskipN : (s'.pass.toNat + 1 = 1 ∧ w < 5) ∨ (s'.pass.toNat + 1 = 3 ∧ w < 3) ∨
          (s'.pass.toNat + 1 = 5 ∧ w < 2) := by
        simp only [← UInt8.toNat_inj, UInt32.lt_iff_toNat_lt, e1, u1, u3, u5, hwn, c5, c3,
          c2] at hskip
        omega
      have hD : ¬ (7 : UInt8) < s'.pass + 1 + 1 := by
        rw [UInt8.lt_iff_toNat_lt, e2, c7]; omega
      have hE : ¬ (7 : UInt8) ≤ s'.pass + 1 + 1 := by
        rw [UInt8.le_iff_toNat_le, e2, c7]; omega
      have hq : (s'.pass + 1 + 1).toNat < 7 := by omega
      simp only [hskip, hD, hE, ite_true, ite_false, nonempty_iff w h _ hw hh hq]
      have hse := skip_skipped w h _ hskipN
      split_ifs with hne
      · refine ⟨⟨hrow, by omega, by omega, ?_⟩, by omega⟩
        intro j hj1 hj2
        have hne' : Skipped w h (s'.pass.toNat + 1 + 1) := by rwa [e2] at hne
        exact extend_skipped (extend_skipped hemp hse) hne' j hj1 (by omega)
      · refine ⟨hrow, (s'.pass + 1 + 1).toNat, by omega, by omega, ?_, rfl,
          fun _ => ⟨hne, ?_, ?_⟩⟩
        · intro j hj1 hj2
          exact extend_skipped hemp hse j hj1 (by omega)
        · exact iwidth_toNat w _ hw hq
        · exact numRows_toNat h _ hh hq
    · have hskipN : ¬ ((s'.pass.toNat + 1 = 1 ∧ w < 5) ∨ (s'.pass.toNat + 1 = 3 ∧ w < 3) ∨
          (s'.pass.toNat + 1 = 5 ∧ w < 2)) := by
        simp only [← UInt8.toNat_inj, UInt32.lt_iff_toNat_lt, e1, u1, u3, u5, hwn, c5, c3,
          c2] at hskip
        omega
      have hD : ¬ (7 : UInt8) < s'.pass + 1 := by
        rw [UInt8.lt_iff_toNat_lt, e1, c7]; omega
      simp only [hskip, hD, ite_false]
      by_cases hE : (7 : UInt8) ≤ s'.pass + 1
      · simp only [hE, ite_true]
        rw [UInt8.le_iff_toNat_le, e1, c7] at hE
        refine ⟨hrow, (s'.pass + 1).toNat, by omega, by omega, ?_, rfl,
          fun hq => absurd hq (by omega)⟩
        intro j hj1 hj2
        exact hemp j hj1 (by omega)
      · have hq1 : (s'.pass + 1).toNat < 7 := by
          rw [UInt8.le_iff_toNat_le, e1, c7] at hE; omega
        simp only [hE, ite_false, nonempty_iff w h _ hw hh hq1]
        split_ifs with hne
        · refine ⟨⟨hrow, by omega, by omega, ?_⟩, by omega⟩
          intro j hj1 hj2
          have hne' : Skipped w h (s'.pass.toNat + 1) := by rwa [e1] at hne
          exact extend_skipped hemp hne' j hj1 (by omega)
        · refine ⟨hrow, (s'.pass + 1).toNat, by omega, by omega, ?_, rfl,
            fun _ => ⟨hne, ?_, ?_⟩⟩
          · intro j hj1 hj2
            exact hemp j hj1 (by omega)
          · exact iwidth_toNat w _ hw hq1
          · exact numRows_toNat h _ hh hq1
  · intro b s' ⟨⟨_, _, _, hp6, _⟩, hlen⟩
    simp only [List.length_nil] at hlen
    omega
  · have hsize : ([:8] : Std.Legacy.Range).size = 8 := rfl
    simp only [LoopInv, Consts, List.length_range']
    refine ⟨⟨⟨hc.1, hc.2.1, trivial, hc.2.2.2⟩, trivial, by omega, by omega,
      fun j hj1 hj2 => absurd hj2 (by omega)⟩, ?_⟩
    omega

/-- Adding 1 to a `UInt32` that is `n` makes `n + 1`, if that fits in 32 bits. -/
theorem toNat_add_one (x : UInt32) (n : Nat) (hx : x.toNat = n) (hn : n + 1 < 2 ^ 32) :
    (x + 1).toNat = n + 1 := by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_add, hx, h1]
  exact Nat.mod_eq_of_lt hn

/-- `png_read_push_finish_row` (`pngpread.c:841-843`) in a row that is not the last of its pass:
`row_number` is less than `num_rows` after it counts up, and the function returns. The state is in
the next row of the pass. -/
theorem finishRow_within (w h p r : Nat) (s : PngStruct I) (hA : AtRow w h p r s)
    (hr : r + 1 < passHeight h p) :
    Runs (readPushFinishRow : M I Unit) s (fun _ s' => AtRow w h p (r + 1) s') := by
  obtain ⟨hc, hp, hp7, hns, hnr, hrow, -⟩ := hA
  have hn32 := s.numRows.toNat_lt
  have e1 : (s.rowNumber + 1).toNat = r + 1 := toNat_add_one _ _ hrow (by omega)
  have hlt : s.rowNumber + 1 < s.numRows := by
    rw [UInt32.lt_iff_toNat_lt, e1]; omega
  simp only [readPushFinishRow, Runs.bind_iff, Runs.get_iff, Runs.modify_iff, Runs.ite_iff,
    Runs.pure_iff, hlt, ite_true]
  exact ⟨hc, hp, hp7, hns, hnr, e1, hr⟩

/-- `png_read_push_finish_row` (`pngpread.c:841-881`) in the last row of pass `p`: the passes after
`p` that are skipped are gone through, and `pass` is the first of those that are not, with the
`num_rows` of its rows and row 0, or it is 7. -/
theorem finishRow_next (w h p r : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) (s : PngStruct I)
    (hA : AtRow w h p r s) (hr : r + 1 = passHeight h p) :
    Runs (readPushFinishRow : M I Unit) s (fun _ s' =>
      ∃ q, p < q ∧ q ≤ 7 ∧ (∀ j, p < j → j < q → Skipped w h j) ∧
        (q = 7 → AtEnd w h s') ∧ (q < 7 → AtRow w h q 0 s')) := by
  obtain ⟨hc, hp, hp7, hns, hnr, hrow, -⟩ := hA
  have hn32 := s.numRows.toNat_lt
  have e1 : (s.rowNumber + 1).toNat = r + 1 := toNat_add_one _ _ hrow (by omega)
  have hlast : ¬ s.rowNumber + 1 < s.numRows := by
    rw [UInt32.lt_iff_toNat_lt, e1]; omega
  refine (finishRow_end w h p hw hh s hc hp hp7 hlast).mono ?_
  rintro _ s' ⟨hc', hrow', q, hpq, hq7, hskip, hpass, hq⟩
  refine ⟨q, hpq, hq7, hskip, fun hq7' => ⟨hc', by omega⟩, fun hq7' => ?_⟩
  obtain ⟨hns', -, hnr'⟩ := hq hq7'
  have hpos : 0 < passHeight h q := by
    simp only [Skipped, not_or] at hns'
    omega
  exact ⟨hc', hpass, hq7', hns', hnr', by rw [hrow']; rfl, hpos⟩

/-- `png_read_start_row` on the header state of a `w` x `h` image, with no transformation, before
its first row: the state is in row 0 of pass 0 and `num_rows` is the height of pass 0
(`pngrutil.c:4423-4441`); the rest of the function, to the claim of the zstream
(`pngrutil.c:4684-4687`), changes none of what `AtRow` says. -/
theorem startRow_spec (w h : Nat) (hw0 : 0 < w) (hw : w < 2 ^ 31) (hh0 : 0 < h)
    (hh : h < 2 ^ 31) (s : PngStruct I) (hc : Consts w h s) (hp : s.pass = 0)
    (hrow : s.rowNumber = 0) (hz : s.zowner = 0) (hrb : s.rowbytes = w.toUInt64) :
    Runs (readStartRow : M I Unit) s (fun _ s' => AtRow w h 0 0 s') := by
  obtain ⟨hcw, hch, hci, hct⟩ := hc
  have hint : ((1 : UInt8) != 0) = true := by decide
  have htr : (0 : UInt32) &&& Transformation.interlace = 0 := by decide
  have hbig : ¬ (0xFFFFFFFFFFFFFFFE : UInt64) < s.rowbytes := by
    have hwn : w.toUInt64.toNat = w := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    rw [hrb, UInt64.lt_iff_toNat_lt, hwn]
    have : (0xFFFFFFFFFFFFFFFE : UInt64).toNat = 0xFFFFFFFFFFFFFFFE := rfl
    omega
  have hnum : ((h.toUInt32 + (passYInc.getD 0 1).toUInt32 - 1 - (passYStart.getD 0 0).toUInt32) /
      (passYInc.getD 0 1).toUInt32).toNat = passHeight h 0 :=
    numRows_toNat h 0 hh (by decide)
  have hpos : 0 < passHeight h 0 := by
    have := Passes.not_skipped_zero hw0 hh0
    simp only [Skipped, not_or] at this
    omega
  simp only [readStartRow, inflateClaim, Runs.bind_iff, Runs.get_iff, Runs.modify_iff,
    Runs.ite_iff, Runs.pure_iff]
  simp only [AtRow, Consts, hcw, hch, hci, hct, hp, hrow, hz, hint, htr, hbig, hnum,
    beq_iff_eq, bne_iff_ne, ne_eq, not_true_eq_false, ite_false, ite_true, ite_self, true_and,
    and_true]
  exact ⟨rfl, by decide, Passes.not_skipped_zero hw0 hh0, rfl, hpos⟩

end Png.Proofs.OracleAdam7.Steps
