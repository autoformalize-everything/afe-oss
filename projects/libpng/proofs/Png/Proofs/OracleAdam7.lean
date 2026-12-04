import Png.Oracle.Rows
import Png.Spec.Adam7
import Png.Proofs.OracleAdam7.Wp
import Png.Proofs.OracleAdam7.Passes
import Png.Proofs.OracleAdam7.Tables
import Png.Proofs.OracleAdam7.Steps

/-!
# Proofs: libpng's pass stepping is the spec's Adam7

The progressive reader (`png_process_data`) steps through an interlaced image, in the default
`pnglibconf.h` configuration, where `PNG_READ_INTERLACING_SUPPORTED` is on (`pngpread.c:845`), with
`png_read_start_row` for pass 0 (`pngrutil.c:4423-4441`) and `png_read_push_finish_row` after each
row (`pngpread.c:838-881`), without interlace handling: `PNG_INTERLACE` is not in
`transformations`, so each pass is a separate image of `num_rows` rows and `iwidth` pixels and
`pass` goes from 0 to 7. This module proves that the oracle's `readStartRow` and
`readPushFinishRow` (`Png.Oracle.Rows`) visit exactly the rows of the non-empty passes of
`png-3.md §8.1`, in order, and then leave `pass` at 7.

* `headerState w h`: a new read struct with the header fields of a `w` x `h` eight-bit grey
  interlaced image, as `png_handle_IHDR` sets them.
* `stepsFrom fuel st`: the `(pass, row_number)` pairs that `readPushFinishRow` is called at, from
  the state `st` on, until `pass` is 7, at most `fuel` of them (`stepsFrom_zero`, `stepsFrom_succ`).
* `visited w h`: `readStartRow` on `headerState w h`, then `stepsFrom` with `2 * h + 7` calls
  (`visited_def`). The passes have at most that many rows in all
  (`Passes.length_rowsFrom_zero_le`), so that the fuel does not run out before `pass` is 7.
* `visited_eq_spec`: for `0 < w < 2 ^ 31` and `0 < h < 2 ^ 31`, `visited w h` is, for each pass
  `p` from 0 to 6 with `Png.Spec.Adam7.passWidth w p ≠ 0` and `Png.Spec.Adam7.passHeight h p ≠ 0`,
  the rows `(p, 0)` to `(p, passHeight h p - 1)`, pass after pass. The passes that are empty
  are the ones that libpng skips: the three tests of `pngpread.c:854-857` for the passes 1, 3 and 5
  of an image narrower than 5, 3 and 2 columns, and the loop condition `iwidth == 0 || num_rows
  == 0` of `pngpread.c:878` for the rest, pass 2 of an image of 4 rows or fewer, say.

## What the proof does

The proof follows the state of the reader. `Steps.AtRow w h p r s` says that `s` is in row `r`
of pass `p`, a pass that is not skipped, with the `num_rows` of `passHeight h p`. Each call of
`readPushFinishRow` takes a state with `AtRow w h p r s` to one with `AtRow w h p (r + 1) s'`
(`Steps.finishRow_within`), or, after the last row of the pass, to row 0 of the first pass after it
that is not skipped, or to `pass = 7` (`Steps.finishRow_next`: the work is in the loop of
`pngpread.c:851-878`, which `Steps.finishRow_end` runs with an invariant). `Steps.startRow_spec`
is the start, in row 0 of pass 0, which has the pixel `(0, 0)` and is never skipped. `Todo` ties
the state to the list of rows still to come (`Passes.rowsAfter`), and `stepsFrom_eq` is the
induction on the fuel.

The proofs about the oracle's code are about `Wp.Runs`, a predicate for what a function of the
oracle's monad does that `simp only` evaluates; the project does not use `mvcgen`, which Lean 4.36
deprecates, and a deprecation warning fails the `style` stage of `verify.sh`.

## Edge cases and choices

* The oracle's `readStartRow` takes pass 0 as it is, as libpng's `png_read_start_row` does: it
  does not look for a pass that has rows, as `readPushFinishRow` does for the next ones. That is
  why `visited_eq_spec` needs `0 < w` and `0 < h`, as IHDR does (`png-3.md §11.2.1`): an image
  with no pixel would be visited from `(0, 0)` all the same.
* The bounds `0 < w < 2 ^ 31` and `0 < h < 2 ^ 31` are those of the size of an image: width and
  height are four-byte unsigned integers (`png-3.md §11.2.1`), limited to 0 to 2³¹-1
  (`png-3.md §7.1`), and zero is invalid (`png-3.md §11.2.1`). The bound keeps
  `width + inc - 1 - start` within the 32 bits of libpng's `unsigned int` arithmetic
  (`Tables.uint32_formula`).
* `headerState` sets no transformation, `PNG_INTERLACE` in particular: this is the stepping
  without interlace handling.
* The lemmas of `Steps` and `Wp` hold for every zlib `Png.Oracle.Zlib.Impl`: `readStartRow`
  claims the zlib stream, and no pass or row depends on what `Impl.init` makes of it. The
  statements here are for `Png.Oracle.Zlib.stored`, as fixed by
  `checks/proofs/oracle-adam7.lean`.
-/

namespace Png.Proofs.OracleAdam7

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Rows
open Png.Spec.Adam7 (passHeight)
open Png.Proofs.OracleAdam7.Passes (rowsAfter)
open Png.Proofs.OracleAdam7.Steps (AtRow AtEnd)

/-- The state of a new read struct after `png_handle_IHDR` of a `w` x `h` eight-bit grey
interlaced image (colour type 0, bit depth 8, interlace method 1): the header fields, one channel,
a pixel depth of 8 and `rowbytes` of `w`. No transformation is set. -/
def headerState (w h : Nat) : PngStruct stored :=
  { PngStruct.init stored {} with
    width := w.toUInt32, height := h.toUInt32, bitDepth := 8, colorType := 0, interlaced := 1,
    channels := 1, pixelDepth := 8, rowbytes := w.toUInt64 }

/-- The `(pass, row_number)` pairs before each call of `readPushFinishRow`, from the state `st`,
until `pass` is 7, at most `fuel` of them. -/
def stepsFrom : Nat → PngStruct stored → List (Nat × Nat)
  | 0, _ => []
  | n + 1, st =>
    if 7 ≤ st.pass.toNat then []
    else (st.pass.toNat, st.rowNumber.toNat) :: stepsFrom n (run readPushFinishRow st).2

/-- The `(pass, row_number)` pairs of the progressive reader on a `w` x `h` image: after
`readStartRow` on `headerState w h`, `2 * h + 7` calls of `readPushFinishRow` at most, as many as
the image's passes have rows at the most (`Passes.length_rowsFrom_zero_le`). -/
def visited (w h : Nat) : List (Nat × Nat) :=
  stepsFrom (2 * h + 7) (run readStartRow (headerState w h)).2

/-- `headerState` is the new read struct with the header fields `png_handle_IHDR` sets. -/
theorem headerState_def (w h : Nat) :
    headerState w h =
      { PngStruct.init stored {} with
        width := w.toUInt32, height := h.toUInt32, bitDepth := 8, colorType := 0, interlaced := 1,
        channels := 1, pixelDepth := 8, rowbytes := w.toUInt64 } :=
  rfl

/-- No calls are left with no fuel. -/
theorem stepsFrom_zero (st : PngStruct stored) : stepsFrom 0 st = [] :=
  rfl

/-- With fuel, a call of `readPushFinishRow` at the state's pass and row, unless `pass` is 7. -/
theorem stepsFrom_succ (n : Nat) (st : PngStruct stored) :
    stepsFrom (n + 1) st =
      if 7 ≤ st.pass.toNat then []
      else (st.pass.toNat, st.rowNumber.toNat) :: stepsFrom n (run readPushFinishRow st).2 :=
  rfl

/-- `visited` is `stepsFrom` with `2 * h + 7` calls after `readStartRow` on the header state. -/
theorem visited_def (w h : Nat) :
    visited w h = stepsFrom (2 * h + 7) (run readStartRow (headerState w h)).2 :=
  rfl

/-- `Todo w h s L`: the pairs `L` are the rows that the reader still has to visit from the state
`s`, of a `w` x `h` image: those from its row `r` of its pass `p` on, or none, after pass 6. -/
def Todo (w h : Nat) (s : PngStruct stored) (L : List (Nat × Nat)) : Prop :=
  (∃ p r, AtRow w h p r s ∧ L = rowsAfter w h p r) ∨ (AtEnd w h s ∧ L = [])

/-- The calls of `readPushFinishRow` from a state in a row of a pass, as many as the fuel allows,
visit the rows that are left. -/
theorem stepsFrom_eq (w h : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) :
    ∀ (n : Nat) (s : PngStruct stored) (L : List (Nat × Nat)),
      Todo w h s L → stepsFrom n s = L.take n := by
  intro n
  induction n with
  | zero => intro s L _; rfl
  | succ n ih =>
    intro s L hT
    rcases hT with ⟨p, r, hA, rfl⟩ | ⟨⟨_, h7⟩, rfl⟩
    · have hA' := hA
      obtain ⟨-, hp, hp7, -, -, hrow, hr⟩ := hA'
      have h7 : ¬ 7 ≤ s.pass.toNat := by omega
      rw [stepsFrom_succ]
      simp only [h7, ite_false]
      rw [hp, hrow]
      by_cases hlast : r + 1 < passHeight h p
      · have hs' := Wp.Runs.state_of (Steps.finishRow_within w h p r s hA hlast)
        rw [Passes.rowsAfter_cons hr, List.take_succ_cons,
          ih _ _ (Or.inl ⟨p, r + 1, hs', rfl⟩)]
      · have hlast' : r + 1 = passHeight h p := by omega
        obtain ⟨q, hpq, hq7, hskip, hend, hnext⟩ :=
          Wp.Runs.state_of (Steps.finishRow_next w h p r hw hh s hA hlast')
        rw [Passes.rowsAfter_last hlast', List.take_succ_cons,
          Passes.rowsFrom_next hpq hq7 hskip]
        by_cases hq : q = 7
        · subst hq
          rw [ih _ _ (Or.inr ⟨hend rfl, rfl⟩), Passes.rowsFrom_seven]
        · have hq' : q < 7 := by omega
          have hA' := hnext hq'
          rw [← Passes.rowsAfter_zero hq' hA'.2.2.2.1]
          rw [ih _ _ (Or.inl ⟨q, 0, hA', rfl⟩)]
    · rw [stepsFrom_succ]
      simp only [h7, ite_true, List.take_nil]

/-- The pairs of `visited`: the list of rows of the non-empty passes of the standard, which
`libpng` steps through: `libpng/proofs/oracle-adam7`'s theorem. For an image `w` x `h` of at
least a pixel and less than `2 ^ 31` in each direction, the progressive reader visits the rows
of the passes that have pixels, in order, and then reaches pass 7. -/
theorem visited_eq_spec (w h : Nat) (hw : 0 < w) (hw' : w < 2 ^ 31) (hh : 0 < h)
    (hh' : h < 2 ^ 31) :
    visited w h = (List.range 7).flatMap fun p =>
      if Png.Spec.Adam7.passWidth w p = 0 ∨ Png.Spec.Adam7.passHeight h p = 0 then []
      else (List.range (Png.Spec.Adam7.passHeight h p)).map fun r => (p, r) := by
  have hstart := Wp.Runs.state_of
    (Steps.startRow_spec w h hw hw' hh hh' (headerState w h) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl)
  have hns := Passes.not_skipped_zero hw hh
  rw [visited_def, stepsFrom_eq w h hw' hh' _ _ _ (Or.inl ⟨0, 0, hstart, rfl⟩),
    Passes.rowsAfter_zero (by decide) hns,
    List.take_of_length_le (Passes.length_rowsFrom_zero_le w h), Passes.rowsFrom_zero]
  rfl

end Png.Proofs.OracleAdam7
