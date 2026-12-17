import Png.Spec.Filter
import Png.Decoder.Filter

/-!
# Proofs: the decoder's filters are the spec's

The decoder's reconstruction of filtered scanlines (`Png.Decoder.Filter`) computes exactly what
the spec defines (`Png.Spec.Filter`, from `png-3.md §9.2`, `png-3.md §9.3` and `png-3.md §9.4`),
for every argument:

* `decoder_paeth_eq_spec`: the Paeth predictor;
* `decoder_unfilter_row_eq_spec`: one scanline under every filter type byte, the rejection of a
  type above 4 included (`png-3.md §13.1`: "an invalid value for a row filter");
* `decoder_unfilter_eq_spec`: all the scanlines of an image or pass (`png-3.md §9.1`).

The two modules share their types (`Nat`, `UInt8`, `List UInt8`, `Option`): there is no copy of
a type on either side, so no `toSpec` map is needed and the theorems are plain equalities.

The proofs follow the decoder's loops:

* `paeth` is the same definition on both sides, and so is `reconByte` but for the `paeth` it
  calls (`decoder_recon_byte_eq_spec`).
* The decoder's `unfilterLoop` carries the left neighbours (`aw`, `cw`) and the rest of the prior
  scanline (`prior`) as the spec's `unfilterBytes` does, but collects the reconstructed bytes in
  reverse in an accumulator. By induction on the filtered bytes, `decoder_unfilter_loop_eq_spec`:
  the loop on a suffix of the row, started with these neighbours and the accumulator `acc`, is
  `acc.reverse` followed by the spec's reconstruction of that suffix. It holds for every `bpp`:
  the spec's `unfilterBytes` passes its `bpp` only to itself, the windows carrying the width.
* The decoder's `unfilterRows` collects the scanlines in reverse the same way. By induction on
  the number of rows, `decoder_unfilter_rows_eq_spec`: the loop with the accumulator `acc` is the
  spec's result with `acc.reverse` in front, and `none` exactly where the spec gives `none`.

Edge cases: nothing is assumed of the arguments, so the theorems cover `bpp = 0` (empty windows,
read as zeros on both sides), a `prior` scanline shorter than the row (read as zeros past its end
on both sides) or longer (its extra bytes unread), any filter type byte, `rowBytes = 0`,
`rows = 0` (the decoder tests `data.isEmpty` where the spec tests `data = []`) and `data` of a
wrong length (`none` on both sides).

No C source is followed here: both sides are written from the standard. libpng reconstructs the
types 1 to 4 in `png_read_filter_row` (`pngrutil.c:4163-4177`) and stops with "bad adaptive
filter value" on a type above 4, in the progressive reader's `png_push_process_row`
(`pngpread.c:621-628`) and the sequential reader's `png_read_row` (`pngread.c:450-457`); the
oracle's mirror of that code and its proof against the spec are tasks of their own
(`oracle/filter` and `proofs/oracle-filter` in `docs/PLAN.md`).
-/

namespace Png.Proofs.Filter

/-- The decoder's Paeth predictor is the spec's (`png-3.md §9.4`). -/
theorem decoder_paeth_eq_spec (a b c : Nat) :
    Png.Decoder.Filter.paeth a b c = Png.Spec.Filter.paeth a b c :=
  rfl

/-- The decoder reconstructs one byte as the spec does, under every filter type
(`png-3.md §9.2`, Table 11). -/
theorem decoder_recon_byte_eq_spec (ft x a b c : UInt8) :
    Png.Decoder.Filter.reconByte ft x a b c = Png.Spec.Filter.reconByte ft x a b c := by
  simp only [Png.Decoder.Filter.reconByte, Png.Spec.Filter.reconByte, decoder_paeth_eq_spec]

/-- The decoder's row loop on the filtered bytes `row`, started with the left neighbours `aw`
and `cw`, the rest `prior` of the prior scanline and the bytes `acc` reconstructed so far
(newest first), is those bytes, in order, followed by the spec's reconstruction of `row` from
the same neighbours. -/
theorem decoder_unfilter_loop_eq_spec (bpp : Nat) (ft : UInt8)
    (aw cw prior row acc : List UInt8) :
    Png.Decoder.Filter.unfilterLoop ft aw cw prior row acc =
      acc.reverse ++ Png.Spec.Filter.unfilterBytes bpp ft aw cw prior row := by
  induction row generalizing aw cw prior acc with
  | nil => simp [Png.Decoder.Filter.unfilterLoop, Png.Spec.Filter.unfilterBytes]
  | cons x row ih =>
    simp [Png.Decoder.Filter.unfilterLoop, Png.Spec.Filter.unfilterBytes, ih,
      decoder_recon_byte_eq_spec]

/-- The decoder reconstructs one scanline as the spec does, under every filter type byte: the
same bytes for the types 0 to 4, `none` for a type above 4 (`png-3.md §9.2`,
`png-3.md §13.1`). -/
theorem decoder_unfilter_row_eq_spec (bpp : Nat) (ft : UInt8) (prior row : List UInt8) :
    Png.Decoder.Filter.unfilterRow bpp ft prior row =
      Png.Spec.Filter.unfilterRow bpp ft prior row := by
  simp [Png.Decoder.Filter.unfilterRow, Png.Spec.Filter.unfilterRow,
    decoder_unfilter_loop_eq_spec bpp]

/-- The decoder's loop over `rows` rows of `data`, started from the prior scanline `prior` with
the scanlines `acc` reconstructed so far (last first), is those scanlines, in order, followed by
the spec's reconstruction of the rows, and `none` exactly where the spec gives `none`. -/
theorem decoder_unfilter_rows_eq_spec (rowBytes bpp rows : Nat) (prior data : List UInt8)
    (acc : List (List UInt8)) :
    Png.Decoder.Filter.unfilterRows rowBytes bpp rows prior data acc =
      (Png.Spec.Filter.unfilterRows rowBytes bpp rows prior data).map (acc.reverse ++ ·) := by
  induction rows generalizing prior data acc with
  | zero => cases data <;> simp [Png.Decoder.Filter.unfilterRows, Png.Spec.Filter.unfilterRows]
  | succ n ih =>
    cases data with
    | nil => simp [Png.Decoder.Filter.unfilterRows, Png.Spec.Filter.unfilterRows]
    | cons ft data =>
      simp only [Png.Decoder.Filter.unfilterRows, Png.Spec.Filter.unfilterRows,
        decoder_unfilter_row_eq_spec]
      split_ifs
      · cases Png.Spec.Filter.unfilterRow bpp ft prior (data.take rowBytes) with
        | none => rfl
        | some r => simp [ih, Function.comp_def]
      · rfl

/-- The decoder reconstructs all the scanlines of an image or pass as the spec does, and fails
exactly where the spec fails (`png-3.md §9.1`, `png-3.md §9.2`). -/
theorem decoder_unfilter_eq_spec (bpp rowBytes rows : Nat) (data : List UInt8) :
    Png.Decoder.Filter.unfilter bpp rowBytes rows data =
      Png.Spec.Filter.unfilter bpp rowBytes rows data := by
  simp [Png.Decoder.Filter.unfilter, Png.Spec.Filter.unfilter, decoder_unfilter_rows_eq_spec]

end Png.Proofs.Filter
