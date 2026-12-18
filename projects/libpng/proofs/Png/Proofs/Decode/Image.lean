import Png.Decoder.Decode
import Png.Spec.Decode
import Png.Proofs.Adam7
import Png.Proofs.Decode.Chunks
import Png.Proofs.Filter
import Png.Proofs.Header

/-!
# Proofs: the decoder's reading of the image data against the spec's

Steps 5 to 7 of the pipeline of `Png.Spec.Decode.decode` lay out the decompressed image data and
read it: the size of each scanline (`rowSizes`), then the scanlines of each pass reconstructed,
unpacked and cut into pixels (`passRows`, `readPasses`), and the passes put together into the rows
of the image (`imageRows`), whose samples the image has. `Png.Decoder.Decode` computes the samples
themselves (`imageSamples`): it cuts the rows into pixels only for an Adam7 image, where
`Png.Decoder.Adam7.deinterlace` places whole pixels, and its loops over the passes and the pixels
collect into accumulators in reverse. This module proves that the two read the same, through
`Png.Proofs.Header.toSpec`:

* `decoder_row_sizes_eq_spec`: the decoder's `rowSizes`, its copy of `Png.Spec.Scanline.rowSizes`,
  is the spec's: the passes are the same (`Png.Proofs.Adam7.decoder_pass_sizes_eq_spec`) and so is
  the size of a scanline (`png-3.md §7.2`, `Png.Proofs.Header.decoder_row_bytes_eq_spec`).
* `decoder_pass_rows_eq_spec`: the decoder's scanlines of a pass, reconstructed
  (`Png.Proofs.Filter.decoder_unfilter_eq_spec`, `png-3.md §9.2`) and unpacked
  (`Png.Proofs.Adam7.decoder_unpack_row_eq_spec`, `png-3.md §7.2`) into rows of samples, are the
  spec's rows of pixels once the decoder's `pixels` cuts them (`decoder_pixels_eq_spec`), for data
  of any length and any filter type bytes. `decoder_pass_rows_flatten_eq_spec` goes the other way:
  the samples of the spec's rows of pixels, one after the other, are those of the decoder's rows,
  since a row unpacks into exactly `width * channels` samples
  (`Png.Spec.Scanline.length_unpackRow`) and the pixels of a row hold its first
  `width * channels` samples (`flatten_pixels`).
* `decoder_read_passes_eq_spec`: the decoder's `readPasses` walks the pass numbers and computes
  each pass's size (`Png.Proofs.Adam7.decoder_pass_width_eq_spec`,
  `Png.Proofs.Adam7.decoder_pass_height_eq_spec`) where the spec's walks the list of sizes; it
  skips a pass whose width or height is 0, without a byte of the data, exactly where the spec does
  (`png-3.md §8.1`, `png-3.md §9.1`). By induction on the passes, from any data and accumulator.
* `decoder_image_samples_eq_spec`: the decoder's samples are the spec's rows of pixels flattened
  twice, for a header within `Png.Proofs.Decode.Chunks.Bounds`.

## The edge cases of `imageSamples`

* The decoder tests the interlace method against 0 and the spec against 1. A header within the
  bounds has method 0 or 1 (`png-3.md §11.2.1`), on which the two tests agree.
* Interlace method 0: the decoder hands the whole data to `passRows`, whose `unfilter` insists on
  exactly `height * (1 + rowBytes width)` bytes (`length_eq_of_unfilter_eq_some`), while the spec
  cuts that many bytes for its one pass and then insists that no byte is left. Both give `none` for
  data of any other length: shorter, the cut is all of it and `unfilter` fails on both sides;
  longer, the spec's last test fails and the decoder's `unfilter` does.
* The spec reads a pass only when its width and its height are positive. A header within the
  bounds has a positive width and height (`png-3.md §11.2.1`: zero is an invalid value), and the
  proof uses it: with a width of 0 and a positive height, which `Png.Decoder.Header.parse` never
  gives, the decoder would read one filter type byte for each row where the spec reads none.
* Interlace method 1: the seven passes are those of `Png.Spec.Decode.sevenPassSizes`, the empty
  ones included, and `Png.Proofs.Adam7.decoder_deinterlace_eq_spec` puts them together alike.

No C source is followed here: both sides are Lean definitions written from the standard, and what
is proved is that they agree, nothing about libpng.
-/

namespace Png.Proofs.Decode.Image

local notation "H" => Png.Proofs.Header.toSpec

open Png.Proofs.Decode.Chunks (Bounds)

/-! ## The scanlines -/

/-- The decoder's size of each scanline of the image data, filter type byte included, is the
spec's (`png-3.md §7.2`, `png-3.md §8.1`). -/
theorem decoder_row_sizes_eq_spec (h : Png.Decoder.Header.Header) :
    Png.Decoder.Decode.rowSizes h = Png.Spec.Scanline.rowSizes (H h) := by
  unfold Png.Decoder.Decode.rowSizes Png.Spec.Scanline.rowSizes
  rw [Png.Proofs.Adam7.decoder_pass_sizes_eq_spec]
  congr 1
  funext s
  obtain ⟨w, ht⟩ := s
  simp only [Png.Proofs.Header.decoder_row_bytes_eq_spec]

/-- When `unfilterRows` succeeds, its data is exactly `n` scanlines of a filter type byte and
`rowBytes` bytes (`png-3.md §9.1`). -/
theorem length_eq_of_unfilterRows_eq_some (rowBytes bpp : Nat) :
    ∀ (n : Nat) (prior data : List UInt8) (rows : List (List UInt8)),
      Png.Spec.Filter.unfilterRows rowBytes bpp n prior data = some rows →
        data.length = n * (1 + rowBytes)
  | 0, prior, data, rows, e => by
    simp only [Png.Spec.Filter.unfilterRows] at e
    split_ifs at e with hd
    simp [hd]
  | n + 1, prior, [], rows, e => by simp [Png.Spec.Filter.unfilterRows] at e
  | n + 1, prior, ft :: data, rows, e => by
    simp only [Png.Spec.Filter.unfilterRows] at e
    split_ifs at e with hl
    split at e
    · simp at e
    · obtain ⟨rs, hrs, -⟩ := Option.map_eq_some_iff.mp e
      have hn := length_eq_of_unfilterRows_eq_some rowBytes bpp n _ _ rs hrs
      simp only [List.length_drop] at hn
      simp only [List.length_cons]
      rw [Nat.succ_mul]
      omega

/-- When `unfilter` succeeds, its data is exactly `n` scanlines of a filter type byte and
`rowBytes` bytes (`png-3.md §9.1`). -/
theorem length_eq_of_unfilter_eq_some {bpp rowBytes n : Nat} {data : List UInt8}
    {rows : List (List UInt8)} (e : Png.Spec.Filter.unfilter bpp rowBytes n data = some rows) :
    data.length = n * (1 + rowBytes) :=
  length_eq_of_unfilterRows_eq_some rowBytes bpp n _ data rows e

/-! ## The pixels of a pass -/

/-- The decoder's `pixels`, after the pixels `acc` (last first), is the spec's `pixels` after
`acc` in order. -/
theorem decoder_pixels_eq_spec (c : Nat) : ∀ (n : Nat) (row : List Nat) (acc : List (List Nat)),
    Png.Decoder.Decode.pixels c n row acc = acc.reverse ++ Png.Spec.Decode.pixels c n row
  | 0, row, acc => by simp [Png.Decoder.Decode.pixels, Png.Spec.Decode.pixels]
  | n + 1, row, acc => by
    rw [Png.Decoder.Decode.pixels, decoder_pixels_eq_spec c n, Png.Spec.Decode.pixels,
      Png.Spec.Decode.pixels, List.range_succ_eq_map]
    simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- The samples of the first `n` pixels of `c` samples of a row are its first `n * c` samples. -/
theorem flatten_pixels (c : Nat) : ∀ (n : Nat) (row : List Nat),
    (Png.Spec.Decode.pixels c n row).flatten = row.take (n * c)
  | 0, row => by simp [Png.Spec.Decode.pixels]
  | n + 1, row => by
    rw [Png.Spec.Decode.pixels, List.range_succ, List.map_append, List.flatten_append,
      ← Png.Spec.Decode.pixels, flatten_pixels c n, Nat.succ_mul, List.take_add]
    simp

/-- The decoder's rows of a pass are the spec's scanlines, reconstructed and each unpacked into
`w * channels` samples (`png-3.md §9.2`, `png-3.md §7.2`). -/
theorem decoder_pass_rows_eq_unfilter (h : Png.Decoder.Header.Header) (w ht : Nat)
    (data : List UInt8) :
    Png.Decoder.Decode.passRows h w ht data =
      (Png.Spec.Filter.unfilter (Png.Spec.Filter.bytesPerPixel (H h).bitsPerPixel)
        ((H h).rowBytes w) ht data).map
        (List.map (Png.Spec.Scanline.unpackRow (H h).bitDepth (w * (H h).channels))) := by
  have hbpp : Png.Decoder.Filter.bytesPerPixel = Png.Spec.Filter.bytesPerPixel := rfl
  have hdepth : (H h).bitDepth = h.bitDepth := rfl
  have hunpack : Png.Decoder.Scanline.unpackRow = Png.Spec.Scanline.unpackRow := by
    funext d n r
    exact Png.Proofs.Adam7.decoder_unpack_row_eq_spec d n r
  unfold Png.Decoder.Decode.passRows
  rw [Png.Proofs.Filter.decoder_unfilter_eq_spec, Png.Proofs.Header.decoder_bits_per_pixel_eq_spec,
    Png.Proofs.Header.decoder_row_bytes_eq_spec, Png.Proofs.Header.decoder_channels_eq_spec, hbpp,
    hdepth, hunpack]
  cases Png.Spec.Filter.unfilter _ _ _ _ <;> rfl

/-- The decoder's rows of a pass, each cut into pixels by the decoder's `pixels`, are the spec's
rows of pixels of the pass, or both are `none`. -/
theorem decoder_pass_rows_eq_spec (h : Png.Decoder.Header.Header) (w ht : Nat)
    (data : List UInt8) :
    (Png.Decoder.Decode.passRows h w ht data).map
        (List.map fun row => Png.Decoder.Decode.pixels h.channels w row []) =
      Png.Spec.Decode.passRows (H h) w ht data := by
  rw [decoder_pass_rows_eq_unfilter, Png.Spec.Decode.passRows, Option.map_map]
  congr 1
  funext rows
  simp only [Function.comp_apply, List.map_map]
  congr 1
  funext row
  simp [decoder_pixels_eq_spec, Png.Proofs.Header.decoder_channels_eq_spec]

/-- The spec's rows of pixels of a pass, their pixels' samples put one after the other, are the
decoder's rows of samples, or both are `none`. -/
theorem decoder_pass_rows_flatten_eq_spec (h : Png.Decoder.Header.Header) (w ht : Nat)
    (data : List UInt8) :
    (Png.Decoder.Decode.passRows h w ht data).map List.flatten =
      (Png.Spec.Decode.passRows (H h) w ht data).map fun rows => rows.flatten.flatten := by
  rw [decoder_pass_rows_eq_unfilter, Png.Spec.Decode.passRows, Option.map_map, Option.map_map]
  congr 1
  funext rows
  simp only [Function.comp_apply, List.flatten_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  rw [Function.comp_apply, flatten_pixels, List.take_of_length_le]
  rw [Png.Spec.Scanline.length_unpackRow]

/-! ## The passes -/

/-- The decoder's reduced images of the passes `ps`, after those in `acc` (last first), are the
spec's reduced images of the passes of those sizes after `acc` in order, or both are `none`
(`png-3.md §8.1`). -/
theorem decoder_read_passes_eq_spec (h : Png.Decoder.Header.Header) :
    ∀ (ps : List Nat) (data : List UInt8) (acc : List (List (List (List Nat)))),
      Png.Decoder.Decode.readPasses h ps data acc =
        (Png.Spec.Decode.readPasses (H h) (ps.map fun p =>
          (Png.Spec.Adam7.passWidth h.width p, Png.Spec.Adam7.passHeight h.height p)) data).map
          (acc.reverse ++ ·)
  | [], data, acc => by
    simp only [Png.Decoder.Decode.readPasses, Png.Spec.Decode.readPasses, List.map_nil,
      List.isEmpty_iff]
    split_ifs <;> simp
  | p :: ps, data, acc => by
    simp only [Png.Decoder.Decode.readPasses, Png.Spec.Decode.readPasses, List.map_cons,
      Png.Proofs.Adam7.decoder_pass_width_eq_spec, Png.Proofs.Adam7.decoder_pass_height_eq_spec,
      Png.Proofs.Header.decoder_row_bytes_eq_spec]
    by_cases hz :
        Png.Spec.Adam7.passWidth h.width p = 0 ∨ Png.Spec.Adam7.passHeight h.height p = 0
    · have hn : ¬ (0 < Png.Spec.Adam7.passWidth h.width p ∧
          0 < Png.Spec.Adam7.passHeight h.height p) := by omega
      rw [ite_eq_left hz, ite_eq_right hn, decoder_read_passes_eq_spec h ps data,
        Option.map_map]
      congr 1
      funext x
      simp
    · have hn : 0 < Png.Spec.Adam7.passWidth h.width p ∧
          0 < Png.Spec.Adam7.passHeight h.height p := by omega
      rw [ite_eq_right hz, ite_eq_left hn, ← decoder_pass_rows_eq_spec]
      cases Png.Decoder.Decode.passRows h _ _ _ with
      | none => rfl
      | some rows =>
        simp only [Option.map_some]
        rw [decoder_read_passes_eq_spec h ps, Option.map_map]
        congr 1
        funext x
        simp

/-! ## The samples of the image -/

/-- Without interlacing, the decoder's samples are those of the rows of its one pass. -/
theorem decoder_image_samples_of_method_eq_zero {h : Png.Decoder.Header.Header}
    (h0 : h.interlaceMethod = 0) (data : List UInt8) :
    Png.Decoder.Decode.imageSamples h data =
      (Png.Decoder.Decode.passRows h h.width h.height data).map List.flatten := by
  unfold Png.Decoder.Decode.imageSamples
  rw [ite_eq_left h0]
  cases Png.Decoder.Decode.passRows h h.width h.height data <;> rfl

/-- With interlacing, the decoder's samples are those of the rows of pixels that `deinterlace`
puts together from the seven passes. -/
theorem decoder_image_samples_of_method_ne_zero {h : Png.Decoder.Header.Header}
    (h0 : h.interlaceMethod ≠ 0) (data : List UInt8) :
    Png.Decoder.Decode.imageSamples h data =
      (Png.Decoder.Decode.readPasses h (List.range 7) data []).map fun passes =>
        (Png.Decoder.Adam7.deinterlace h.width h.height passes).flatMap List.flatten := by
  unfold Png.Decoder.Decode.imageSamples
  rw [ite_eq_right h0]
  cases Png.Decoder.Decode.readPasses h (List.range 7) data [] <;> rfl

/-- For a header within the bounds, the decoder's samples of the image data are the samples of
the spec's rows of pixels, row by row and pixel by pixel (`png-3.md §7.2`, `png-3.md §8.1`), or
both are `none`. -/
theorem decoder_image_samples_eq_spec (h : Png.Decoder.Header.Header) (hb : Bounds h)
    (data : List UInt8) :
    Png.Decoder.Decode.imageSamples h data =
      (Png.Spec.Decode.imageRows (H h) data).map fun rows => rows.flatten.flatten := by
  have him : (H h).interlaceMethod = h.interlaceMethod := rfl
  have hi := hb.interlace_le
  unfold Png.Spec.Decode.imageRows
  rw [him]
  by_cases h0 : h.interlaceMethod = 0
  · have h1 : ¬ h.interlaceMethod = 1 := by omega
    rw [decoder_image_samples_of_method_eq_zero h0, ite_eq_right h1,
      decoder_pass_rows_flatten_eq_spec]
    have hps : Png.Spec.Scanline.passSizes (H h) = [(h.width, h.height)] := by
      unfold Png.Spec.Scanline.passSizes
      rw [him, ite_eq_right h1]
      rfl
    rw [hps]
    simp only [Png.Spec.Decode.readPasses, hb.width_pos, hb.height_pos, and_self, ite_true]
    generalize hsize : h.height * (1 + (H h).rowBytes h.width) = size
    have hnone : data.length ≠ size →
        Png.Spec.Decode.passRows (H h) h.width h.height data = none := by
      intro hl
      unfold Png.Spec.Decode.passRows
      cases e : Png.Spec.Filter.unfilter _ _ _ data with
      | none => rfl
      | some rows => exact absurd ((length_eq_of_unfilter_eq_some e).trans hsize) hl
    by_cases hl : data.length = size
    · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
      cases Png.Spec.Decode.passRows (H h) h.width h.height data <;> simp
    · rw [hnone hl]
      by_cases hlt : data.length < size
      · rw [List.take_of_length_le (by omega), hnone hl]
        rfl
      · have hne : data.drop size ≠ [] := by
          simp only [ne_eq, List.drop_eq_nil_iff]
          omega
        cases Png.Spec.Decode.passRows (H h) h.width h.height (data.take size) <;> simp [hne]
  · have h1 : h.interlaceMethod = 1 := by omega
    rw [decoder_image_samples_of_method_ne_zero h0, ite_eq_left h1, decoder_read_passes_eq_spec]
    have hs : ((List.range 7).map fun p =>
        (Png.Spec.Adam7.passWidth h.width p, Png.Spec.Adam7.passHeight h.height p)) =
        Png.Spec.Decode.sevenPassSizes (H h) := rfl
    rw [hs]
    cases Png.Spec.Decode.readPasses (H h) (Png.Spec.Decode.sevenPassSizes (H h)) data with
    | none => rfl
    | some passes =>
      simp only [Option.map_some, List.reverse_nil, List.nil_append,
        Png.Proofs.Adam7.decoder_deinterlace_eq_spec, List.flatMap_def, List.flatten_flatten]
      rfl

end Png.Proofs.Decode.Image
