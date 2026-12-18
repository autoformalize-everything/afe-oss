import Png.Decoder.Adam7
import Png.Decoder.Scanline
import Png.Spec.Adam7
import Png.Spec.Scanline
import Png.Proofs.Header
import Png.Proofs.Adam7.Deinterlace
import Png.Proofs.Adam7.Unpack

/-!
# Proofs: the decoder's Adam7 and scanline layout against the spec's

`Png.Decoder.Adam7` and `Png.Decoder.Scanline` restate `Png.Spec.Adam7` and `Png.Spec.Scanline`
the way an executable wants them: the image put back together by writing each pixel of each pass
into arrays, the passes that have scanlines picked by a `filterMap`, the size of the image data
added up by a fold, and the samples read by loops over the bytes. This module proves that the two
sides agree (`png-3.md §8.1`, `png-3.md §7.2`):

* `decoder_pass_params_eq_spec`, `decoder_pass_width_eq_spec`, `decoder_pass_height_eq_spec`
  and `decoder_position_eq_spec`: the start and step of each pass, the size of its reduced image
  and the position of its pixels, for every pass number, 7 and above included, and every image
  size. The two sides have the same table and the same formulas.
* `decoder_deinterlace_eq_spec`: the decoder's `deinterlace`, which writes the pixels of the
  passes into arrays where the spec reads each pixel of the image from its pass, gives the spec's
  image, for every pixel type, image size and list of passes, passes with missing or extra rows
  or pixels and lists of other than seven passes included.
  `decoder_deinterlace_eq_foldl` turns the decoder's three `for` loops in `Id` into folds, and
  `Png.Proofs.Adam7.Deinterlace` proves that the folds put each pixel of each pass at its
  position, every other position keeping `default`.
* `decoder_pass_sizes_eq_spec` and `decoder_data_size_eq_spec` apply to every header through
  `Png.Proofs.Header.toSpec`. For method 1, the decoder keeps the passes of nonzero width and
  height with a `filterMap` (`filterMap_eq_filter_map`). Both sides use one pass for every other
  method, including the values reserved by `png-3.md §8.1`. The decoder sums
  `height * (1 + rowBytes width)` for each pass, which counts a filter type byte and the packed
  bytes for each scanline (`foldl_eq_sum_flatMap`, `png-3.md §7.2`, `png-3.md §9.1`).
* `decoder_unpack_row_eq_spec` applies to every bit depth, sample count and row, including short
  rows. `Png.Proofs.Adam7.Unpack` handles the byte loops for the five depths of `png-3.md §11.2.1`.
  At other depths both sides read two bytes from depth 16 on, one byte from depth 8 through 15,
  and use the same formula below 8.

The decoder and spec are both written from the PNG standard.
-/

namespace Png.Proofs.Adam7

open Png.Proofs.Header (toSpec decoder_row_bytes_eq_spec)

/-! ## Pass geometry -/

/-- The decoder's pass parameters are the spec's (`png-3.md §8.1`), all zeros for a pass number
of 7 or more on both sides. -/
theorem decoder_pass_params_eq_spec (p : Nat) :
    Png.Decoder.Adam7.passParams p = Png.Spec.Adam7.passParams p := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | p <;> rfl

/-- The decoder's width of the reduced image of a pass is the spec's. -/
theorem decoder_pass_width_eq_spec (w p : Nat) :
    Png.Decoder.Adam7.passWidth w p = Png.Spec.Adam7.passWidth w p := by
  simp only [Png.Decoder.Adam7.passWidth, Png.Spec.Adam7.passWidth, decoder_pass_params_eq_spec]

/-- The decoder's height of the reduced image of a pass is the spec's. -/
theorem decoder_pass_height_eq_spec (h p : Nat) :
    Png.Decoder.Adam7.passHeight h p = Png.Spec.Adam7.passHeight h p := by
  simp only [Png.Decoder.Adam7.passHeight, Png.Spec.Adam7.passHeight,
    decoder_pass_params_eq_spec]

/-- The decoder puts pixel `i` of row `j` of a pass where the spec does. -/
theorem decoder_position_eq_spec (p i j : Nat) :
    Png.Decoder.Adam7.position p i j = Png.Spec.Adam7.position p i j := by
  simp only [Png.Decoder.Adam7.position, Png.Spec.Adam7.position, decoder_pass_params_eq_spec]

/-! ## De-interlacing -/

/-- The decoder's `deinterlace` is the fold of `Deinterlace.passStep` over the passes, from
`height` rows of `width` copies of `default`: its loops over the passes, the rows of a pass and
the pixels of a row are folds in `Id`, and `Array.set!` is `Array.modify` with a constant. -/
theorem decoder_deinterlace_eq_foldl {α : Type} [Inhabited α] (width height : Nat)
    (passes : List (List (List α))) :
    Png.Decoder.Adam7.deinterlace width height passes =
      (passes.foldl (Deinterlace.passStep width height)
        (Array.replicate height (Array.replicate width default), 0)).1.toList.map
          Array.toList := by
  unfold Png.Decoder.Adam7.deinterlace Deinterlace.passStep Deinterlace.writePass
    Deinterlace.stridedModify
  simp only [List.forIn_pure_yield_eq_foldl, map_pure, Id.run_pure, Deinterlace.ite_pure_yield,
    bind_pure_comp, decoder_pass_params_eq_spec, decoder_pass_width_eq_spec,
    decoder_pass_height_eq_spec, Deinterlace.set!_eq_modify]

/-- The decoder's linear-time `deinterlace` gives the spec's image (`png-3.md §8.1`), for every
pixel type, image size and list of passes. -/
theorem decoder_deinterlace_eq_spec {α : Type} [Inhabited α] (width height : Nat)
    (passes : List (List (List α))) :
    Png.Decoder.Adam7.deinterlace width height passes =
      Png.Spec.Adam7.deinterlace width height passes := by
  rw [decoder_deinterlace_eq_foldl, Deinterlace.foldl_passStep_eq_spec]

/-! ## Scanline layout -/

/-- Keeping `(f p, g p)` when neither is 0, with a `filterMap`, is filtering the pairs with both
positive. -/
theorem filterMap_eq_filter_map (f g : Nat → Nat) : ∀ l : List Nat,
    l.filterMap (fun p => if f p = 0 ∨ g p = 0 then none else some (f p, g p)) =
      (l.map fun p => (f p, g p)).filter fun s => 0 < s.1 && 0 < s.2
  | [] => rfl
  | p :: l => by
    rw [List.filterMap_cons, List.map_cons, List.filter_cons, filterMap_eq_filter_map f g l]
    by_cases h : f p = 0 ∨ g p = 0
    · have h' : ¬ (0 < f p ∧ 0 < g p) := by omega
      simp [h, h']
    · have h' : 0 < f p ∧ 0 < g p := by omega
      simp [h, h']

/-- The decoder selects the same passes as the spec for every header. Method 1 uses the non-empty
passes of Adam7 (`png-3.md §8.1`), and every other method uses the whole image as one pass. -/
theorem decoder_pass_sizes_eq_spec (h : Png.Decoder.Header.Header) :
    Png.Decoder.Scanline.passSizes h = Png.Spec.Scanline.passSizes (toSpec h) := by
  dsimp only [Png.Decoder.Scanline.passSizes, Png.Spec.Scanline.passSizes, toSpec]
  simp only [decoder_pass_width_eq_spec, decoder_pass_height_eq_spec, filterMap_eq_filter_map]

/-- Adding up `height * (1 + r width)` over passes is summing their scanlines of `1 + r width`
bytes each. -/
theorem foldl_eq_sum_flatMap (r : Nat → Nat) : ∀ (l : List (Nat × Nat)) (a : Nat),
    l.foldl (fun n s => n + s.2 * (1 + r s.1)) a =
      a + (l.flatMap fun s => List.replicate s.2 (1 + r s.1)).sum
  | [], a => by simp
  | s :: l, a => by
    rw [List.foldl_cons, foldl_eq_sum_flatMap r l, List.flatMap_cons, List.sum_append,
      List.sum_replicate, smul_eq_mul]
    omega

/-- For every header, the decoder counts the same number of decompressed bytes as the spec.
Each scanline of each pass contributes a filter type byte and the packed row bytes
(`png-3.md §7.2`, `png-3.md §8.1`, `png-3.md §9.1`). -/
theorem decoder_data_size_eq_spec (h : Png.Decoder.Header.Header) :
    Png.Decoder.Scanline.dataSize h = Png.Spec.Scanline.dataSize (toSpec h) := by
  have e : Png.Decoder.Scanline.dataSize h = (Png.Decoder.Scanline.passSizes h).foldl
      (fun n s => n + s.2 * (1 + h.rowBytes s.1)) 0 := rfl
  rw [e, foldl_eq_sum_flatMap, decoder_pass_sizes_eq_spec, Nat.zero_add,
    Png.Spec.Scanline.dataSize, Png.Spec.Scanline.rowSizes]
  simp only [decoder_row_bytes_eq_spec]

/-- The decoder reads the spec's scanline samples (`png-3.md §7.2`) for every bit depth, sample
count and row. -/
theorem decoder_unpack_row_eq_spec (depth n : Nat) (row : List UInt8) :
    Png.Decoder.Scanline.unpackRow depth n row = Png.Spec.Scanline.unpackRow depth n row := by
  unfold Png.Decoder.Scanline.unpackRow Png.Spec.Scanline.unpackRow
  split_ifs with hBits hWide hByte
  · simp only [Unpack.unpackBits_eq_map_sample hBits, List.reverse_nil, List.nil_append]
  · rw [Unpack.unpackBytes_true_eq_map_sample, List.reverse_nil, List.nil_append]
    apply List.map_congr_left
    intro i _
    simp [Png.Spec.Scanline.sample, hWide]
  · rw [Unpack.unpackBytes_false_eq_map_sample, List.reverse_nil, List.nil_append]
    apply List.map_congr_left
    intro i _
    simp [Png.Spec.Scanline.sample, hWide, hByte]
  · apply List.map_congr_left
    intro i _
    simp [Png.Spec.Scanline.sample, hWide, hByte]

end Png.Proofs.Adam7
