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
* `decoder_pass_sizes_eq_spec_of_le` and `decoder_data_size_eq_spec_of_le`: the passes that have
  scanlines, and the number of bytes the image data must have, for a header of interlace method
  0 or 1, the two methods of `png-3.md §11.2.1` and the only ones `Png.Decoder.Header.parse`
  accepts. The decoder keeps the passes of nonzero width and height with a `filterMap` where the
  spec filters the seven `(width, height)` (`filterMap_eq_filter_map`), and adds up
  `height * (1 + rowBytes width)` where the spec sums the list of the sizes of the scanlines
  (`foldl_eq_sum_flatMap`); the decoder's `rowBytes` is the spec's
  (`Png.Proofs.Header.decoder_row_bytes_eq_spec`).
* `decoder_unpack_row_eq_spec_of_mem`: the samples of a scanline at bit depth 1, 2, 4, 8 or 16,
  the depths of `png-3.md §11.2.1`, for every number of samples and every row, one too short for
  them included (`Png.Proofs.Adam7.Unpack`).

The module follows no C source: both sides are Lean definitions written from the standard, and
what is proved is that they agree, nothing about libpng.

## What is not here

`checks/proofs/adam7.lean` states `decoder_pass_sizes_eq_spec` and `decoder_data_size_eq_spec`
for every decoder header and `decoder_unpack_row_eq_spec` for every bit depth. The three are false
on values that no valid header has, where the two sides choose different values that nothing
reads:

* For an interlace method other than 0 and 1 (reserved, `png-3.md §8.1`), the decoder's
  `passSizes` takes the image to be interlaced (any method but 0) and the spec's takes it not to
  be (any method but 1). For a 3-by-3 header of colour type 0, bit depth 8 and interlace method
  2, the decoder has the passes `[(1, 1), (1, 1), (2, 1), (1, 2), (3, 1)]` and 15 bytes of image
  data, the spec `[(3, 3)]` and 12 bytes.
* For a bit depth other than 1, 2, 4, 8 and 16, the decoder's `unpackRow` gives no sample and the
  spec's gives `count` of them: `unpackRow 3 1 []` is `[]` for the decoder and `[0]` for the spec.

The theorems here state the three on the headers and the depths where they hold.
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

/-- For interlace method 0 or 1 (`png-3.md §11.2.1`), the decoder's passes with scanlines are the
spec's: the whole image for method 0, the non-empty passes of Adam7 for method 1
(`png-3.md §8.1`). -/
theorem decoder_pass_sizes_eq_spec_of_le (h : Png.Decoder.Header.Header)
    (hi : h.interlaceMethod ≤ 1) :
    Png.Decoder.Scanline.passSizes h = Png.Spec.Scanline.passSizes (toSpec h) := by
  unfold Png.Decoder.Scanline.passSizes Png.Spec.Scanline.passSizes
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
  · simp [toSpec, h0]
  · simp only [toSpec, h1, one_ne_zero, ↓reduceIte, decoder_pass_width_eq_spec,
      decoder_pass_height_eq_spec]
    exact filterMap_eq_filter_map _ _ _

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

/-- For interlace method 0 or 1 (`png-3.md §11.2.1`), the decoder's size of the image data is the
spec's: a filter type byte and `rowBytes width` bytes for each scanline of each pass
(`png-3.md §7.2`, `png-3.md §8.1`). -/
theorem decoder_data_size_eq_spec_of_le (h : Png.Decoder.Header.Header)
    (hi : h.interlaceMethod ≤ 1) :
    Png.Decoder.Scanline.dataSize h = Png.Spec.Scanline.dataSize (toSpec h) := by
  have e : Png.Decoder.Scanline.dataSize h = (Png.Decoder.Scanline.passSizes h).foldl
      (fun n s => n + s.2 * (1 + h.rowBytes s.1)) 0 := rfl
  rw [e, foldl_eq_sum_flatMap, decoder_pass_sizes_eq_spec_of_le h hi, Nat.zero_add,
    Png.Spec.Scanline.dataSize, Png.Spec.Scanline.rowSizes]
  simp only [decoder_row_bytes_eq_spec]

/-- At bit depth 1, 2, 4, 8 or 16 (`png-3.md §11.2.1`), the decoder reads the spec's samples from
a scanline (`png-3.md §7.2`), for every number of samples and every row. -/
theorem decoder_unpack_row_eq_spec_of_mem {depth : Nat} (hd : depth ∈ [1, 2, 4, 8, 16])
    (n : Nat) (row : List UInt8) :
    Png.Decoder.Scanline.unpackRow depth n row = Png.Spec.Scanline.unpackRow depth n row := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  unfold Png.Decoder.Scanline.unpackRow Png.Spec.Scanline.unpackRow
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · simp [Unpack.unpackBits_eq_map_sample (Or.inl rfl)]
  · simp [Unpack.unpackBits_eq_map_sample (Or.inr (Or.inl rfl))]
  · simp [Unpack.unpackBits_eq_map_sample (Or.inr (Or.inr rfl))]
  · simp [Unpack.unpackBytes_false_eq_map_sample]
  · simp [Unpack.unpackBytes_true_eq_map_sample]

end Png.Proofs.Adam7
