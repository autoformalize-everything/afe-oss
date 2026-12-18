import Png.Decoder.Decode
import Png.Spec.Decode
import Png.Proofs.Chunk
import Png.Proofs.Sequence
import Png.Proofs.Header
import Png.Proofs.Zlib
import Png.Proofs.Decode.Chunks
import Png.Proofs.Decode.Image

/-!
# Proofs: the decoder decodes what the spec says

The theorem the three layers exist for: for every `Quirks`, every abstract inflate and every input,
the executable decoder `Png.Decoder.Decode.decodeWith`, with limits that no header exceeds, decodes
exactly what `Png.Spec.Decode.decode` says, the spec with libpng's order of the checks of one chunk
(`Png.Spec.Sequence.CheckOrder.libpng`).

* `decoder_decode_with_eq_spec`: the two are both `none` or the same image, through `toSpec`.
* `decoder_encode_decode_with_eq_spec`: so they have the same canonical encoding, which is how the
  harnesses compare them (`docs/PLAN.md`, "How the decoder and the oracle meet"); the two
  `encode`s agree through `toSpec` (`decoder_encode_eq_spec`).
* `decode_with_eq_filter`: with smaller limits, `decodeWith` is the same decode with the images
  that exceed them made `none`.
* `decode_eq_decode_with_of_small`: so `Png.Decoder.Decode.decode`, with libpng's limits, is the
  decode above on every input whose image is within them, or that has no image, and
  `decoder_encode_decode_eq_spec_of_small` states the first theorem for it: on every input a libpng
  with its default limits accepts, the decoder the harness runs decodes what the spec says.

## The proof

`decodeWith` and the spec's `decode` are the same pipeline of `Option` binds, a stage at a time
(`Png.Spec.Decode`, "The pipeline"). `decoder_decode_with_eq_spec` walks down both, at each stage
rewriting the spec's call as the decoder's through that stage's lemma and splitting on the
decoder's result: `none` ends both sides, and `some` goes on to the next stage.

1. `Chunk.parse`: `Png.Proofs.Chunk.decoder_parse_eq_spec`.
2. `Sequence.effective`: `Png.Proofs.Sequence.decoder_effective_eq_spec`, the spec's in
   `CheckOrder.libpng`.
3. `readHeader`: `Png.Proofs.Decode.Chunks.decoder_read_header_eq_spec`. The decoder then checks
   the header against its limits, `2147483647` columns and rows here, which a header that
   `Png.Decoder.Header.parse` gives meets, its width and height being below `2 ^ 31`
   (`png-3.md §7.1`, `Png.Proofs.Decode.Chunks.Bounds`).
4. `colours`, and the test that an indexed image has a palette (`png-3.md §11.2.2`):
   `Png.Proofs.Decode.Chunks.decoder_colours_eq_spec`. The decoder's test is a `Bool` (`!=`, `||`),
   the spec's a proposition (`≠`, `∨`), and `simp` turns the one into the other.
5. `Zlib.decompress`: `Png.Proofs.Zlib.decoder_decompress_eq_spec`, its arguments being the
   spec's: the sizes of the scanlines (`Png.Proofs.Decode.Image.decoder_row_sizes_eq_spec`), the
   room of a call after the last row (`Png.Proofs.Header.decoder_row_bytes_eq_spec`) and the IDAT
   data fields (`Png.Proofs.Decode.Chunks.decoder_payloads_eq_spec`).
6. `imageSamples` against `imageRows`: `Png.Proofs.Decode.Image.decoder_image_samples_eq_spec`, the
   decoder's samples being the spec's rows of pixels flattened, as the spec's `decode` flattens
   them.
7. The test of the palette indexes (`png-3.md §11.2.2`): the decoder's `List.all` is the spec's
   `∀ s ∈ samples`, and its `(a || b) || c` the spec's `a ∨ (b ∨ c)`. The image is then the
   spec's but for `interlaced`, which the decoder computes as `interlaceMethod != 0` and the spec
   as `interlaceMethod = 1`: the same for methods 0 and 1, the only ones a header has
   (`png-3.md §11.2.1`).

## The limits

`Png.Decoder.Decode.Limits.libpng` is libpng's default user limits, `PNG_USER_WIDTH_MAX` and
`PNG_USER_HEIGHT_MAX` (`png.c:276-277`), 1,000,000 in the default `pnglibconf.h`. In the
progressive reader (`png_process_data`), as `Png.Decoder.Decode` says, `png_handle_IHDR` has
`png_set_IHDR` validate the header (`pngrutil.c:975-976`), and its `png_check_IHDR`
(`pngset.c:453-455`) makes a width or a height above them an invalid IHDR (`png.c:2012-2019`,
`png.c:2034-2041`, `png.c:2121`). They are not the spec's: the standard bounds an image by the
four-byte integers of its header only (`png-3.md §7.1`). `decodeWith` checks its limits right
after reading the header, and the image it returns has the header's width and height. So with
limits `l` no larger than `l₀`, a header that fails `l` fails `l₀` too or leads to an image that
exceeds `l` (`decode_with_eq_filter`). The guard of the limits is the only step at which the two
decodes differ; `guard_bind_eq_filter` states that step on its own.

## Edge cases

* Every input is covered, whichever stage rejects it: from that stage on both sides are `none`.
* No header exceeds limits of `2147483647` columns and rows, so the guard of `decodeWith` never
  rejects a header there. Under libpng's limits a width or a height of exactly 1,000,000 is within
  them, as in libpng, which rejects only a larger one (`png.c:2012`, `png.c:2034`).
* An input that the decode with the large limits rejects satisfies the hypothesis of
  `decode_eq_decode_with_of_small`, and `decode` rejects it too.

## Choices

* `toSpec` copies the eight fields of the decoder's `Image` into the spec's: the two structures
  have the same fields of the same types, and the two `encode`s are written alike.
  `decoder_decode_with_eq_spec`, through `toSpec`, is the stronger statement;
  `decoder_encode_decode_with_eq_spec`, through the encodings, is the one that
  `checks/proofs/decode.lean` asks for.
* The hypothesis of `decode_eq_decode_with_of_small` is about the outcome of the decode with the
  large limits (every image it gives is within 1,000,000 columns and rows), not about the header,
  which an input rejected before its IHDR chunk is read does not have.
* Resource use is not part of the statements: both functions are mathematical, and what the
  decoder allocates for a header that claims 1,000,000 by 1,000,000 pixels is a matter for tests
  (`Png.Decoder.Decode`, "Memory").

No C source is followed here: both sides are Lean definitions written from the standard, and what
is proved is that they agree. The C lines above say where libpng's limits come from, which
`Png.Decoder.Decode` follows.
-/

namespace Png.Proofs.Decode

open Png.Spec (Quirks)
open Png.Proofs.Decode.Chunks (Bounds coloursToSpec)

local notation "C" => Png.Proofs.Chunk.toSpec
local notation "H" => Png.Proofs.Header.toSpec

/-! ## The decoded image and its encoding -/

/-- The spec's decoded image with the fields of a decoder's: the two structures have the same
eight fields, each copied unchanged. -/
def toSpec (img : Png.Decoder.Outcome.Image) : Png.Spec.Outcome.Image where
  width := img.width
  height := img.height
  bitDepth := img.bitDepth
  colorType := img.colorType
  interlaced := img.interlaced
  palette := img.palette
  trns := img.trns
  samples := img.samples

/-- The decoder's canonical encoding of an outcome is the spec's of the outcome through `toSpec`
(`docs/PLAN.md`, "How the decoder and the oracle meet"). -/
theorem decoder_encode_eq_spec (o : Option Png.Decoder.Outcome.Image) :
    Png.Decoder.Outcome.encode o = Png.Spec.Outcome.encode (o.map toSpec) := by
  cases o <;> rfl

/-! ## The decoder meets the spec -/

/-- With limits that no header exceeds, the decoder decodes every input as the spec does with
libpng's order of the checks of one chunk, for every `Quirks` and every inflate: both reject it,
or both decode it to the same image. -/
theorem decoder_decode_with_eq_spec (i : Png.Decoder.Zlib.Inflate) (q : Quirks)
    (x : List UInt8) :
    (Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x).map toSpec =
      Png.Spec.Decode.decode .libpng (Png.Proofs.Zlib.toSpec i) q x := by
  unfold Png.Decoder.Decode.decodeWith Png.Spec.Decode.decode
  simp only [Option.bind_eq_bind]
  -- 1. The chunks.
  rw [← Png.Proofs.Chunk.decoder_parse_eq_spec]
  cases Png.Decoder.Chunk.parse q x with
  | none => rfl
  | some chunks =>
  simp only [Option.map_some, Option.bind_some]
  -- 2. The chunks that take part in decoding.
  rw [← Png.Proofs.Sequence.decoder_effective_eq_spec]
  cases Png.Decoder.Sequence.effective q chunks with
  | none => rfl
  | some kept =>
  simp only [Option.map_some, Option.bind_some]
  -- 3. The header, and the decoder's limits, which it meets.
  rw [← Png.Proofs.Decode.Chunks.decoder_read_header_eq_spec]
  cases hh : Png.Decoder.Decode.readHeader kept with
  | none => rfl
  | some h =>
  have hb := Bounds.of_readHeader hh
  have hlim : h.width ≤ 2147483647 ∧ h.height ≤ 2147483647 :=
    ⟨by have := hb.width_lt; omega, by have := hb.height_lt; omega⟩
  simp only [Option.map_some, Option.bind_some, guard, hlim, and_self, ite_true, Option.pure_def]
  -- 4 and 5. The palette and the tRNS data; the arguments of `decompress`.
  have hcol : Png.Spec.Decode.colours q (H h) {} (kept.map C) =
      (Png.Decoder.Decode.colours q h {} kept).map coloursToSpec :=
    (Png.Proofs.Decode.Chunks.decoder_colours_eq_spec q h {} kept).symm
  have hct : (H h).colorType = h.colorType := rfl
  have hwd : (H h).width = h.width := rfl
  rw [hcol, hct, hwd, ← Png.Proofs.Decode.Image.decoder_row_sizes_eq_spec,
    ← Png.Proofs.Decode.Chunks.decoder_payloads_eq_spec,
    ← Png.Proofs.Header.decoder_row_bytes_eq_spec, ← Png.Proofs.Zlib.decoder_decompress_eq_spec]
  cases Png.Decoder.Decode.colours q h {} kept with
  | none => rfl
  | some col =>
  have hpal : (coloursToSpec col).palette = col.palette := rfl
  have htrns : (coloursToSpec col).trns = col.trns := rfl
  simp only [Option.map_some, Option.bind_some, hpal, htrns, bne_iff_ne, ne_eq, Bool.or_eq_true]
  by_cases hp : ¬h.colorType = 3 ∨ col.palette.isSome = true
  swap
  · simp only [hp, ite_false]
    rfl
  simp only [hp, ite_true, Option.bind_some]
  cases Png.Decoder.Zlib.decompress q i (Png.Decoder.Decode.rowSizes h) (1 + h.rowBytes h.width)
      (Png.Decoder.Decode.payloads kept) with
  | none => rfl
  | some data =>
  simp only [Option.bind_some]
  -- 6. The samples.
  rw [Png.Proofs.Decode.Image.decoder_image_samples_eq_spec h hb]
  cases Png.Spec.Decode.imageRows (H h) data with
  | none => rfl
  | some rows =>
  -- 7. The palette indexes, and the image.
  simp only [Option.map_some, Option.bind_some, List.all_eq_true, decide_eq_true_eq, or_assoc]
  by_cases hq : ¬h.colorType = 3 ∨ q.allowIndexBeyondPalette = true ∨
      ∀ s ∈ rows.flatten.flatten, s < (col.palette.getD []).length
  swap
  · simp only [hq, ite_false]
    rfl
  simp only [hq, ite_true, Option.bind_some, Option.map_some]
  have hint : (h.interlaceMethod != 0) = decide ((H h).interlaceMethod = 1) := by
    show (h.interlaceMethod != 0) = decide (h.interlaceMethod = 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb.interlace_le with h0 | h1 <;> simp [*]
  simp only [toSpec, hint]
  rfl

/-- With limits that no header exceeds, the decoder's outcome of every input has the canonical
encoding of the spec's, with libpng's order of the checks of one chunk, for every `Quirks` and
every inflate. -/
theorem decoder_encode_decode_with_eq_spec (i : Png.Decoder.Zlib.Inflate) (q : Quirks)
    (x : List UInt8) :
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x) =
      Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng (Png.Proofs.Zlib.toSpec i) q x) := by
  rw [decoder_encode_eq_spec, decoder_decode_with_eq_spec]

/-! ## The limits -/

/-- A guard on `P` before `R` is a guard on a weaker `P₀` before `R` with the outcomes of `R`
kept only where `p` holds, when `p` holds of an outcome of `R` exactly when `P` does. -/
theorem guard_bind_eq_filter {α : Type} {P P₀ : Prop} [Decidable P] [Decidable P₀]
    (hP : P → P₀) (p : α → Bool) (R : Option α) (hR : ∀ a, R = some a → (p a = true ↔ P)) :
    ((guard P : Option Unit).bind fun _ => R) =
      ((guard P₀ : Option Unit).bind fun _ => R).filter p := by
  by_cases h : P
  · simp only [guard, h, hP h, ite_true, Option.pure_def, Option.bind_some]
    cases hr : R with
    | none => rfl
    | some a => rw [Option.filter_some, ite_eq_left ((hR a hr).mpr h)]
  · simp only [guard, h, ite_false, Option.failure_eq_none, Option.bind_none]
    by_cases h₀ : P₀
    · simp only [h₀, ite_true, Option.pure_def, Option.bind_some]
      cases hr : R with
      | none => rfl
      | some a => rw [Option.filter_some, ite_eq_right fun hp => h ((hR a hr).mp hp)]
    · simp only [h₀, ite_false, Option.bind_none, Option.filter_none]

/-- With limits `l` no larger than `l₀`, the decoder decodes an input as with `l₀`, except that an
image wider or higher than `l` allows is `none`. -/
theorem decode_with_eq_filter {l l₀ : Png.Decoder.Decode.Limits}
    (hw : l.maxWidth ≤ l₀.maxWidth) (hh : l.maxHeight ≤ l₀.maxHeight)
    (i : Png.Decoder.Zlib.Inflate) (q : Quirks) (x : List UInt8) :
    Png.Decoder.Decode.decodeWith l i q x =
      (Png.Decoder.Decode.decodeWith l₀ i q x).filter fun img =>
        decide (img.width ≤ l.maxWidth ∧ img.height ≤ l.maxHeight) := by
  unfold Png.Decoder.Decode.decodeWith
  simp only [Option.bind_eq_bind]
  cases Png.Decoder.Chunk.parse q x with
  | none => rfl
  | some chunks =>
  simp only [Option.bind_some]
  cases Png.Decoder.Sequence.effective q chunks with
  | none => rfl
  | some kept =>
  simp only [Option.bind_some]
  cases Png.Decoder.Decode.readHeader kept with
  | none => rfl
  | some h =>
  simp only [Option.bind_some]
  refine guard_bind_eq_filter (fun hl => ⟨hl.1.trans hw, hl.2.trans hh⟩) _ _ ?_
  -- What follows the guard gives an image of the header's width and height, or none.
  intro img e
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some_inj] at e
  obtain ⟨col, -, -, -, data, -, samples, -, -, -, rfl⟩ := e
  simp

/-- On every input whose decode with limits that no header exceeds is an image of at most
1,000,000 columns and rows, or no image, the decoder with libpng's limits decodes the same. -/
theorem decode_eq_decode_with_of_small (i : Png.Decoder.Zlib.Inflate) (q : Quirks)
    (x : List UInt8)
    (hsmall : ∀ img, Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x = some img →
      img.width ≤ 1000000 ∧ img.height ≤ 1000000) :
    Png.Decoder.Decode.decode i q x =
      Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x := by
  rw [Png.Decoder.Decode.decode, decode_with_eq_filter (l₀ := ⟨2147483647, 2147483647⟩)
    (by decide) (by decide)]
  cases e : Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x with
  | none => rfl
  | some img =>
    have hs := hsmall img e
    simp only [Option.filter_some, Png.Decoder.Decode.Limits.libpng, hs, and_self, decide_true,
      ite_true]

/-- On every input as in `decode_eq_decode_with_of_small`, the outcome of the decoder with
libpng's limits has the canonical encoding of the spec's, with libpng's order of the checks of
one chunk, for every `Quirks` and every inflate. -/
theorem decoder_encode_decode_eq_spec_of_small (i : Png.Decoder.Zlib.Inflate) (q : Quirks)
    (x : List UInt8)
    (hsmall : ∀ img, Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x = some img →
      img.width ≤ 1000000 ∧ img.height ≤ 1000000) :
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decode i q x) =
      Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng (Png.Proofs.Zlib.toSpec i) q x) := by
  rw [decode_eq_decode_with_of_small i q x hsmall, decoder_encode_decode_with_eq_spec]

end Png.Proofs.Decode
