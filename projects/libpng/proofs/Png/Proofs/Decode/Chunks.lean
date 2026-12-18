import Png.Decoder.Decode
import Png.Spec.Decode
import Png.Proofs.Chunk
import Png.Proofs.Header

/-!
# Proofs: the decoder's reading of the retained chunks against the spec's

Steps 3 to 5 of the pipeline of `Png.Spec.Decode.decode` read the chunks that
`Sequence.effective` keeps: the header in the first IHDR chunk (`readHeader`), the palette and the
tRNS data of the PLTE and tRNS chunks (`colours`) and the data fields of the IDAT chunks
(`payloads`). `Png.Decoder.Decode` restates them over the decoder's `Chunk`, `Header` and
`Colours`, testing a chunk's type with `==` where the spec tests `=`. This module proves that the
two sides read the same, through `Png.Proofs.Chunk.toSpec` and `Png.Proofs.Header.toSpec`, for
every `Quirks` and every list of chunks, not only the lists `Sequence.effective` gives:

* `decoder_read_header_eq_spec`: the same IHDR chunk, the first of its type and not necessarily the
  head of the list, read into the same header (`png-3.md §11.2.1`,
  `Png.Proofs.Header.decoder_parse_eq_spec`). `List.find?_map` takes `toSpec` out of the search.
* `decoder_colours_eq_spec`: the same palette and tRNS data, or `none` on both sides
  (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`), by induction on the chunks with
  `Png.Proofs.Header.decoder_plte_eq_spec` and `Png.Proofs.Header.decoder_trns_eq_spec` for each
  PLTE and tRNS chunk. `coloursToSpec` maps the decoder's `Colours` to the spec's.
* `decoder_payloads_eq_spec`: the same IDAT data fields in the same order (`png-3.md §10.2`): the
  decoder's `filterMap` is the spec's `filter` then `map`.
* `Bounds.of_readHeader`: a header that `readHeader` gives has a width and a height from 1 to
  `2 ^ 31 - 1` (`png-3.md §11.2.1`: zero is an invalid value; `png-3.md §7.1`: a PNG four-byte
  unsigned integer is below `2 ^ 31`) and interlace method 0 or 1 (`png-3.md §11.2.1`). The rest of
  the proof needs those and nothing else of the header: `Png.Proofs.Decode` to pass the limits of
  `decodeWith`, `Png.Proofs.Decode.Image` to read the image data the same way.

The chunk types are the same bytes on both sides: the decoder's `ihdrType`, `plteType` and
`trnsType` are `Sequence.name "IHDR"`, `"PLTE"` and `"tRNS"` (`decoder_ihdr_type_eq_spec` and the
next two, by `cbv`, as `name` is a `String` function), and its `idatType` is the spec's `IDAT`.

## Edge cases

* A list without an IHDR chunk, or whose first IHDR chunk is not a valid header, has no header on
  either side; an unknown chunk before the IHDR chunk, which `Quirks.allowUnknownBeforeIhdr`
  keeps, is passed over on both.
* A PLTE or tRNS chunk that `Palette.plte` or `Palette.trns` rejects is `none` on both sides, one
  that it drops is as if absent on both, and a later chunk that is kept replaces an earlier one on
  both. A tRNS chunk is read against the palette kept before it, on both sides.
* An IDAT chunk with an empty data field gives an empty payload on both sides.

No C source is followed here: both sides are Lean definitions written from the standard, and what
is proved is that they agree, nothing about libpng.
-/

namespace Png.Proofs.Decode.Chunks

open Png.Spec (Quirks)

local notation "C" => Png.Proofs.Chunk.toSpec
local notation "H" => Png.Proofs.Header.toSpec

/-! ## Chunk types -/

/-- The decoder's IHDR type is the spec's (`png-3.md §11.2.1`). -/
theorem decoder_ihdr_type_eq_spec :
    Png.Decoder.Sequence.ihdrType = Png.Spec.Sequence.name "IHDR" := by
  cbv

/-- The decoder's PLTE type is the spec's (`png-3.md §11.2.2`). -/
theorem decoder_plte_type_eq_spec :
    Png.Decoder.Sequence.plteType = Png.Spec.Sequence.name "PLTE" := by
  cbv

/-- The decoder's tRNS type is the spec's (`png-3.md §11.3.1.1`). -/
theorem decoder_trns_type_eq_spec :
    Png.Decoder.Sequence.trnsType = Png.Spec.Sequence.name "tRNS" := by
  cbv

/-- The decoder's IDAT type is the spec's (`png-3.md §11.2.3`). -/
theorem decoder_idat_type_eq_spec : Png.Decoder.Chunk.idatType = Png.Spec.Chunk.IDAT :=
  rfl

/-- The decoder's test of a chunk's type, `==` on bytes, is the spec's `=` on the chunk's
`toSpec`. -/
theorem type_beq_eq_decide (c : Png.Decoder.Chunk.Chunk) (t : List UInt8) :
    (c.type == t) = decide ((C c).type = t) :=
  beq_eq_decide _ _

/-! ## The header -/

/-- The decoder finds the same IHDR chunk in the retained chunks as the spec, the first of its
type, and reads the same header from it (`png-3.md §11.2.1`), or neither finds one. -/
theorem decoder_read_header_eq_spec (kept : List Png.Decoder.Chunk.Chunk) :
    (Png.Decoder.Decode.readHeader kept).map H = Png.Spec.Decode.readHeader (kept.map C) := by
  unfold Png.Decoder.Decode.readHeader Png.Spec.Decode.readHeader
  rw [List.find?_map]
  have e : ((fun c : Png.Spec.Chunk.Chunk => decide (c.type = Png.Spec.Sequence.name "IHDR")) ∘
      C) = fun c => c.type == Png.Decoder.Sequence.ihdrType := by
    funext c
    rw [Function.comp_apply, type_beq_eq_decide, decoder_ihdr_type_eq_spec]
  rw [e]
  cases kept.find? (fun c => c.type == Png.Decoder.Sequence.ihdrType) with
  | none => rfl
  | some ihdr => exact Png.Proofs.Header.decoder_parse_eq_spec ihdr.data

/-- What the proof uses of a header that `Png.Decoder.Header.parse` gives: a width and a height
from 1 to `2 ^ 31 - 1` (`png-3.md §7.1`, `png-3.md §11.2.1`) and interlace method 0 or 1
(`png-3.md §11.2.1`). -/
structure Bounds (h : Png.Decoder.Header.Header) : Prop where
  /-- The width is not zero. -/
  width_pos : 0 < h.width
  /-- The width is a PNG four-byte unsigned integer. -/
  width_lt : h.width < 2 ^ 31
  /-- The height is not zero. -/
  height_pos : 0 < h.height
  /-- The height is a PNG four-byte unsigned integer. -/
  height_lt : h.height < 2 ^ 31
  /-- The interlace method is 0 (none) or 1 (Adam7). -/
  interlace_le : h.interlaceMethod ≤ 1

/-- A header that the decoder's IHDR parser gives is within the bounds. -/
theorem Bounds.of_parse {d : List UInt8} {h : Png.Decoder.Header.Header}
    (e : Png.Decoder.Header.parse d = some h) : Bounds h := by
  unfold Png.Decoder.Header.parse at e
  split at e
  · dsimp only at e
    split_ifs at e with hv
    obtain ⟨h1, h2, h3, h4, -, -, -, h8⟩ := hv
    cases e
    exact ⟨h1, h2, h3, h4, h8⟩
  · cases e

/-- A header that the decoder's `readHeader` gives is within the bounds. -/
theorem Bounds.of_readHeader {kept : List Png.Decoder.Chunk.Chunk}
    {h : Png.Decoder.Header.Header} (e : Png.Decoder.Decode.readHeader kept = some h) :
    Bounds h := by
  unfold Png.Decoder.Decode.readHeader at e
  split at e
  · exact Bounds.of_parse e
  · cases e

/-! ## The palette and the tRNS data -/

/-- The spec's palette and tRNS data with those of the decoder's: the two structures have the
same two fields, each copied unchanged. -/
def coloursToSpec (c : Png.Decoder.Decode.Colours) : Png.Spec.Decode.Colours :=
  { palette := c.palette, trns := c.trns }

/-- From the same palette and tRNS data so far, the decoder reads the same palette and tRNS data
from the retained chunks as the spec (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`), or both reject a
chunk, for every `Quirks` and header. -/
theorem decoder_colours_eq_spec (q : Quirks) (h : Png.Decoder.Header.Header) :
    ∀ (acc : Png.Decoder.Decode.Colours) (kept : List Png.Decoder.Chunk.Chunk),
      (Png.Decoder.Decode.colours q h acc kept).map coloursToSpec =
        Png.Spec.Decode.colours q (H h) (coloursToSpec acc) (kept.map C)
  | acc, [] => rfl
  | acc, c :: cs => by
    simp only [Png.Decoder.Decode.colours, Png.Spec.Decode.colours, List.map_cons,
      type_beq_eq_decide, decide_eq_true_eq, ← decoder_plte_type_eq_spec,
      ← decoder_trns_type_eq_spec]
    have htype : (C c).type = c.type := rfl
    have hdata : (C c).data = c.data := rfl
    have hpal : (coloursToSpec acc).palette = acc.palette := rfl
    rw [htype, hdata, hpal]
    split_ifs
    · rw [← Png.Proofs.Header.decoder_plte_eq_spec]
      cases Png.Decoder.Palette.plte q h c.data with
      | keep p => exact decoder_colours_eq_spec q h _ cs
      | drop => exact decoder_colours_eq_spec q h _ cs
      | reject => rfl
    · rw [← Png.Proofs.Header.decoder_trns_eq_spec]
      cases Png.Decoder.Palette.trns q h (acc.palette.getD []) c.data with
      | keep t => exact decoder_colours_eq_spec q h _ cs
      | drop => exact decoder_colours_eq_spec q h _ cs
      | reject => rfl
    · exact decoder_colours_eq_spec q h _ cs

/-! ## The IDAT data -/

/-- The decoder takes the same data fields of IDAT chunks from the retained chunks as the spec,
in the same order (`png-3.md §10.2`). -/
theorem decoder_payloads_eq_spec (kept : List Png.Decoder.Chunk.Chunk) :
    Png.Decoder.Decode.payloads kept = Png.Spec.Decode.payloads (kept.map C) := by
  induction kept with
  | nil => rfl
  | cons c cs ih =>
    simp only [Png.Decoder.Decode.payloads, Png.Spec.Decode.payloads, List.filterMap_cons,
      List.map_cons, List.filter_cons] at *
    rw [ih, type_beq_eq_decide, decoder_idat_type_eq_spec]
    by_cases hd : (C c).type = Png.Spec.Chunk.IDAT
    · simp only [hd, decide_true, ite_true, List.map_cons]
      rfl
    · simp only [hd, decide_false, Bool.false_eq_true, ite_false]

end Png.Proofs.Decode.Chunks
