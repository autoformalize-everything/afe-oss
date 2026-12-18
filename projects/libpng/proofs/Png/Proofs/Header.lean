import Png.Decoder.Header
import Png.Decoder.Palette
import Png.Spec.Header
import Png.Spec.Palette

/-!
# Proofs: the decoder's image header, PLTE, tRNS and bKGD against the spec's

`Png.Decoder.Header` and `Png.Decoder.Palette` restate `Png.Spec.Header` and `Png.Spec.Palette`
the way an executable wants them: Boolean tests in place of list membership, a bitwise mask in
place of `%`, loops that collect into an `Array`. The decoder imports no spec module but
`Png.Spec.Quirks`, so it has its own `Header` and `Disposition`, with the spec's fields and
constructors; `Rgb` is `UInt8 × UInt8 × UInt8` on both sides. This module maps the two types to
the spec's (`toSpec`, `dispositionToSpec`) and proves that the two sides agree, for every
`Quirks`, every decoder header and every data field:

* `decoder_parse_eq_spec`: the decoder's IHDR parser accepts exactly the payloads the spec's
  accepts, and reads the same header from them (`png-3.md §11.2.1`): the same 13-byte pattern,
  the same big-endian dimensions (`png-3.md §7.1`, `decoder_uint32_eq_spec`) and the same
  Table 12 (`decoder_validDepth_eq_spec`).
* `decoder_channels_eq_spec`, `decoder_bits_per_pixel_eq_spec` and `decoder_row_bytes_eq_spec`:
  the samples per pixel (`png-3.md §11.2.1`, Table 12), the bits per pixel and the bytes of a
  scanline (`png-3.md §7.2`: pixels packed with no wasted bits, scanlines beginning on byte
  boundaries) of a header. They hold for a header that `parse` never gives too: for a colour
  type other than 0, 2, 3, 4 and 6, both sides count four samples per pixel.
* `decoder_plte_eq_spec`: the same disposition of a PLTE chunk (`png-3.md §11.2.2`) and, when
  the chunk is kept, the same palette. The decoder tests the colour type with `if`s where the
  spec matches on it, and for colour types 2 and 6 it tests an empty chunk before the length
  rule where the spec tests it after (0 is divisible by 3 and not above 768, so an empty chunk
  passes that rule); the tests on the chunk length and on `2 ^ bitDepth` come out the same. A
  colour type other than 0, 2, 3, 4 and 6 is `reject` on both sides. The decoder's `triples`
  collects the first `n` of the spec's `entries` (`decoder_triples_eq_spec`, with
  `spec_entries_length`).
* `decoder_trns_eq_spec`: the same disposition of a tRNS chunk (`png-3.md §11.3.1.1`), keeping
  the same bytes. Below 16 bits the decoder masks a sample with `&&& (2 ^ d - 1)`, from 16 bits
  on it leaves it alone, and the spec takes it modulo `2 ^ d` at every depth, which from 16 bits
  on changes nothing (`decoder_maskSample_eq_spec`). The spec's `maskSamples` keeps a lone last
  byte and the decoder's drops it, so `decoder_maskSamples_eq_spec` is stated for whole
  samples: a kept grey or RGB tRNS chunk has 2 or 6 bytes.
* `decoder_bkgd_eq_spec`: the decoder keeps a bKGD chunk (`png-3.md §11.3.4.1`) exactly when
  the spec does. The decoder's `samplesInRange` is the spec's range test on `samples`
  (`decoder_samplesInRange_eq_spec`); a colour type other than 0, 2, 3, 4 and 6 is `false` on
  both sides.

The module follows no C source: both sides are Lean definitions written from the standard, and
what is proved is that they agree, nothing about libpng.

## Choices

* `toSpec` copies each of the seven fields and does nothing else, and `dispositionToSpec` maps
  each constructor to the spec's of the same name: later proofs about a header or a disposition
  go through them. `toSpec` returns `Png.Spec.Header`, the spec's structure, which the spec
  declares in `namespace Png.Spec` so that no declaration is `Png.Spec.Header.Header`.
* The statements quantify over every decoder header, not only the ones `parse` gives, so that a
  later proof needs no hypothesis on the colour type. For a colour type outside the five the
  decoder's catch-all cases are the spec's (`Png.Decoder.Header.Header.channels` counts four
  samples, `Png.Decoder.Palette.plte` rejects, `Png.Decoder.Palette.bkgd` is `false`), and
  `trns` is `reject` or `drop` on both sides.
* The loops that collect the palette, the tRNS samples and the bKGD samples are proved equal to
  the spec's list functions by induction on the chunk data (`decoder_triples_eq_spec`,
  `decoder_maskSamples_eq_spec`, `decoder_samplesInRange_eq_spec`). The statements about the
  chunks and the samples per pixel are then proved by cases on the colour type, each number up
  to the largest one the definitions name and one case for all larger ones, and for a chunk by
  cases on the tests of its length, which are arithmetic on `d.length` and `2 ^ bitDepth` that
  `omega` decides.

## Edge cases

* A header that `parse` never gives (a colour type outside the five, any bit depth or method) is
  covered by the sizes and the three chunk statements.
* An empty PLTE chunk, one longer than 768 bytes and one whose length is not divisible by 3 are
  covered, for each colour type and `Quirks`; so is a palette of more than `2 ^ bitDepth`
  entries in an indexed image, which `truncatePalette` cuts and `strict` rejects.
* A tRNS or bKGD data field of any length is covered. `decoder_maskSamples_eq_spec` alone
  needs whole samples, which every grey or RGB tRNS chunk the decoder keeps has, with its 2 or 6
  bytes.
-/

namespace Png.Proofs.Header

open Png.Spec (Quirks)

/-- The spec's image header with the fields of a decoder header (`png-3.md §11.2.1`): the two
structures have the same seven `Nat` fields, and each is copied unchanged. -/
def toSpec (h : Png.Decoder.Header.Header) : Png.Spec.Header where
  width := h.width
  height := h.height
  bitDepth := h.bitDepth
  colorType := h.colorType
  compressionMethod := h.compressionMethod
  filterMethod := h.filterMethod
  interlaceMethod := h.interlaceMethod

/-- The spec's disposition of a chunk with the constructor of a decoder disposition, and for
`keep` the same data. -/
def dispositionToSpec {α : Type} :
    Png.Decoder.Palette.Disposition α → Png.Spec.Palette.Disposition α
  | .keep a => .keep a
  | .drop => .drop
  | .reject => .reject

/-! ## IHDR -/

/-- The decoder reads a four-byte integer as the spec does (`png-3.md §7.1`). -/
theorem decoder_uint32_eq_spec (a b c d : UInt8) :
    Png.Decoder.Header.uint32 a b c d = Png.Spec.Header.uint32 a b c d := by
  simp only [Png.Decoder.Header.uint32, Png.Spec.Header.uint32]
  ring

/-- The decoder's Table 12 is the spec's (`png-3.md §11.2.1`). -/
theorem decoder_validDepth_eq_spec (c d : Nat) :
    Png.Decoder.Header.validDepth c d = Png.Spec.Header.validDepth c d := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | c <;>
    simp [Png.Decoder.Header.validDepth, Png.Spec.Header.validDepth, beq_eq_decide,
      Bool.or_assoc]

/-- The decoder accepts exactly the IHDR payloads the spec accepts, and reads the same header
from them (`png-3.md §11.2.1`). -/
theorem decoder_parse_eq_spec (d : List UInt8) :
    (Png.Decoder.Header.parse d).map toSpec = Png.Spec.Header.parse d := by
  unfold Png.Decoder.Header.parse Png.Spec.Header.parse
  split
  · simp only [decoder_uint32_eq_spec, decoder_validDepth_eq_spec]
    split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁ h₂ | exact absurd h₂ h₁
  · split
    · rename_i h
      exact (h _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).elim
    · rfl

/-! ## Sizes derived from a header -/

/-- The decoder counts the samples per pixel of a header as the spec does (`png-3.md §11.2.1`,
Table 12), for every colour type: one that is none of the five has four on both sides. -/
theorem decoder_channels_eq_spec (h : Png.Decoder.Header.Header) :
    h.channels = (toSpec h).channels := by
  obtain ⟨w, ht, bd, ct, cm, fm, im⟩ := h
  rcases ct with _ | _ | _ | _ | _ | ct <;> rfl

/-- The decoder's bits per pixel of a header are the spec's: the samples per pixel times the bit
depth, which counts the bits of a sample, not of a pixel (`png-3.md §11.2.1`). -/
theorem decoder_bits_per_pixel_eq_spec (h : Png.Decoder.Header.Header) :
    h.bitsPerPixel = (toSpec h).bitsPerPixel := by
  simp only [Png.Decoder.Header.Header.bitsPerPixel, Png.Spec.Header.bitsPerPixel,
    decoder_channels_eq_spec h]
  rfl

/-- The decoder's bytes in a scanline of `n` pixels of a header are the spec's, the filter type
byte not counted (`png-3.md §7.2`, `png-3.md §7.3`). -/
theorem decoder_row_bytes_eq_spec (h : Png.Decoder.Header.Header) (n : Nat) :
    h.rowBytes n = (toSpec h).rowBytes n := by
  simp only [Png.Decoder.Header.Header.rowBytes, Png.Spec.Header.rowBytes,
    decoder_bits_per_pixel_eq_spec h]

/-! ## PLTE -/

/-- The spec's palette has an entry for each whole three bytes of a PLTE data field. -/
theorem spec_entries_length : ∀ data : List UInt8,
    (Png.Spec.Palette.entries data).length = data.length / 3
  | _ :: _ :: _ :: rest => by
    simp [Png.Spec.Palette.entries, spec_entries_length rest]
    omega
  | [] | [_] | [_, _] => by simp [Png.Spec.Palette.entries]

/-- The decoder's loop over a PLTE chunk's entries appends the first `n` of the spec's entries
to its accumulator. -/
theorem decoder_triples_eq_spec : ∀ (data : List UInt8) (n : Nat)
    (acc : Array Png.Decoder.Palette.Rgb),
    (Png.Decoder.Palette.triples data n acc).toList =
      acc.toList ++ (Png.Spec.Palette.entries data).take n
  | r :: g :: b :: rest, n + 1, acc => by
    simp [Png.Decoder.Palette.triples, Png.Spec.Palette.entries, decoder_triples_eq_spec rest n]
  | _ :: _ :: _ :: _, 0, acc => by simp [Png.Decoder.Palette.triples]
  | [], _, acc => by simp [Png.Decoder.Palette.triples, Png.Spec.Palette.entries]
  | [_], _, acc => by simp [Png.Decoder.Palette.triples, Png.Spec.Palette.entries]
  | [_, _], _, acc => by simp [Png.Decoder.Palette.triples, Png.Spec.Palette.entries]

/-- The decoder disposes of a PLTE chunk as the spec does, for every `Quirks`, header and data
field (`png-3.md §11.2.2`), keeping the same palette. -/
theorem decoder_plte_eq_spec (q : Quirks) (h : Png.Decoder.Header.Header) (d : List UInt8) :
    dispositionToSpec (Png.Decoder.Palette.plte q h d) = Png.Spec.Palette.plte q (toSpec h) d := by
  obtain ⟨w, ht, bd, ct, cm, fm, im⟩ := h
  have hl := spec_entries_length d
  simp only [Png.Decoder.Palette.plte, Png.Spec.Palette.plte, toSpec]
  -- After the cases on the colour type, `simp` decides the tests on it. What is left are the
  -- tests on `d.length` and `2 ^ bd`: `split_ifs` lays out the branches and `omega` closes
  -- those whose tests contradict each other. The branches still open are equal dispositions
  -- without data and the ones that keep a palette, which `decoder_triples_eq_spec` equates.
  rcases ct with _ | _ | _ | _ | _ | _ | _ | ct <;>
    simp +decide only [Nat.reduceEqDiff, ↓reduceIte, true_and] <;>
    split_ifs <;> try omega
  all_goals simp_all [dispositionToSpec, decoder_triples_eq_spec]

/-! ## tRNS -/

/-- The decoder masks a two-byte sample as the spec does: the value modulo `2 ^ d`
(`png-3.md §11.3.1.1`), most significant byte first. -/
theorem decoder_maskSample_eq_spec (d : Nat) (hi lo : UInt8) :
    Png.Decoder.Palette.maskSample d hi lo =
      (((hi.toNat * 256 + lo.toNat) % 2 ^ d / 256).toUInt8,
        ((hi.toNat * 256 + lo.toNat) % 2 ^ d).toUInt8) := by
  unfold Png.Decoder.Palette.maskSample
  have h₁ := hi.toNat_lt
  have h₂ := lo.toNat_lt
  split_ifs with hd
  · have hv : hi.toNat * 256 + lo.toNat < 2 ^ d :=
      calc hi.toNat * 256 + lo.toNat < 2 ^ 16 := by omega
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [Nat.mod_eq_of_lt hv]
    refine Prod.ext ?_ ?_ <;> apply UInt8.toNat_inj.mp <;>
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega
  · simp [Nat.and_two_pow_sub_one_eq_mod, Nat.toUInt8_eq]

/-- The decoder's pass over a tRNS chunk's samples appends the spec's masked bytes to its
accumulator, for a data field of whole two-byte samples. -/
theorem decoder_maskSamples_eq_spec (d : Nat) :
    ∀ (data : List UInt8) (acc : Array UInt8), data.length % 2 = 0 →
      (Png.Decoder.Palette.maskSamples d data acc).toList =
        acc.toList ++ Png.Spec.Palette.maskSamples d data
  | hi :: lo :: rest, acc, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp [Png.Decoder.Palette.maskSamples, Png.Spec.Palette.maskSamples,
      decoder_maskSamples_eq_spec d rest _ h', decoder_maskSample_eq_spec]
  | [], acc, _ => by simp [Png.Decoder.Palette.maskSamples, Png.Spec.Palette.maskSamples]
  | [_], _, h => by simp at h

/-- The decoder disposes of a tRNS chunk as the spec does, for every `Quirks`, header, palette
and data field (`png-3.md §11.3.1.1`), keeping the same bytes. -/
theorem decoder_trns_eq_spec (q : Quirks) (h : Png.Decoder.Header.Header)
    (p : List Png.Spec.Palette.Rgb) (d : List UInt8) :
    dispositionToSpec (Png.Decoder.Palette.trns q h p d) =
      Png.Spec.Palette.trns q (toSpec h) p d := by
  obtain ⟨w, ht, bd, ct, cm, fm, im⟩ := h
  simp only [Png.Decoder.Palette.trns, Png.Spec.Palette.trns, toSpec]
  rcases ct with _ | _ | _ | _ | ct <;>
    split_ifs <;> simp_all [dispositionToSpec, decoder_maskSamples_eq_spec] <;> omega

/-! ## bKGD -/

/-- The decoder's range test of a two-byte sample is the spec's: the value is below `2 ^ d`
(`png-3.md §11.3.4.1`), as every value is from 16 bits on. -/
theorem decoder_sampleInRange_eq_spec (d : Nat) (hi lo : UInt8) :
    Png.Decoder.Palette.sampleInRange d hi lo = decide (hi.toNat * 256 + lo.toNat < 2 ^ d) := by
  unfold Png.Decoder.Palette.sampleInRange
  by_cases hd : 16 ≤ d
  · have h₁ := hi.toNat_lt
    have h₂ := lo.toNat_lt
    have hv : hi.toNat * 256 + lo.toNat < 2 ^ d :=
      calc hi.toNat * 256 + lo.toNat < 2 ^ 16 := by omega
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    simp [hd, hv]
  · simp [hd]

/-- The decoder's range test of a bKGD chunk's samples is the spec's test on `samples`. -/
theorem decoder_samplesInRange_eq_spec (d : Nat) : ∀ data : List UInt8,
    Png.Decoder.Palette.samplesInRange d data =
      (Png.Spec.Palette.samples data).all fun v => decide (v < 2 ^ d)
  | hi :: lo :: rest => by
    simp [Png.Decoder.Palette.samplesInRange, Png.Spec.Palette.samples,
      decoder_samplesInRange_eq_spec d rest, decoder_sampleInRange_eq_spec]
  | [] => rfl
  | [_] => rfl

/-- The decoder keeps a bKGD chunk exactly when the spec does, for every `Quirks`, header and
data field (`png-3.md §11.3.4.1`). -/
theorem decoder_bkgd_eq_spec (q : Quirks) (h : Png.Decoder.Header.Header) (d : List UInt8) :
    Png.Decoder.Palette.bkgd q h d = Png.Spec.Palette.bkgd q (toSpec h) d := by
  obtain ⟨w, ht, bd, ct, cm, fm, im⟩ := h
  simp only [Png.Decoder.Palette.bkgd, Png.Spec.Palette.bkgd, toSpec]
  rcases ct with _ | _ | _ | _ | _ | _ | _ | ct <;>
    simp [decoder_samplesInRange_eq_spec, beq_eq_decide]
  -- What `simp` leaves differs in the bit depth of a `Decidable` instance only, an unreduced
  -- `(toSpec _).bitDepth` that `simp` does not rewrite inside an instance.
  all_goals rfl

end Png.Proofs.Header
