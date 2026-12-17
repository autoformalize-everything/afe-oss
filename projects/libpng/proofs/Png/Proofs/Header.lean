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
the spec's (`toSpec`, `dispositionToSpec`) and proves:

* `decoder_parse_eq_spec`: the decoder's IHDR parser accepts exactly the payloads the spec's
  accepts, and reads the same header from them (`png-3.md §11.2.1`): the same 13-byte pattern,
  the same big-endian dimensions (`png-3.md §7.1`, `decoder_uint32_eq_spec`) and the same
  Table 12 (`decoder_validDepth_eq_spec`).
* `decoder_trns_eq_spec`: for every `Quirks`, header, palette and data field, the same
  disposition of a tRNS chunk (`png-3.md §11.3.1.1`), keeping the same bytes. Below 16 bits the
  decoder masks a sample with `&&& (2 ^ d - 1)`, from 16 bits on it leaves it alone, and the spec
  takes it modulo `2 ^ d` at every depth, which from 16 bits on changes nothing
  (`decoder_maskSample_eq_spec`). The spec's `maskSamples` keeps a lone last byte and the
  decoder's drops it, so `decoder_maskSamples_eq_spec` is stated for whole samples: a kept
  grey or RGB tRNS chunk has 2 or 6 bytes.
* What the PLTE and bKGD statements need from the decoder's loops: `triples` collects the first
  `n` of the spec's `entries` (`decoder_triples_eq_spec`, with `spec_entries_length`), and
  `samplesInRange` is the spec's range test on `samples` (`decoder_samplesInRange_eq_spec`,
  `png-3.md §11.3.4.1`).

The module follows no C source: both sides are Lean definitions written from the standard, and
what is proved is that they agree, nothing about libpng.

## Choices

* `toSpec` copies each of the seven fields and does nothing else, and `dispositionToSpec` maps
  each constructor to the spec's of the same name: later proofs about a header or a disposition
  go through them. `toSpec` returns `Png.Spec.Header`, the spec's structure, which the spec
  declares in `namespace Png.Spec` so that no declaration is `Png.Spec.Header.Header`.

## What is not here

`checks/proofs/header.lean` also states `decoder_channels_eq_spec`,
`decoder_bits_per_pixel_eq_spec`, `decoder_row_bytes_eq_spec`, `decoder_plte_eq_spec` and
`decoder_bkgd_eq_spec` for every decoder header. As the two sides are written, these are false
for a header whose colour type is not 0, 2, 3, 4 or 6. `parse` never returns such a header, but
the statements cover it, and there the decoder counts one channel where the spec counts four,
keeps a PLTE chunk the spec rejects, and keeps a bKGD chunk the spec does not. For colour type 1
at bit depth 8: `channels` is 1 against 4, `bitsPerPixel` 8 against 32, `rowBytes` of one pixel
1 against 4, `plte .strict` of `[1, 2, 3]` is `keep [(1, 2, 3)]` against `reject`, and
`bkgd .strict` of `[0, 0]` is `true` against `false`. No other choice of `toSpec` and
`dispositionToSpec` meets these statements and `decoder_parse_eq_spec` together: for the colour
type 1 header, the channel count leaves the spec colour type 0 or 3, `bkgd .strict` of `[0]`
(`false` in the decoder) rules out 3, and `plte .strict` of `[1, 2, 3]`, which a parsed colour
type 2 header pins to `keep`, rules out 0. The statements wait for `libpng/decoder/header` to
give the spec's results for those colour types.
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

end Png.Proofs.Header
