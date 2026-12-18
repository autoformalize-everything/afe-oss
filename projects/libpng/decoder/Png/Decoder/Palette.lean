import Png.Decoder.Header
import Png.Spec.Quirks

/-!
# PNG decoder: PLTE, tRNS and bKGD

The palette, transparency and background chunks as a decoder reads them (`png-3.md §11.2.2`,
`png-3.md §11.3.1.1`, `png-3.md §11.3.4.1`). The names and types are those of `Png.Spec.Palette`,
and `libpng/proofs/header` proves each equals the spec's; nothing is proved here. Each function
takes the `Quirks` that libpng's reading of the chunk differs by: `truncatePalette`,
`ignorePlteInGrey`, `ignoreInvalidPlteInRgb`, `ignoreInvalidTrns`, `keepUnmaskedTrns` and
`ignoreUnmaskedBkgd`.

## What is decided

`plte` and `trns` say what happens to the chunk: `Disposition.keep` its data in use, `drop` it as if
absent, or `reject` the datastream. `bkgd` says only whether the chunk is kept, as its colour is not
in the outcome. The position rules (a chunk after PLTE, before IDAT, at most one) and the CRC rules
are `libpng/decoder/sequence`'s.

* **PLTE.** 1 to 256 entries of three bytes (`png-3.md §11.2.2`), and a length not divisible by 3
  is an error. Colour type 3 allows at most `2 ^ bitDepth` entries; a PLTE chunk shall not appear in
  colour types 0 and 4. A chunk of length 0 is `reject` in every mode, in colour types 2, 3 and 6:
  an image viewer cannot recover from an empty PLTE chunk in an indexed image
  (`png-3.md §13.1`), and libpng stops at one in a truecolour image too (`png_set_PLTE`,
  `pngset.c:777-785`).
  * `ignorePlteInGrey`: a PLTE chunk in colour type 0 or 4, of any length, is `drop`
    (`pngrutil.c:1005-1006`, `pngrutil.c:1074-1077`), before the empty chunk is looked at.
  * `ignoreInvalidPlteInRgb`: in colour type 2 or 6 a length above 768 or not divisible by 3 is
    `drop` (`pngrutil.c:1008-1009`, `pngrutil.c:1074-1077`); `png-3.md §13.1` says a viewer can
    ignore an invalid PLTE chunk in a truecolour image. In colour type 3 it is `reject` in every
    mode (`pngrutil.c:1008-1009`, `pngrutil.c:1068-1072`).
  * `truncatePalette`: in colour type 3 a chunk of more than `2 ^ bitDepth` and at most 256 entries
    keeps its first `2 ^ bitDepth` (`pngrutil.c:1028-1041`).
* **tRNS.** Colour type 0 takes two bytes and type 2 six, a sample being two bytes whatever the bit
  depth; below 16 bits the unused high bits of a sample are masked to 0, as decoders must do
  (`png-3.md §11.3.1.1`), unless `keepUnmaskedTrns`, as libpng stores it (`pngset.c:1240-1258`).
  Colour type 3 takes 1 to as many alpha values as the palette has entries, kept as they are. Any
  other length, and colour types 4 and 6 (which shall not have the chunk), are `reject`, or `drop`
  with `ignoreInvalidTrns` (`pngrutil.c:1695-1774`).
* **bKGD.** The length is 1 for colour type 3, 2 for types 0 and 4, and 6 for types 2 and 6; any
  other length is `false` in every mode (`pngrutil.c:1807-1812`). Below 16 bits the unused high
  bits are masked to 0 (`png-3.md §11.3.4.1`) and the chunk is kept; with `ignoreUnmaskedBkgd` a
  sample at or above `2 ^ bitDepth` is `false` (`pngrutil.c:1849-1874`). An index of colour type 3
  is not judged.

## How it is written

The chunk data is a `List UInt8`, as in the spec, read by tail recursion into an `Array`. The
samples of a tRNS chunk are masked pair by pair in one pass.
-/

namespace Png.Decoder.Palette

open Png.Spec (Quirks)
open Png.Decoder.Header (Header)

/-- A palette entry: red, green and blue, one byte each (`png-3.md §11.2.2`). -/
abbrev Rgb := UInt8 × UInt8 × UInt8

/-- What a decoder does with a chunk: use its data (`keep`), ignore it as if it were absent
(`drop`), or reject the datastream (`reject`). -/
inductive Disposition (α : Type) where
  /-- The chunk's data is used. -/
  | keep (a : α)
  /-- The chunk is ignored. -/
  | drop
  /-- The datastream is rejected. -/
  | reject
  deriving DecidableEq, Repr

/-- The first `n` palette entries of `data`, three bytes each, collected in `acc`; it stops early
when `data` has fewer. -/
def triples : List UInt8 → Nat → Array Rgb → Array Rgb
  | r :: g :: b :: rest, n + 1, acc => triples rest n (acc.push (r, g, b))
  | _, _, acc => acc

/-- The PLTE chunk with data `data` in an image with header `h` (`png-3.md §11.2.2`), under the
quirks `q`. A colour type other than 0, 2, 3, 4 and 6 (`parse` never gives one) rejects it, as in
`Png.Spec.Palette`. -/
def plte (q : Quirks) (h : Header) (data : List UInt8) : Disposition (List Rgb) :=
  let len := data.length
  if h.colorType = 0 ∨ h.colorType = 4 then
    if q.ignorePlteInGrey then .drop else .reject
  else if h.colorType ≠ 2 ∧ h.colorType ≠ 3 ∧ h.colorType ≠ 6 then .reject
  else if len = 0 then .reject
  else if 768 < len ∨ len % 3 ≠ 0 then
    if h.colorType = 3 then .reject
    else if q.ignoreInvalidPlteInRgb then .drop else .reject
  else if h.colorType = 3 ∧ 2 ^ h.bitDepth < len / 3 then
    if q.truncatePalette then .keep (triples data (2 ^ h.bitDepth) #[]).toList else .reject
  else .keep (triples data (len / 3) #[]).toList

/-- The two bytes of a tRNS sample, with the bits above the bit depth `d` masked to 0 when `d` is
below 16 (`png-3.md §11.3.1.1`), the two bytes of the sample being its value, most significant
first. -/
def maskSample (d : Nat) (hi lo : UInt8) : UInt8 × UInt8 :=
  if 16 ≤ d then (hi, lo)
  else
    let v := (hi.toNat * 256 + lo.toNat) &&& (2 ^ d - 1)
    (UInt8.ofNat (v / 256), UInt8.ofNat v)

/-- The samples in `data`, two bytes each, masked to the bit depth `d` and collected in `acc`. -/
def maskSamples (d : Nat) : List UInt8 → Array UInt8 → Array UInt8
  | hi :: lo :: rest, acc =>
    let s := maskSample d hi lo
    maskSamples d rest ((acc.push s.1).push s.2)
  | _, acc => acc

/-- The tRNS chunk with data `data` in an image with header `h` and palette `palette`
(`png-3.md §11.3.1.1`), under the quirks `q`: the bytes in use, a grey or RGB sample being two
bytes each. -/
def trns (q : Quirks) (h : Header) (palette : List Rgb) (data : List UInt8) :
    Disposition (List UInt8) :=
  let invalid : Disposition (List UInt8) := if q.ignoreInvalidTrns then .drop else .reject
  let samples (n : Nat) : Disposition (List UInt8) :=
    if data.length ≠ n then invalid
    else if q.keepUnmaskedTrns then .keep data
    else .keep (maskSamples h.bitDepth data #[]).toList
  match h.colorType with
  | 0 => samples 2
  | 2 => samples 6
  | 3 => if 0 < data.length ∧ data.length ≤ palette.length then .keep data else invalid
  | _ => invalid

/-- Whether the two bytes `hi lo` of a bKGD sample are a value below `2 ^ d`, the sample range of
bit depth `d` (`png-3.md §11.3.4.1`); every value is in range at 16 bits. -/
def sampleInRange (d : Nat) (hi lo : UInt8) : Bool :=
  16 ≤ d || hi.toNat * 256 + lo.toNat < 2 ^ d

/-- Whether every sample in `data`, two bytes each, is in the range of bit depth `d`. -/
def samplesInRange (d : Nat) : List UInt8 → Bool
  | hi :: lo :: rest => sampleInRange d hi lo && samplesInRange d rest
  | _ => true

/-- Whether the bKGD chunk with data `data` in an image with header `h` is kept
(`png-3.md §11.3.4.1`), under the quirks `q`. Never for a colour type other than 0, 2, 3, 4
and 6 (`parse` never gives one), as in `Png.Spec.Palette`. -/
def bkgd (q : Quirks) (h : Header) (data : List UInt8) : Bool :=
  let ok (n : Nat) : Bool :=
    data.length == n && (!q.ignoreUnmaskedBkgd || samplesInRange h.bitDepth data)
  match h.colorType with
  | 3 => data.length == 1
  | 2 | 6 => ok 6
  | 0 | 4 => ok 2
  | _ => false

end Png.Decoder.Palette
