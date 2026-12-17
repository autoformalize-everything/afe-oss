import Mathlib.Data.List.Basic
import Png.Spec.Header
import Png.Spec.Quirks

/-!
# PNG: PLTE, tRNS and bKGD

What the three palette-related chunks of a datastream mean, for every `Png.Spec.Quirks`: `plte`
(`png-3.md §11.2.2`), `trns` (`png-3.md §11.3.1.1`) and `bkgd` (`png-3.md §11.3.4.1`). Each takes
the chunk's data field (its length is `data.length`) and says what becomes of the chunk. The
*position* rules (tRNS and bKGD after PLTE, PLTE before IDAT, at most one chunk of each) and the
CRC rules belong to `libpng/spec/sequence`; the palette index check (`allowIndexBeyondPalette`)
belongs to `libpng/spec/decode`.

It follows libpng's `pngrutil.c` chunk handlers `png_handle_PLTE` (`pngrutil.c:988-1082`),
`png_handle_tRNS` (`pngrutil.c:1696-1774`) and `png_handle_bKGD` (`pngrutil.c:1781-1885`). Both
the progressive reader (`png_process_data`, through `png_push_read_chunk`, `pngpread.c:281-285`)
and the sequential reader (`png_read_info`, `pngread.c:164-165`) reach them through
`png_handle_chunk`, which dispatches to `read_chunks[...].handler` (`pngrutil.c:3196-3199`).

The behaviour is that of libpng's default configuration (`scripts/pnglibconf.h.prebuilt`, as in
`Png.Spec.Header` and `Png.Spec.Quirks`). There `PNG_BENIGN_READ_ERRORS_SUPPORTED` is defined, so
a reader sets `PNG_FLAG_BENIGN_ERRORS_WARN` (`pngread.c:61-62`) and `png_chunk_benign_error`
only warns (`pngerror.c:463-464`): that is what makes each of libpng's "benign errors" here a
`drop`. `mng_features_permitted` starts at 0 (the struct is zeroed, `png.c:273`) and lacks
`PNG_FLAG_MNG_EMPTY_PLTE` unless the application calls `png_permit_mng_features`
(`pngset.c:1564`), so an empty PLTE is fatal in `png_set_PLTE` (`pngset.c:777-785`).

## Choices

* `Disposition` has three outcomes: the chunk's data is used (`keep`), the chunk is ignored as if
  absent (`drop`, libpng's benign error) or the datastream is rejected (`reject`). Under
  `Quirks.strict` there is no `drop`: the standard says what an invalid chunk is, an error
  (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`).
* `plte` returns the palette as a list of `Rgb` triples, in order. A palette is 8 bits per sample
  whatever the bit depth (`png-3.md §11.2.2`).
* `trns` returns the chunk's payload in the form the decoder uses: for a colour type 3 image the
  alpha values as they are, for types 0 and 2 the one or three two-byte samples, with the unused
  high bits masked to 0 (`png-3.md §11.3.1.1`) unless `Quirks.keepUnmaskedTrns` says libpng's
  `png_set_tRNS` keeps them (`pngset.c:1240-1258`). The palette to measure a type 3 chunk against
  is an argument, so the module does not depend on the order of the chunks.
* `bkgd` returns only whether the chunk is kept. Its colour is not in v1's outcome, and whether
  it is kept matters only to `libpng/spec/sequence`: libpng drops a PLTE in a truecolour image
  that follows a bKGD it kept (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`).
* A colour type that is not one of the five (not a valid `Header`) is `reject` for `plte` and
  `trns`, and `false` for `bkgd`.

## Edge cases

* An empty PLTE is `reject` in every mode, in an indexed or truecolour image: it passes libpng's
  length tests and then fails `png_set_PLTE` (`pngset.c:777-785`). In a greyscale image the
  PLTE test comes first (`pngrutil.c:1005-1006`) and the empty chunk is `ignorePlteInGrey`'s.
* In an indexed image a length that is not a multiple of 3, or above 768, is `reject` in every
  mode, because `png_handle_PLTE` makes that error fatal there (`pngrutil.c:1068-1071`). Only a
  palette of more than `2 ^ bitDepth` entries (and at most 256) is `truncatePalette`'s
  (`pngrutil.c:1033-1041`).
* A tRNS sample is two bytes whatever the depth, and libpng compares its value with the depth
  only for a warning (`pngset.c:1240-1258`); the standard masks it. At 16 bits the mask is the
  identity.
* A bKGD sample at or above `2 ^ bitDepth` (below 16 bits) is dropped by libpng, for a grey
  sample by comparing its two bytes (`pngrutil.c:1849-1855`) and for an RGB sample by testing
  that the high byte is 0 (`pngrutil.c:1867-1873`). A colour image has 8 or 16 bits, so that is
  the same test as "the value is below `2 ^ bitDepth`", which is what `bkgd` states. The standard
  masks instead and keeps the chunk.
-/

namespace Png.Spec.Palette

open Png.Spec

/-- A palette entry or an RGB sample triple: red, green, blue, each 8 bits. -/
abbrev Rgb := UInt8 × UInt8 × UInt8

/-- What becomes of a chunk: its data is used (`keep`), the chunk is ignored as if absent
(`drop`), or the datastream is rejected (`reject`). -/
inductive Disposition (α : Type) where
  /-- The chunk's data is used. -/
  | keep (a : α)
  /-- The chunk is ignored as if it were absent. -/
  | drop
  /-- The datastream is rejected. -/
  | reject
  deriving DecidableEq, Repr

/-- The palette entries of a PLTE chunk's data, three bytes each; bytes that do not make a whole
entry are not read. -/
def entries : List UInt8 → List Rgb
  | r :: g :: b :: rest => (r, g, b) :: entries rest
  | _ => []

/-- The PLTE chunk (`png-3.md §11.2.2`, `png_handle_PLTE`, `pngrutil.c:988-1082`) of an image of
header `h`, with `data` as its data field.

* Colour types 0 and 4: the chunk shall not appear, so `reject`, or `drop` with
  `q.ignorePlteInGrey` (`pngrutil.c:1005-1006`), whatever its length.
* An empty chunk is `reject` (`png_set_PLTE`, `pngset.c:777-785`).
* Colour type 3: 1 to `2 ^ bitDepth` entries. A length that is not a multiple of 3 or is above
  768 is `reject` (`pngrutil.c:1008-1009`, `pngrutil.c:1068-1071`: fatal in an indexed image).
  More than `2 ^ bitDepth` entries is `reject`, or with `q.truncatePalette` the first `2 ^ bitDepth`
  are kept (`pngrutil.c:1033-1041`).
* Colour types 2 and 6: any 1 to 256 entries. A length that is not a multiple of 3 or is above
  768 is `reject`, or `drop` with `q.ignoreInvalidPlteInRgb` (`pngrutil.c:1008-1009`,
  `pngrutil.c:1074-1078`). -/
def plte (q : Quirks) (h : Header) (data : List UInt8) : Disposition (List Rgb) :=
  let n := data.length
  let badLength := n % 3 ≠ 0 ∨ 768 < n
  match h.colorType with
  | 0 | 4 => if q.ignorePlteInGrey then .drop else .reject
  | 3 =>
    if n = 0 ∨ badLength then .reject
    else if n / 3 ≤ 2 ^ h.bitDepth then .keep (entries data)
    else if q.truncatePalette then .keep ((entries data).take (2 ^ h.bitDepth))
    else .reject
  | 2 | 6 =>
    if badLength then (if q.ignoreInvalidPlteInRgb then .drop else .reject)
    else if n = 0 then .reject
    else .keep (entries data)
  | _ => .reject

/-- The sample values of two-byte big-endian samples (`png-3.md §7.1`); a lone last byte is not
read. -/
def samples : List UInt8 → List Nat
  | hi :: lo :: rest => (hi.toNat * 256 + lo.toNat) :: samples rest
  | _ => []

/-- Two-byte samples with each value reduced modulo `2 ^ bitDepth`: the unused high bits set to 0
(`png-3.md §11.3.1.1`). At 16 bits it changes nothing. -/
def maskSamples (bitDepth : Nat) : List UInt8 → List UInt8
  | hi :: lo :: rest =>
    let v := (hi.toNat * 256 + lo.toNat) % 2 ^ bitDepth
    (v / 256).toUInt8 :: v.toUInt8 :: maskSamples bitDepth rest
  | l => l

/-- The tRNS chunk (`png-3.md §11.3.1.1`, `png_handle_tRNS`, `pngrutil.c:1696-1774`) of an image of
header `h` whose palette is `palette` (the entries of its PLTE chunk; `[]` if there is none), with
`data` as its data field.

* Colour type 0: two bytes, 2: six bytes; a sample takes two bytes whatever the depth. Below 16
  bits the result has the unused high bits masked to 0, which the standard says decoders must do
  (`png-3.md §11.3.1.1`), or unmasked with `q.keepUnmaskedTrns`, as `png_set_tRNS` stores it
  (`pngset.c:1240-1258`).
* Colour type 3: between 1 and `palette.length` alpha bytes, kept as they are
  (`pngrutil.c:1744-1747`).
* Any other length, and colour types 4 and 6: `reject`, or `drop` with `q.ignoreInvalidTrns`
  (`pngrutil.c:1706-1710`, `pngrutil.c:1722-1726`, `pngrutil.c:1744-1751`,
  `pngrutil.c:1759-1762`). -/
def trns (q : Quirks) (h : Header) (palette : List Rgb) (data : List UInt8) :
    Disposition (List UInt8) :=
  let bad : Disposition (List UInt8) := if q.ignoreInvalidTrns then .drop else .reject
  let value : List UInt8 := if q.keepUnmaskedTrns then data else maskSamples h.bitDepth data
  match h.colorType with
  | 0 => if data.length = 2 then .keep value else bad
  | 2 => if data.length = 6 then .keep value else bad
  | 3 => if 1 ≤ data.length ∧ data.length ≤ palette.length then .keep data else bad
  | _ => bad

/-- Whether a bKGD chunk with data field `data` is kept (`png-3.md §11.3.4.1`, `png_handle_bKGD`,
`pngrutil.c:1781-1885`) in an image of header `h`.

* The length must be 1 for colour type 3, 2 for types 0 and 4, and 6 for types 2 and 6; any other
  length is `false` in every mode (`pngrutil.c:1807-1812`).
* A type 3 index is not judged: the PLTE comes first and the bKGD has no effect on the outcome.
* In the other types a sample at or above `2 ^ bitDepth` (only possible below 16 bits) is masked
  to 0 by the standard and the chunk is kept; with `q.ignoreUnmaskedBkgd` it makes the result
  `false` (`pngrutil.c:1849-1874`: "invalid gray level", "invalid color"). -/
def bkgd (q : Quirks) (h : Header) (data : List UInt8) : Bool :=
  let expected : Option Nat :=
    match h.colorType with
    | 3 => some 1
    | 0 | 4 => some 2
    | 2 | 6 => some 6
    | _ => none
  match expected with
  | none => false
  | some len =>
    if data.length ≠ len then false
    else if h.colorType = 3 then true
    else if q.ignoreUnmaskedBkgd then (samples data).all fun v => decide (v < 2 ^ h.bitDepth)
    else true

end Png.Spec.Palette
