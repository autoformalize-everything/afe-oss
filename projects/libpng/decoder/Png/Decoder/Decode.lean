import Png.Spec.Quirks
import Png.Decoder.Adam7
import Png.Decoder.Chunk
import Png.Decoder.Filter
import Png.Decoder.Header
import Png.Decoder.Outcome
import Png.Decoder.Palette
import Png.Decoder.Scanline
import Png.Decoder.Sequence
import Png.Decoder.Zlib

/-!
# PNG decoder: the whole decode

`decode` reads a datastream into the image it stands for: the pipeline of `Png.Spec.Decode.decode`
(`libpng/spec/decode`), over the decoder's parts, for every `Quirks` and every abstract `Inflate`.
The names and types are those of the spec's module, and `libpng/proofs/decode` proves
`decodeWith` equal to it, stage by stage; nothing is proved here. The decoder is written from the
standard: it follows `png-3.md`, and where libpng's behaviour differs from it, the `Quirks`
argument says so (`docs/DEVIATIONS.md`). The parts below take the `Quirks` they need; this module
passes it on and reads one field itself, `allowIndexBeyondPalette`.

## The pipeline

1. `Png.Decoder.Chunk.parse` frames the datastream (signature, chunks, CRCs recorded).
2. `Png.Decoder.Sequence.effective` keeps the chunks that take part in decoding
   (`png-3.md §11.2.3`: the IDAT chunks are consecutive; `png-3.md §11.2.4`: IEND is last).
3. The IHDR chunk is the first of the type `IHDR` in that list, **not its head**: with
   `q.allowUnknownBeforeIhdr` the list keeps an unknown ancillary chunk in front of it. Its data is
   read by `Png.Decoder.Header.parse` (`png-3.md §11.2.1`), and `limits` may reject the header.
4. The PLTE and tRNS chunks that remain are read in order by `Png.Decoder.Palette.plte` and
   `Png.Decoder.Palette.trns`: `keep` is used, `drop` is as if the chunk were absent, `reject` is no
   image (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`, `png-3.md §13.1`). An indexed image has a
   palette (`png-3.md §11.2.2`; `Sequence.effective` guarantees one).
5. The data fields of the IDAT chunks that remain go to `Png.Decoder.Zlib.decompress` one by one,
   not concatenated, because where the chunks end decides what libpng's reading of the stream makes
   of what follows the last row (`png-3.md §10.2`, `png-3.md §11.2.3`). The rows are those of
   `rowSizes`, and the room of a call after the last row is `1 + rowBytes width`, as in the spec.
   The result is the filtered image data of all passes.
6. Each pass of the image is cut from the data in turn: its scanlines are reconstructed by
   `Png.Decoder.Filter.unfilter` (`png-3.md §9.2`: filters work on bytes, not pixels, and the
   scanline before the first of a reduced image is zeros), with the bytes per pixel of
   `Png.Decoder.Filter.bytesPerPixel`, and unpacked by `Png.Decoder.Scanline.unpackRow` into
   `width * channels` samples a row (`png-3.md §7.2`). An empty pass has no filter type bytes, so it
   takes no bytes of the data (`png-3.md §9.1`, `png-3.md §13.10`).
7. A non-interlaced image is its one pass; an Adam7 image is put back together by
   `Png.Decoder.Adam7.deinterlace` from the seven reduced images of pixels (`png-3.md §8.1`), a
   pixel being the list of its samples.
8. An indexed image whose sample is not an entry of the palette is no image: `png-3.md §11.2.2`
   calls an out-of-range pixel value an error, and `png-3.md §13.1` has a viewer show it as opaque
   black, which an outcome of indexes does not show. With `q.allowIndexBeyondPalette` the sample
   stays as it is, as libpng's progressive reader leaves it (`docs/DEVIATIONS.md`).

`Image.palette` is the kept PLTE entries, also for colour types 2 and 6, `Image.trns` the data
`Png.Decoder.Palette.trns` kept and `Image.interlaced` whether the interlace method is not 0. The
other ancillary chunks are not interpreted (`docs/PLAN.md`, scope of v1).

## Limits

The spec has no limit on the size of an image beyond the four-byte integers of the header
(`png-3.md §7.1`: below `2 ^ 31`). libpng's default configuration has one, which `Limits` carries
and `decodeWith` checks against the header. In libpng's progressive reader an IHDR chunk goes to
`png_handle_chunk` (`pngpread.c:240-247`) and `png_handle_IHDR` has `png_set_IHDR` validate it
(`pngrutil.c:975-976`): `png_check_IHDR` (`png.c:2010-2040`) makes a width or height above its user
limit an invalid IHDR, the error "Invalid IHDR data" (`png.c:2121`). The limits of a new read
structure are set in `png_create_png_struct` (`png.c:276-277`) to `PNG_USER_WIDTH_MAX` and
`PNG_USER_HEIGHT_MAX`, 1,000,000 in the default `pnglibconf.h`. `decode` is
`decodeWith Limits.libpng`, since the oracle's whole-input run, `Png.Oracle.App.decodeAll`, reads
with those default limits. With limits of `2 ^ 31 - 1`, which no header exceeds
(`Png.Decoder.Header.parse`), `decodeWith` is the spec's `decode`: that is the statement
`libpng/proofs/decode` makes.

## Memory

Nothing proportional to the size of the image, `width * height` samples, is allocated before the
IDAT data that fills it has been decompressed. Before `decompress` runs, a decode builds the
list of row sizes (`rowSizes`, one number per scanline) and nothing else that depends on the
header's dimensions; under libpng's limits that list has at most 1,000,000 numbers for each pass.
`decompress` passes the room of a call as a number and collects only the bytes the stream produces,
so a header that claims 1,000,000 by 1,000,000 pixels over a few bytes of data is rejected by
`decompress` once those bytes are read. Only then are the filtered bytes reconstructed, unpacked
and de-interlaced, a pass at a time.

## Choices

* `rowSizes` is the decoder's copy of `Png.Spec.Scanline.rowSizes`, which `Png.Decoder.Scanline`
  does not have: each scanline of each pass of `Png.Decoder.Scanline.passSizes` is its filter byte
  and `rowBytes` of the pass's width.
* A later PLTE or tRNS chunk replaces an earlier one that was kept. `Sequence.effective` leaves
  at most one PLTE chunk, and at most one tRNS chunk that `Palette.trns` keeps, so this never
  happens; the tRNS data is read against the palette kept before it, as `Sequence` reads it.
* A pixel of an Adam7 image is the list of its samples, so `deinterlace` is used as it is
  (generic in the pixel type, linear in time, `Array` rows written in place). A non-interlaced
  image has no pixel lists.
* The loops are tail recursive; the lists they build are in reverse in an accumulator, or made by
  `List.map`, `List.flatMap`, `List.flatten`, `List.filterMap`, `List.replicate` and `List.take`,
  which compile to tail-recursive versions (the `@[csimp]` lemmas of Lean core), so run in
  constant stack. `List.sum` has no such lemma in Lean core; `Png.Decoder.Zlib.sum_eq_sumTR` is
  one for it.
-/

namespace Png.Decoder.Decode

open Png.Spec (Quirks)
open Png.Decoder.Chunk (Chunk idatType)
open Png.Decoder.Header (Header)
open Png.Decoder.Outcome (Image)
open Png.Decoder.Palette (Rgb)
open Png.Decoder.Sequence (ihdrType plteType trnsType)
open Png.Decoder.Zlib (Inflate)

/-- The limits on the size of an image: the largest width and the largest height, in pixels, that
a header may have. -/
structure Limits where
  /-- The largest width. -/
  maxWidth : Nat
  /-- The largest height. -/
  maxHeight : Nat
  deriving DecidableEq, Repr

/-- libpng's default user limits, `PNG_USER_WIDTH_MAX` and `PNG_USER_HEIGHT_MAX` of a new read
structure (`png.c:276-277`): 1,000,000 columns and 1,000,000 rows. -/
def Limits.libpng : Limits :=
  { maxWidth := 1000000, maxHeight := 1000000 }

/-- The size in bytes of every scanline of the image in order, filter type byte included: for each
pass of `Png.Decoder.Scanline.passSizes`, `height` scanlines of `1 + rowBytes width`
(`png-3.md §7.2`, `png-3.md §9.1`). It has one number per scanline. -/
def rowSizes (h : Header) : List Nat :=
  (Png.Decoder.Scanline.passSizes h).flatMap fun (w, ht) =>
    List.replicate ht (1 + h.rowBytes w)

/-- The IHDR chunk of the retained chunks is the first of the type `IHDR`, read as a header
(`png-3.md §11.2.1`): it need not be the head of the list. -/
def readHeader (kept : List Chunk) : Option Header :=
  match kept.find? fun c => c.type == ihdrType with
  | some ihdr => Png.Decoder.Header.parse ihdr.data
  | none => none

/-- The palette and the tRNS data that a decode keeps, as the chunks give them. -/
structure Colours where
  /-- The PLTE entries kept, `none` before a PLTE chunk is kept. -/
  palette : Option (List Rgb) := none
  /-- The tRNS data kept, `none` before a tRNS chunk is kept. -/
  trns : Option (List UInt8) := none

/-- The palette and the tRNS data of the retained chunks, read in order from the colours `acc` of
the chunks before them in an image with header `h` (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`):
`none` when one is rejected. A chunk whose data is dropped is as if absent. -/
def colours (q : Quirks) (h : Header) (acc : Colours) : List Chunk → Option Colours
  | [] => some acc
  | c :: cs =>
    if c.type == plteType then
      match Png.Decoder.Palette.plte q h c.data with
      | .keep palette => colours q h { acc with palette := some palette } cs
      | .drop => colours q h acc cs
      | .reject => none
    else if c.type == trnsType then
      match Png.Decoder.Palette.trns q h (acc.palette.getD []) c.data with
      | .keep trns => colours q h { acc with trns := some trns } cs
      | .drop => colours q h acc cs
      | .reject => none
    else colours q h acc cs

/-- The data fields of the retained IDAT chunks, in order (`png-3.md §10.2`). -/
def payloads (kept : List Chunk) : List (List UInt8) :=
  kept.filterMap fun c => if c.type == idatType then some c.data else none

/-- The samples of one pass of `ht` scanlines of `w` pixels: `data`, its `ht` filtered scanlines,
reconstructed (`png-3.md §9.1`) and unpacked (`png-3.md §7.2`) into `w * channels` samples a row.
`none` when `data` is not exactly the bytes of those scanlines, or a filter type is above 4. -/
def passRows (h : Header) (w ht : Nat) (data : List UInt8) : Option (List (List Nat)) :=
  match Png.Decoder.Filter.unfilter (Png.Decoder.Filter.bytesPerPixel h.bitsPerPixel)
      (h.rowBytes w) ht data with
  | some rows => some (rows.map (Png.Decoder.Scanline.unpackRow h.bitDepth (w * h.channels)))
  | none => none

/-- The samples of a row of `n` pixels as `n` pixels of `channels` samples each, after the pixels
`acc` already cut (last first). -/
def pixels (channels : Nat) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | n + 1, row, acc => pixels channels n (row.drop channels) (row.take channels :: acc)

/-- The reduced images, as rows of pixels, of the passes `ps` of an Adam7 image, cut in turn from
`data`, after the reduced images `acc` of the passes before them (last first); an empty pass is `[]`
and has no bytes (`png-3.md §8.1`, `png-3.md §13.10`). `none` when a pass fails (`passRows`) or the
data is not all used. -/
def readPasses (h : Header) :
    List Nat → List UInt8 → List (List (List (List Nat))) →
      Option (List (List (List (List Nat))))
  | [], data, acc => if data.isEmpty then some acc.reverse else none
  | p :: ps, data, acc =>
    let w := Png.Decoder.Adam7.passWidth h.width p
    let ht := Png.Decoder.Adam7.passHeight h.height p
    if w = 0 ∨ ht = 0 then readPasses h ps data ([] :: acc)
    else
      let size := ht * (1 + h.rowBytes w)
      match passRows h w ht (data.take size) with
      | some rows =>
        readPasses h ps (data.drop size) (rows.map (fun row => pixels h.channels w row []) :: acc)
      | none => none

/-- The samples of the image, row by row and pixel by pixel, from the filtered image data of all
its passes (`png-3.md §7.2`, `png-3.md §8.1`): `none` when the data is not that of the image's
scanlines or a filter type is above 4. -/
def imageSamples (h : Header) (data : List UInt8) : Option (List Nat) :=
  if h.interlaceMethod = 0 then
    match passRows h h.width h.height data with
    | some rows => some rows.flatten
    | none => none
  else
    match readPasses h (List.range 7) data [] with
    | some passes =>
      some ((Png.Decoder.Adam7.deinterlace (α := List Nat) h.width h.height passes).flatMap
        List.flatten)
    | none => none

/-- The datastream `input` decoded under the quirks `q`, with `inflate` as the zlib, rejecting a
header that exceeds `limits`: `none` when it is rejected, else the image (the module doc has the
pipeline). -/
def decodeWith (limits : Limits) (inflate : Inflate) (q : Quirks) (input : List UInt8) :
    Option Image := do
  let chunks ← Png.Decoder.Chunk.parse q input
  let kept ← Png.Decoder.Sequence.effective q chunks
  let h ← readHeader kept
  guard (h.width ≤ limits.maxWidth ∧ h.height ≤ limits.maxHeight)
  let col ← colours q h {} kept
  guard (h.colorType != 3 || col.palette.isSome)
  let data ← Png.Decoder.Zlib.decompress q inflate (rowSizes h) (1 + h.rowBytes h.width)
    (payloads kept)
  let samples ← imageSamples h data
  let palette := col.palette.getD []
  guard (h.colorType != 3 || q.allowIndexBeyondPalette || samples.all (· < palette.length))
  pure { width := h.width, height := h.height, bitDepth := h.bitDepth, colorType := h.colorType,
         interlaced := h.interlaceMethod != 0, palette, trns := col.trns, samples }

/-- The datastream `input` decoded under the quirks `q`, with `inflate` as the zlib, within libpng's
default limits (`Limits.libpng`): `none` when it is rejected, else the image. -/
def decode (inflate : Inflate) (q : Quirks) (input : List UInt8) : Option Image :=
  decodeWith Limits.libpng inflate q input

/-- `img` is what the datastream `input` decodes to under the quirks `q`, with `inflate` as the
zlib. -/
def Decodes (inflate : Inflate) (q : Quirks) (input : List UInt8) (img : Image) : Prop :=
  decode inflate q input = some img

end Png.Decoder.Decode
