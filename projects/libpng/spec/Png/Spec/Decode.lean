import Png.Spec.Adam7
import Png.Spec.Chunk
import Png.Spec.Filter
import Png.Spec.Header
import Png.Spec.Outcome
import Png.Spec.Palette
import Png.Spec.Quirks
import Png.Spec.Scanline
import Png.Spec.Sequence
import Png.Spec.Zlib

/-!
# PNG: what a datastream decodes to

`decode o inflate q input` is the image that the datastream `input` stands for, or `none` when it
is an error: the whole of the standard (`standard/png-3.md`), for every `Png.Spec.Quirks` `q`,
every abstract inflate `inflate` (`Png.Spec.Zlib.Inflate`) and every order `o` of the checks
the standard leaves open (`Png.Spec.Sequence.CheckOrder`), put together from the other parts of
`Png.Spec`. `Decodes o inflate q input img` says that `img` is that image. With `Quirks.strict`
it is the datastream as a validating decoder reads it. With `Quirks.libpng` and
`CheckOrder.libpng` it is what libpng 1.6.59's progressive reader, in its default configuration,
gives the reference application of `docs/PLAN.md` (the whole datastream in one
`png_process_data` call). With any other `q` it is the
standard with exactly the departures that `q` has on.

## The pipeline

1. `Chunk.parse q` frames the datastream: the signature and the chunks, their CRCs recorded and
   not judged (`png-3.md §5.2`, `png-3.md §5.3`).
2. `Sequence.effective o q` keeps the chunks that take part in decoding, in order, with the
   checks of one chunk in the order `o` where the standard leaves it open
   (`Sequence.CheckOrder`). It rejects a datastream whose chunks are out of place, repeated or
   have a wrong CRC (`png-3.md §5.6`, `png-3.md §13.1`) unless a departure of `q` accepts it,
   which can leave a chunk out of the list. The chunks it keeps end with IEND
   (`png-3.md §11.2.4`) and have an IHDR, one or more IDAT chunks in a row (`png-3.md §11.2.3`)
   and, for an indexed image, a PLTE.
3. `readHeader`: the IHDR chunk is the first chunk of the type `IHDR` of that list, **not its
   head**: with `Quirks.allowUnknownBeforeIhdr` the list keeps an unknown ancillary chunk in front
   of it. `Header.parse` reads its data (`png-3.md §11.2.1`).
4. `colours`: the PLTE and tRNS chunks that remain are read in order by `Palette.plte` and
   `Palette.trns`, which say whether a chunk is used (`keep`), is taken as if it were absent
   (`drop`) or makes the datastream an error (`reject`): `png-3.md §11.2.2`,
   `png-3.md §11.3.1.1`, `png-3.md §13.1`. An indexed image without a PLTE chunk is an error
   (`png-3.md §11.2.2`), which `Sequence.effective` already guarantees and `decode` states again.
5. `payloads`: the data fields of the IDAT chunks that remain, in order. `Zlib.decompress` takes
   them as they are, not as their concatenation, which is the zlib datastream of `png-3.md §10.2`:
   where the chunks end decides what libpng's reading makes of what follows the last row
   (`Png.Spec.Zlib`, "`readImage`"). The rows are those of `Scanline.rowSizes h` and the room of a
   call after the last row is `1 + h.rowBytes h.width`, as `Png.Spec.Zlib` says. The result is the
   filtered image data (`png-3.md §10.2`).
6. `imageRows`: that data is the scanlines of the passes of the image, one pass after the other
   (`png-3.md §7.3`, `png-3.md §8.1`): one pass for interlace method 0 and seven for Adam7, of which
   an empty one has no scanline and so no filter type byte (`png-3.md §9.1`, `png-3.md §13.10`; the
   others are those of `Scanline.passSizes`). For each pass `Filter.unfilter` reconstructs the
   scanlines, with `Filter.bytesPerPixel h.bitsPerPixel` bytes to the pixel and zeros before the
   first one (`png-3.md §9.2`), `Scanline.unpackRow` reads `width * channels` samples from each
   (`png-3.md §7.2`), and the samples are cut into pixels, `channels` of them each.
   `Adam7.deinterlace` puts the reduced images of the seven passes back together into the rows of
   the image (`png-3.md §8.1`); an image without interlacing is its one pass.
7. The samples of the image are those of its rows of pixels, row by row and pixel by pixel, as the
   file stores them (a 1-bit sample is 0 or 1). In an indexed image each is the index of an entry
   of the palette, or the image is an error: `png-3.md §11.2.2` calls a pixel value out of range
   an error, and `png-3.md §13.1` has a viewer show it as opaque black, which an outcome of
   indexes does not show. `Quirks.allowIndexBeyondPalette` keeps such a sample as it is, as libpng's
   progressive reader does. It runs the row transformations, the index check among them
   (`pngrtran.c:5115-5120`), only when the application has set one (`pngpread.c:637-639`; the
   sequential reader runs them for the check too, `pngread.c:476-481`), and the check only records
   the largest index (`pngtrans.c:728-826`). The report, a benign error, is in `png_read_end`
   (`pngread.c:695-700`), which the progressive reader does not call. `decode` reads this field
   itself; the parts read the others.

`Image.palette` is the PLTE entries that were kept, also for colour types 2 and 6, `Image.trns` is
the data that `Palette.trns` kept and `Image.interlaced` says whether the interlace method is 1.
The other ancillary chunks are not interpreted (`docs/PLAN.md`, scope of v1).

## Choices

* Every stage is a function of its own, so that each can be stated about and tested alone; `decode`
  only composes them. The module has no `Limits`: the standard bounds an image by the four-byte
  integers of its header only (`png-3.md §7.1`), which `Header.parse` enforces, and the
  decoder's limits of libpng's default configuration are its own (`Png.Decoder.Decode`).
* A pixel is the list of its samples, a reduced image or an image is a list of rows of pixels
  (`Rows`), so that `Adam7.deinterlace`, generic in the pixel, serves for samples of every depth.
  The samples of the image are its rows' pixels' samples, flattened.
* `readPasses` takes the sizes of the passes it reads, so that it reads the image of interlace
  method 0 (the one pass of `Scanline.passSizes h`) and the seven passes of Adam7 alike, an empty
  pass being `[]` and taking no byte of the data. `Adam7.deinterlace` indexes its passes by number,
  so the seven are `sevenPassSizes h`, the empty ones included, and `passSizes_eq_filter` says
  that the passes of `Scanline.passSizes h` are the others. The data must be used up: bytes left
  after the last pass are an error (`Filter.unfilter` likewise insists that the bytes of a pass
  are exactly its scanlines).
* A later PLTE or tRNS chunk replaces an earlier one that was kept. `Sequence.effective` leaves at
  most one PLTE chunk, and at most one tRNS chunk that `Palette.trns` keeps, so this does not
  happen; a tRNS chunk is read against the palette kept before it, as `Sequence` reads it.
* `Image.interlaced` is `h.interlaceMethod = 1` and an Adam7 image is one with that method:
  `Scanline.passSizes` reads every other method as method 0, and `Header.parse` has no other than
  0 and 1.
* Examples of the whole `decode` are `#guard`s (`tests/Png/Test/SpecDecode.lean`): `Chunk.parse`
  is defined by well-founded recursion, which `decide` does not unfold. The stages below do not
  use it, and have `example`s at the end of this module; those that read a chunk type use
  `decide +kernel`, as `Sequence.name` is a `String` operation.
-/

namespace Png.Spec.Decode

open Png.Spec
open Png.Spec.Chunk (Chunk IDAT)

/-- A pixel as `decode` builds it: the list of its samples, `Header.channels` of them. -/
abbrev Pixel := List Nat

/-- Rows of pixels, from the top row down and from the left pixel on: a reduced image, or the
image. -/
abbrev Rows := List (List Pixel)

/-- The header in the IHDR chunk of the retained chunks `kept`: the first chunk of the type `IHDR`,
which need not be the head of the list (`png-3.md §11.2.1`), read by `Header.parse`; `none` when
there is no such chunk or its data is not a valid header. -/
def readHeader (kept : List Chunk) : Option Header :=
  match kept.find? fun c => c.type = Sequence.name "IHDR" with
  | some ihdr => Header.parse ihdr.data
  | none => none

/-- The palette and the tRNS data that a decode keeps, as the chunks give them. -/
structure Colours where
  /-- The PLTE entries kept, `none` before a PLTE chunk is kept. -/
  palette : Option (List Palette.Rgb) := none
  /-- The tRNS data kept, `none` before a tRNS chunk is kept. -/
  trns : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- The palette and the tRNS data of the retained chunks, read in order from the colours `acc` of
the chunks before them, in an image of header `h` (`png-3.md §11.2.2`, `png-3.md §11.3.1.1`):
`none` when a chunk is rejected, and a chunk whose data is dropped is as if it were absent. A tRNS
chunk is read against the palette kept so far (`Palette.trns`). -/
def colours (q : Quirks) (h : Header) (acc : Colours) : List Chunk → Option Colours
  | [] => some acc
  | c :: cs =>
    if c.type = Sequence.name "PLTE" then
      match Palette.plte q h c.data with
      | .keep palette => colours q h { acc with palette := some palette } cs
      | .drop => colours q h acc cs
      | .reject => none
    else if c.type = Sequence.name "tRNS" then
      match Palette.trns q h (acc.palette.getD []) c.data with
      | .keep trns => colours q h { acc with trns := some trns } cs
      | .drop => colours q h acc cs
      | .reject => none
    else colours q h acc cs

/-- The data fields of the IDAT chunks of the retained chunks `kept`, in order, each on its own
(`png-3.md §10.2`, `png-3.md §11.2.3`). -/
def payloads (kept : List Chunk) : List (List UInt8) :=
  (kept.filter fun c => c.type = IDAT).map Chunk.data

/-- The `n` pixels of `channels` samples each at the start of `row`, a row of samples. -/
def pixels (channels n : Nat) (row : List Nat) : List Pixel :=
  (List.range n).map fun i => (row.drop (i * channels)).take channels

/-- The rows of pixels of a pass of `ht` scanlines of `w` pixels, from `data`, its scanlines with
their filter type bytes: reconstructed (`png-3.md §9.2`), their first `w * channels` samples read
(`png-3.md §7.2`) and cut into pixels. `none` when `data` is not exactly those scanlines or a filter
type is above 4. -/
def passRows (h : Header) (w ht : Nat) (data : List UInt8) : Option Rows :=
  (Filter.unfilter (Filter.bytesPerPixel h.bitsPerPixel) (h.rowBytes w) ht data).map fun rows =>
    rows.map fun row => pixels h.channels w (Scanline.unpackRow h.bitDepth (w * h.channels) row)

/-- The `(width, height)` of the reduced image of each of the seven passes of an Adam7 image of
header `h`, in order and the empty passes included (`png-3.md §8.1`). -/
def sevenPassSizes (h : Header) : List (Nat × Nat) :=
  (List.range 7).map fun p => (Adam7.passWidth h.width p, Adam7.passHeight h.height p)

/-- The reduced images, as rows of pixels, of the passes of the sizes `sizes` in order, cut one
after the other from `data`, the filtered image data of the passes. A pass without a pixel or
without a scanline is `[]` and takes no byte, as it has no filter type byte (`png-3.md §9.1`,
`png-3.md §13.10`). `none` when a pass fails (`passRows`), and when `data` is not all used. -/
def readPasses (h : Header) : List (Nat × Nat) → List UInt8 → Option (List Rows)
  | [], data => if data = [] then some [] else none
  | (w, ht) :: sizes, data =>
    if 0 < w ∧ 0 < ht then
      let size := ht * (1 + h.rowBytes w)
      match passRows h w ht (data.take size) with
      | some rows => (readPasses h sizes (data.drop size)).map (rows :: ·)
      | none => none
    else (readPasses h sizes data).map ([] :: ·)

/-- The rows of pixels of the image, from the filtered image data `data` of all its passes
(`png-3.md §7.2`, `png-3.md §8.1`): the seven passes put back together by `Adam7.deinterlace` with
interlace method 1, the one pass of `Scanline.passSizes h` otherwise. `none` when `data` is not
exactly the scanlines of the passes or a filter type is above 4. -/
def imageRows (h : Header) (data : List UInt8) : Option Rows :=
  if h.interlaceMethod = 1 then
    (readPasses h (sevenPassSizes h) data).map (Adam7.deinterlace h.width h.height)
  else
    (readPasses h (Scanline.passSizes h) data).map List.flatten

/-- The image that the datastream `input` decodes to with `inflate` as the zlib and under the
departures `q`, with the checks of one chunk in the order `o` (`Sequence.CheckOrder`), or `none`
when it is an error: the module doc has the pipeline. -/
def decode (o : Sequence.CheckOrder) (inflate : Zlib.Inflate) (q : Quirks) (input : List UInt8) :
    Option Outcome.Image := do
  let chunks ← Chunk.parse q input
  let kept ← Sequence.effective o q chunks
  let h ← readHeader kept
  let col ← colours q h {} kept
  guard (h.colorType ≠ 3 ∨ col.palette.isSome)
  let data ← Zlib.decompress q inflate (Scanline.rowSizes h) (1 + h.rowBytes h.width)
    (payloads kept)
  let rows ← imageRows h data
  let samples := rows.flatten.flatten
  let palette := col.palette.getD []
  guard (h.colorType ≠ 3 ∨ q.allowIndexBeyondPalette ∨ ∀ s ∈ samples, s < palette.length)
  pure { width := h.width, height := h.height, bitDepth := h.bitDepth, colorType := h.colorType,
         interlaced := decide (h.interlaceMethod = 1), palette, trns := col.trns, samples }

/-- `img` is the image that the datastream `input` decodes to with `inflate` as the zlib, under
the departures `q` and in the order `o`. -/
def Decodes (o : Sequence.CheckOrder) (inflate : Zlib.Inflate) (q : Quirks) (input : List UInt8)
    (img : Outcome.Image) : Prop :=
  decode o inflate q input = some img

/-- The passes of `Scanline.passSizes` of an Adam7 image are the non-empty ones of the seven. -/
theorem passSizes_eq_filter {h : Header} (hi : h.interlaceMethod = 1) :
    Scanline.passSizes h = (sevenPassSizes h).filter fun s => 0 < s.1 && 0 < s.2 := by
  simp [Scanline.passSizes, sevenPassSizes, hi]

-- Two pixels of three samples each.
example : pixels 3 2 [1, 2, 3, 4, 5, 6] = [[1, 2, 3], [4, 5, 6]] := by decide

-- A pass of one RGB pixel, filter type None; of two grey pixels, filter type Sub, the second
-- being 5 + 3 (`png-3.md §9.2`); of three 1-bit pixels, whose five padding bits are not read
-- (`png-3.md §7.2`); of one 16-bit pixel, most significant byte first (`png-3.md §7.1`).
example : passRows ⟨1, 1, 8, 2, 0, 0, 0⟩ 1 1 [0, 1, 2, 3] = some [[[1, 2, 3]]] := by decide
example : passRows ⟨2, 1, 8, 0, 0, 0, 0⟩ 2 1 [1, 5, 3] = some [[[5], [8]]] := by decide
example : passRows ⟨3, 1, 1, 0, 0, 0, 0⟩ 3 1 [0, 0xA5] = some [[[1], [0], [1]]] := by decide
example : passRows ⟨1, 1, 16, 0, 0, 0, 0⟩ 1 1 [0, 1, 2] = some [[[258]]] := by decide
-- A filter type above 4 is an error (`png-3.md §9.2`); so is a pass that is not all there.
example : passRows ⟨2, 1, 8, 0, 0, 0, 0⟩ 2 1 [5, 5, 3] = none := by decide
example : passRows ⟨2, 1, 8, 0, 0, 0, 0⟩ 2 1 [0, 5] = none := by decide

-- The seven passes of a 3 × 3 Adam7 image (`png-3.md §8.1`): the second and the third are empty,
-- so that their filter type bytes are not in the data.
example : sevenPassSizes ⟨3, 3, 8, 0, 0, 0, 1⟩ =
    [(1, 1), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (3, 1)] := by decide
example : readPasses ⟨3, 3, 8, 0, 0, 0, 1⟩ (sevenPassSizes ⟨3, 3, 8, 0, 0, 0, 1⟩)
      [0, 1, 0, 3, 0, 7, 9, 0, 2, 0, 8, 0, 4, 5, 6] =
    some [[[[1]]], [], [], [[[3]]], [[[7], [9]]], [[[2]], [[8]]], [[[4], [5], [6]]]] := by decide
-- The data must be used up.
example : readPasses ⟨1, 1, 8, 0, 0, 0, 0⟩ [(1, 1)] [0, 1, 2] = none := by decide
-- The image of the seven passes, and of the one pass of an image without interlacing.
example : imageRows ⟨3, 3, 8, 0, 0, 0, 1⟩ [0, 1, 0, 3, 0, 7, 9, 0, 2, 0, 8, 0, 4, 5, 6] =
    some [[[1], [2], [3]], [[4], [5], [6]], [[7], [8], [9]]] := by decide
example : imageRows ⟨2, 2, 8, 0, 0, 0, 0⟩ [0, 16, 32, 0, 48, 64] =
    some [[[16], [32]], [[48], [64]]] := by decide

-- The IHDR chunk is the first of its type, not the head: an unknown ancillary chunk can come first.
example : readHeader [⟨[0x61, 0x62, 0x43, 0x64], [9], true⟩,
    ⟨Sequence.name "IHDR", [0, 0, 0, 1, 0, 0, 0, 1, 8, 2, 0, 0, 0], true⟩] =
    some ⟨1, 1, 8, 2, 0, 0, 0⟩ := by decide +kernel
example : readHeader [⟨Sequence.name "IEND", [], true⟩] = none := by decide +kernel

-- One payload for each IDAT chunk, an empty one included.
example : payloads [⟨IDAT, [1, 2], true⟩, ⟨[0x61, 0x62, 0x43, 0x64], [9], true⟩, ⟨IDAT, [], true⟩,
    ⟨IDAT, [3], true⟩] = [[1, 2], [], [3]] := by decide

-- The palette of an indexed image and the alpha values that follow it.
example : colours .strict ⟨1, 1, 1, 3, 0, 0, 0⟩ {}
    [⟨Sequence.name "PLTE", [1, 2, 3, 4, 5, 6], true⟩, ⟨Sequence.name "tRNS", [128], true⟩] =
    some { palette := some [(1, 2, 3), (4, 5, 6)], trns := some [128] } := by decide +kernel
-- A PLTE chunk in a grey image is an error, or with `ignorePlteInGrey` taken as if it were absent.
example : colours .strict ⟨1, 1, 8, 0, 0, 0, 0⟩ {}
    [⟨Sequence.name "PLTE", [1, 2, 3], true⟩] = none := by decide +kernel
example : colours .libpng ⟨1, 1, 8, 0, 0, 0, 0⟩ {}
    [⟨Sequence.name "PLTE", [1, 2, 3], true⟩] = some {} := by decide +kernel

end Png.Spec.Decode
