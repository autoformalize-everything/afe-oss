import Png.Spec.Crc
import Png.Spec.Decode

/-!
Unit tests of `Png.Spec.Decode`: the stages of the pipeline (the header found by its type, the
PLTE and tRNS chunks, the IDAT payloads, the passes cut from the data and put back together), and
the whole `decode` on datastreams built here, chunk by chunk with their CRCs and a stored zlib
stream: every colour type and bit depth, interlaced and not, with each filter type, palettes and
tRNS data, and the rejections of the data and of the palette indexes. The expected samples of the
curated images are those of an independent encoder (an image packed into scanlines, cut into the
passes of Adam7 and filtered forwards by `png-3.md §9.2`) which libpng 1.6.59's reference
application (`fuzz/ffi/libpng_app.c`) returned unchanged, not of this module; the stages' values
are worked out by hand from `png-3.md §7.2` and `png-3.md §8.1`. The 21 quirk witnesses are in
`checks/spec/decode.lean`.
-/

open Png.Spec Png.Spec.Decode Png.Spec.Outcome Png.Spec.Zlib
open Png.Spec.Chunk (Chunk signature)

namespace Png.Test.SpecDecode

/-- `decode` with libpng's order of the checks of one chunk (`Png.Spec.Sequence.CheckOrder`): the
orders differ only on a chunk that fails two checks, which `Png.Test.SpecSequence` tests in every
order. -/
def dec : Inflate → Quirks → List UInt8 → Option Image := decode .libpng

/-- A chunk: its length, type, data and the CRC of the type and the data (`png-3.md §5.3`). -/
def chunk (type : String) (data : List UInt8) : List UInt8 :=
  let t := type.toUTF8.toList
  be32 data.length ++ t ++ data ++ be32 (Png.Spec.Crc.chunkCrc t data).toNat

/-- The zlib stream of one stored block holding `data`, at most 65535 bytes, which is all a stored
block of deflate holds (RFC 1951): the two header bytes, the block and the check value of the zlib
format (`png-3.md §10.1`). -/
def zlibStored (data : List UInt8) : List UInt8 :=
  let n := data.length
  [0x78, 0x01, 1, (n % 256).toUInt8, (n / 256).toUInt8, ((65535 - n) % 256).toUInt8,
    ((65535 - n) / 256).toUInt8] ++ data ++ be32 (adler32 data).toNat

/-- The header data of an image of these fields. -/
def ihdr (w h depth color interlace : Nat) : List UInt8 :=
  be32 w ++ be32 h ++ [depth.toUInt8, color.toUInt8, 0, 0, interlace.toUInt8]

/-- A datastream: the signature, the IHDR chunk, the bytes `before` the image data, an IDAT chunk
for each of `idats` and IEND. -/
def stream (w h depth color interlace : Nat) (before : List UInt8) (idats : List (List UInt8)) :
    List UInt8 :=
  signature ++ chunk "IHDR" (ihdr w h depth color interlace) ++ before ++
    (idats.map (chunk "IDAT")).flatten ++ chunk "IEND" []

/-- A datastream whose one IDAT chunk holds the stored zlib stream of `data`. -/
def png (w h depth color interlace : Nat) (data : List UInt8) (before : List UInt8 := []) :
    List UInt8 :=
  stream w h depth color interlace before [zlibStored data]

/-- The bytes 1, 2, ... `n`, modulo 256. -/
def ramp (n : Nat) : List UInt8 := (List.range n).map fun i => (i + 1).toUInt8

/-- The palette entries that the bytes of a PLTE chunk spell. -/
def rgbs : List UInt8 → List (UInt8 × UInt8 × UInt8)
  | r :: g :: b :: rest => (r, g, b) :: rgbs rest
  | _ => []

/-- The PLTE chunk of `plte` unless it is empty, then the tRNS chunk of `trns` if there is one. -/
def colourChunks (plte : List UInt8) (trns : Option (List UInt8)) : List UInt8 :=
  (if plte.isEmpty then [] else chunk "PLTE" plte) ++
    (match trns with | some t => chunk "tRNS" t | none => [])

/-- Whether the filtered image data `data`, in a datastream of an image with these header fields,
the palette bytes `plte` and the tRNS bytes `trns`, decodes under `Quirks.strict` and under
`Quirks.libpng` to an image with these `samples`, the palette and the tRNS data as they are. -/
def decodesTo (w h depth color interlace : Nat) (data : List UInt8) (samples : List Nat)
    (plte : List UInt8 := []) (trns : Option (List UInt8) := none) : Bool :=
  let img : Image :=
    { width := w, height := h, bitDepth := depth, colorType := color, interlaced := interlace == 1,
      palette := rgbs plte, trns, samples }
  [Quirks.strict, Quirks.libpng].all fun q =>
    dec stored q (png w h depth color interlace data (colourChunks plte trns)) == some img

/-- Whether the datastream is rejected under `Quirks.strict` and under `Quirks.libpng`. -/
def rejected (input : List UInt8) : Bool :=
  [Quirks.strict, Quirks.libpng].all fun q => (dec stored q input).isNone

/-- The 2x2 grey image of `checks/spec/decode.lean`'s `minimal`, the bytes of that check. -/
def minimal : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

-- The builders write the bytes of `minimal`, which `checks/spec/decode.lean` has.
#guard png 2 2 8 0 0 [0, 16, 32, 0, 48, 64] == minimal
#guard decodesTo 2 2 8 0 0 [0, 16, 32, 0, 48, 64] [16, 32, 48, 64]
#guard encode (dec stored .strict minimal) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]
#guard dec stored .libpng minimal == dec stored .strict minimal
example (o : Png.Spec.Sequence.CheckOrder) (z : Inflate) (q : Quirks) (x : List UInt8) (i : Image) :
    Decodes o z q x i ↔ decode o z q x = some i := Iff.rfl

/-! ### Every colour type and bit depth, each filter type, interlaced and not -/

-- In each vector the filter types of the scanlines cycle from None to Paeth, from the type of the
-- first scanline on, and the padding bits of the scanlines of a depth below 8 are random.

-- grey 1-bit 9x2: the padding bits of each scanline are never read
#guard decodesTo 9 2 1 0 0
  [0, 47, 33, 1, 91, 203]
  [0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0]

-- grey 2-bit 5x3: every filter type but one
#guard decodesTo 5 3 2 0 0
  [1, 2, 77, 2, 162, 17, 3, 169, 229]
  [0, 0, 0, 2, 1, 2, 2, 1, 0, 1, 3, 3, 2, 3, 2]

-- grey 4-bit 3x3: Average, Paeth, None
#guard decodesTo 3 3 4 0 0
  [3, 116, 125, 4, 126, 15, 0, 248, 112]
  [7, 4, 11, 15, 2, 0, 15, 8, 7]

-- grey 8-bit 3x3: Paeth, None, Sub
#guard decodesTo 3 3 8 0 0
  [4, 120, 35, 153, 0, 202, 245, 79, 1, 46, 244, 232]
  [120, 155, 52, 202, 245, 79, 46, 34, 10]

-- grey 16-bit 2x3: two bytes to the pixel
#guard decodesTo 2 3 16 0 0
  [1, 130, 201, 53, 200, 2, 140, 16, 55, 213, 3, 120, 23, 100, 24]
  [33481, 46993, 3801, 61030, 32643, 6796]

-- RGB 8-bit 3x3: three bytes to the pixel
#guard decodesTo 3 3 8 2 0
  [1, 41, 248, 133, 233, 8, 197, 222, 191, 89, 2, 226, 147, 117, 83, 211, 230, 114, 200, 138, 3,
   212, 102, 178, 26, 18, 81, 86, 132, 14]
  [41, 248, 133, 18, 0, 74, 240, 191, 163, 11, 139, 250, 101, 211, 48, 98, 135, 45, 217, 171, 47,
   185, 209, 128, 227, 48, 100]

-- RGB 16-bit 2x2: six bytes to the pixel
#guard decodesTo 2 2 16 2 0
  [3, 165, 205, 77, 60, 202, 38, 198, 82, 255, 248, 203, 30, 4, 22, 110, 208, 118, 163, 198, 251,
   247, 15, 79, 174, 26]
  [42445, 19772, 51750, 6328, 9494, 12337, 47931, 7602, 28140, 4914, 11265, 56838]

-- grey+alpha 8-bit 2x3
#guard decodesTo 2 3 8 4 0
  [2, 116, 189, 192, 64, 3, 40, 184, 154, 27, 4, 28, 85, 107, 164]
  [116, 189, 192, 64, 98, 22, 43, 70, 126, 107, 205, 15]

-- grey+alpha 16-bit 2x2
#guard decodesTo 2 2 16 4 0
  [4, 237, 15, 191, 34, 155, 182, 135, 204, 0, 95, 78, 3, 75, 173, 57, 237, 108]
  [60687, 48930, 35013, 18158, 24398, 843, 44345, 60780]

-- RGBA 8-bit 3x2
#guard decodesTo 3 2 8 6 0
  [3, 16, 219, 247, 7, 97, 127, 128, 139, 30, 155, 125, 96, 4, 22, 164, 193, 15, 110, 200, 253, 53,
   0, 128, 209, 38]
  [16, 219, 247, 7, 105, 236, 251, 142, 82, 17, 250, 167, 38, 127, 184, 22, 215, 71, 181, 195, 215,
   145, 134, 233]

-- RGBA 16-bit 1x2: eight bytes to the pixel
#guard decodesTo 1 2 16 6 0
  [4, 231, 158, 238, 105, 231, 86, 97, 58, 0, 94, 139, 243, 151, 95, 82, 48, 48]
  [59294, 61033, 59222, 24890, 24203, 62359, 24402, 12336]

-- indexed 1-bit 9x2: a two-entry palette and a one-byte tRNS
#guard decodesTo 9 2 1 3 0
  [0, 235, 140, 1, 141, 128]
  [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0]
  (plte := [9, 8, 7, 200, 100, 50])
  (trns := some [77])

-- indexed 2-bit 5x3: a four-entry palette and a two-byte tRNS
#guard decodesTo 5 3 2 3 0
  [2, 165, 103, 3, 2, 254, 4, 57, 174]
  [2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 2, 0, 3, 1, 0]
  (plte := [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120])
  (trns := some [0, 128])

-- indexed 4-bit 3x3: a sixteen-entry palette
#guard decodesTo 3 3 4 3 0
  [1, 55, 86, 2, 82, 154, 3, 165, 97]
  [3, 7, 8, 8, 9, 2, 14, 9, 14]
  (plte := ramp 48)

-- indexed 8-bit 3x2: a three-entry palette
#guard decodesTo 3 2 8 3 0
  [0, 0, 0, 2, 1, 2, 254, 0]
  [0, 0, 2, 2, 0, 0]
  (plte := [1, 2, 3, 4, 5, 6, 7, 8, 9])
  (trns := some [5, 6, 7])

-- grey tRNS: the transparent grey sample
#guard decodesTo 2 2 8 0 0
  [0, 185, 240, 1, 246, 155]
  [185, 240, 246, 145]
  (trns := some [0, 7])

-- RGB tRNS: the transparent colour
#guard decodesTo 2 2 8 2 0
  [0, 212, 155, 187, 148, 89, 142, 1, 56, 13, 127, 140, 201, 2]
  [212, 155, 187, 148, 89, 142, 56, 13, 127, 196, 214, 129]
  (trns := some [0, 1, 0, 2, 0, 3])

-- RGB with a suggested palette
#guard decodesTo 2 2 8 2 0
  [0, 92, 62, 229, 171, 122, 101, 1, 250, 252, 93, 251, 155, 141]
  [92, 62, 229, 171, 122, 101, 250, 252, 93, 245, 151, 234]
  (plte := [1, 2, 3, 4, 5, 6])

-- grey 8-bit 3x3 interlaced: passes 2 and 3 (standard numbering) are empty
#guard decodesTo 3 3 8 0 1
  [0, 22, 1, 102, 2, 75, 55, 3, 61, 4, 72, 0, 201, 177, 148]
  [22, 61, 102, 201, 177, 148, 75, 133, 55]

-- grey 1-bit 9x9 interlaced: the scanlines of a pass are padded each
#guard decodesTo 9 9 1 0 1
  [1, 13, 2, 115, 3, 22, 4, 42, 0, 20, 1, 113, 2, 186, 3, 48, 4, 231, 0, 36, 1, 216, 2, 209, 3, 244,
   4, 90, 0, 174, 1, 60, 129, 2, 203, 246, 3, 216, 157, 4, 103, 135]
  [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0,
   1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0]

-- grey 2-bit 6x7 interlaced
#guard decodesTo 6 7 2 0 1
  [2, 67, 3, 215, 4, 15, 0, 241, 1, 18, 2, 212, 3, 221, 4, 231, 0, 16, 1, 144, 2, 225, 3, 212, 190,
   4, 40, 145, 0, 54, 252]
  [1, 3, 3, 2, 3, 1, 3, 1, 1, 0, 0, 2, 3, 0, 1, 1, 1, 0, 3, 3, 3, 0, 2, 3, 0, 2, 0, 1, 0, 0, 0, 3,
   1, 2, 3, 3, 1, 1, 0, 3, 1, 0]

-- grey 4-bit 7x5 interlaced
#guard decodesTo 7 5 4 0 1
  [3, 75, 4, 94, 0, 149, 1, 11, 2, 118, 3, 24, 201, 4, 126, 192, 0, 9, 110, 1, 72, 142, 2, 39, 129,
   165, 220, 3, 30, 81, 222, 20]
  [4, 7, 0, 14, 5, 3, 11, 2, 7, 8, 1, 10, 5, 13, 1, 0, 8, 9, 13, 6, 5, 3, 1, 10, 10, 8, 5, 12, 9, 4,
   8, 8, 5, 13, 1]

-- grey 8-bit 5x5 interlaced: all seven passes
#guard decodesTo 5 5 8 0 1
  [4, 148, 0, 216, 1, 220, 54, 2, 8, 3, 25, 4, 227, 142, 155, 0, 42, 157, 1, 7, 225, 2, 176, 129, 3,
   194, 86, 231, 65, 87, 4, 116, 245, 212, 216, 51]
  [148, 42, 8, 157, 216, 194, 183, 66, 98, 136, 227, 7, 113, 232, 12, 54, 43, 255, 215, 10, 220,
   183, 29, 105, 18]

-- grey 16-bit 3x2 interlaced
#guard decodesTo 3 2 16 0 1
  [0, 196, 6, 1, 111, 192, 2, 93, 124, 3, 85, 172, 57, 10, 37, 136]
  [50182, 23932, 28608, 21932, 25440, 22200]

-- RGB 8-bit 3x3 interlaced: pixels of three samples
#guard decodesTo 3 3 8 2 1
  [1, 193, 7, 109, 2, 130, 17, 156, 3, 50, 182, 212, 210, 202, 186, 4, 156, 242, 21, 0, 180, 96, 82,
   1, 217, 49, 63, 139, 112, 29, 83, 79, 217]
  [193, 7, 109, 156, 242, 21, 130, 17, 156, 217, 49, 63, 100, 161, 92, 183, 240, 53, 50, 182, 212,
   180, 96, 82, 235, 37, 36]

-- RGB 16-bit 2x2 interlaced: four of the seven passes are empty
#guard decodesTo 2 2 16 2 1
  [4, 103, 207, 105, 10, 221, 107, 0, 29, 15, 65, 120, 244, 90, 1, 21, 94, 87, 222, 219, 244, 103,
   196, 122, 156, 140, 113]
  [26575, 26890, 56683, 7439, 16760, 62554, 5470, 22494, 56308, 31778, 53626, 26469]

-- grey+alpha 8-bit 4x4 interlaced
#guard decodesTo 4 4 8 4 1
  [2, 245, 141, 3, 37, 33, 4, 40, 217, 185, 218, 0, 146, 100, 130, 170, 1, 213, 26, 49, 218, 2, 129,
   190, 206, 93, 126, 122, 251, 36, 3, 65, 231, 5, 35, 179, 187, 39, 111]
  [245, 141, 146, 100, 37, 33, 130, 170, 129, 190, 206, 93, 126, 122, 251, 36, 40, 217, 213, 26,
   225, 179, 6, 244, 129, 70, 172, 116, 72, 50, 200, 154]

-- RGBA 8-bit 5x3 interlaced
#guard decodesTo 5 3 8 6 1
  [3, 57, 66, 91, 115, 4, 208, 122, 35, 48, 0, 109, 73, 200, 83, 1, 16, 219, 249, 191, 73, 154, 95,
   223, 12, 170, 77, 25, 2, 67, 237, 213, 107, 67, 96, 103, 14, 3, 48, 75, 25, 144, 23, 71, 154, 8,
   4, 215, 161, 66, 90, 179, 214, 163, 233, 220, 143, 172, 66, 194, 136, 174, 80, 45, 217, 125, 78]
  [57, 66, 91, 115, 67, 237, 213, 107, 109, 73, 200, 83, 67, 96, 103, 14, 208, 122, 35, 48, 215,
   161, 66, 90, 138, 119, 229, 67, 102, 6, 145, 133, 40, 142, 63, 213, 85, 103, 188, 35, 16, 219,
   249, 191, 81, 193, 131, 197, 89, 117, 88, 158, 97, 215, 15, 113, 101, 31, 165, 183]

-- RGBA 16-bit 2x3 interlaced
#guard decodesTo 2 3 16 6 1
  [1, 38, 248, 177, 16, 147, 195, 44, 104, 2, 214, 216, 102, 16, 228, 248, 87, 67, 3, 176, 8, 201,
   44, 212, 187, 9, 140, 4, 192, 83, 21, 253, 252, 50, 91, 2, 0, 16, 143, 53, 28, 227, 176, 115, 25,
   178, 250, 43, 201, 254, 235, 168, 153]
  [9976, 45328, 37827, 11368, 45064, 51500, 54459, 2444, 4239, 13596, 58288, 29465, 45818, 11209,
   65259, 43161, 55000, 26128, 58616, 22339, 28763, 56873, 53485, 25742]

-- indexed 4-bit 4x3 interlaced: a sixteen-entry palette and a three-byte tRNS
#guard decodesTo 4 3 4 3 1
  [2, 145, 3, 106, 4, 32, 0, 8, 1, 231, 2, 28, 196]
  [9, 0, 6, 8, 1, 12, 12, 4, 2, 14, 0, 7]
  (plte := ramp 48)
  (trns := some [255, 0, 7])

-- indexed 8-bit 5x5 interlaced: a four-entry palette
#guard decodesTo 5 5 8 3 1
  [0, 0, 1, 3, 2, 0, 1, 3, 1, 4, 0, 0, 2, 1, 3, 1, 1, 2, 2, 0, 255, 3, 0, 1, 4, 1, 255, 0, 0, 3, 0,
   2, 1, 1, 1, 3]
  [0, 1, 1, 3, 3, 1, 0, 0, 0, 3, 2, 1, 1, 2, 3, 2, 1, 1, 1, 3, 0, 0, 1, 2, 1]
  (plte := [6, 240, 57, 201, 72, 22, 71, 57, 118, 71, 75, 16])

-- grey 1-bit 1x1 interlaced: only the first pass
#guard decodesTo 1 1 1 0 1
  [0, 20]
  [0]

-- grey 8-bit 1x9 interlaced: one column
#guard decodesTo 1 9 8 0 1
  [1, 85, 2, 59, 3, 95, 4, 141, 0, 246, 1, 119, 2, 126, 3, 42, 4, 63]
  [85, 119, 141, 245, 95, 164, 246, 227, 144]

-- grey 8-bit 9x1 interlaced: one row
#guard decodesTo 9 1 8 0 1
  [4, 182, 230, 0, 199, 1, 117, 172, 2, 14, 15, 186, 217]
  [182, 14, 117, 15, 199, 186, 33, 217, 156]

-- grey 8-bit 8x8 interlaced: the seven passes of one pattern
#guard decodesTo 8 8 8 0 1
  [0, 171, 1, 146, 2, 150, 225, 3, 174, 42, 4, 121, 126, 0, 191, 174, 26, 120, 1, 50, 143, 164, 97,
   2, 67, 78, 221, 31, 3, 235, 209, 30, 145, 4, 70, 68, 242, 205, 0, 37, 207, 226, 3, 1, 140, 47,
   118, 137, 74, 1, 44, 204, 2, 156, 149, 125, 154, 33, 239, 135, 45, 3, 179, 135, 39, 124, 144,
   181, 51, 135, 4, 189, 94, 247, 111, 242, 238, 132, 143]
  [171, 67, 174, 78, 146, 221, 129, 31, 140, 187, 49, 186, 4, 5, 49, 253, 191, 12, 174, 254, 26, 11,
   120, 166, 40, 80, 174, 84, 37, 244, 184, 42, 150, 82, 39, 66, 225, 253, 165, 202, 199, 18, 135,
   233, 23, 58, 172, 242, 50, 37, 193, 207, 101, 226, 198, 3, 132, 112, 126, 88, 9, 40, 48, 59]

-- grey 8-bit 17x3 interlaced: the pattern repeats
#guard decodesTo 17 3 8 0 1
  [2, 168, 137, 176, 3, 40, 19, 4, 10, 80, 96, 64, 0, 213, 106, 131, 120, 151, 43, 154, 85, 32, 1,
   29, 116, 111, 126, 95, 172, 71, 247, 2, 161, 108, 18, 110, 10, 239, 152, 147, 3, 202, 23, 138,
   241, 21, 223, 233, 98, 19, 204, 41, 3, 214, 197, 155, 200, 76]
  [168, 29, 10, 145, 40, 0, 90, 126, 137, 221, 186, 137, 39, 208, 250, 199, 176, 202, 124, 200, 85,
   63, 254, 104, 150, 94, 251, 166, 86, 1, 197, 253, 70, 111, 213, 190, 106, 253, 131, 18, 120, 236,
   151, 231, 43, 120, 154, 104, 85, 90, 32]

/-! ### The stages of the pipeline -/

/-- A header of the given fields: 8-bit greyscale unless said otherwise. -/
def hdr (w h : Nat) (interlace : Nat := 0) (depth : Nat := 8) (color : Nat := 0) : Header :=
  { width := w, height := h, bitDepth := depth, colorType := color, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := interlace }

/-- A chunk as `Chunk.parse` frames it, with a right CRC. -/
def mk (type : String) (data : List UInt8 := []) : Chunk :=
  { type := type.toUTF8.toList, data, crcOk := true }

-- `readHeader`: the IHDR chunk is found by its type, not as the head of the list: the first
-- chunk of that type (`png-3.md §11.2.1`).
#guard readHeader [mk "IHDR" (ihdr 2 3 8 0 0), mk "IDAT", mk "IEND"] == some (hdr 2 3)
#guard readHeader [mk "teSt" [1, 2], mk "IHDR" (ihdr 2 3 8 0 0), mk "IEND"] == some (hdr 2 3)
#guard readHeader [mk "teSt", mk "teST", mk "IHDR" (ihdr 4 1 16 6 1)] == some (hdr 4 1 1 16 6)
#guard readHeader [mk "IHDR" (ihdr 2 3 8 0 0), mk "IHDR" (ihdr 4 5 8 0 0)] == some (hdr 2 3)
-- no IHDR chunk, or one whose data is not a valid header
#guard readHeader [mk "IDAT", mk "IEND"] == none
#guard readHeader [] == none
#guard readHeader [mk "IHDR" [1, 2, 3]] == none
#guard readHeader [mk "IHDR" (ihdr 0 3 8 0 0)] == none
#guard readHeader [mk "IHDR" (ihdr 2 3 3 0 0)] == none
#guard readHeader [mk "IHDR" (ihdr 2 3 8 0 2)] == none
-- an invalid first IHDR chunk is not skipped for a later valid one
#guard readHeader [mk "IHDR" (ihdr 0 3 8 0 0), mk "IHDR" (ihdr 2 3 8 0 0)] == none

-- `payloads`: the data fields of the IDAT chunks, each on its own, empty ones included
#guard payloads [mk "IHDR" (ihdr 2 3 8 0 0), mk "IDAT" [1, 2], mk "IDAT", mk "IDAT" [4],
  mk "IEND"] == [[1, 2], [], [4]]
#guard payloads [mk "IHDR" (ihdr 2 3 8 0 0), mk "IEND"] == []

-- `colours`: no PLTE or tRNS chunk, nothing kept
#guard colours .strict (hdr 2 1) {} [mk "IDAT", mk "IEND"] == some {}
-- a PLTE chunk is kept, in an indexed image (`png-3.md §11.2.2`) and in a truecolour one
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3, 4, 5, 6]] ==
  some { palette := some [(1, 2, 3), (4, 5, 6)] }
#guard colours .strict (hdr 2 1 0 8 2) {} [mk "PLTE" [1, 2, 3]] ==
  some { palette := some [(1, 2, 3)] }
-- the colours of the chunks before are carried on
#guard colours .strict (hdr 2 1 0 8 2) { trns := some [7] } [mk "PLTE" [1, 2, 3]] ==
  some { palette := some [(1, 2, 3)], trns := some [7] }
-- a later chunk replaces an earlier one that was kept
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3], mk "PLTE" [4, 5, 6]] ==
  some { palette := some [(4, 5, 6)] }
-- a tRNS chunk of an indexed image is measured against the palette kept before it: not more alpha
-- values than entries (`png-3.md §11.3.1.1`), and none at all if there is no palette
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [9, 8]] ==
  some { palette := some [(1, 2, 3), (4, 5, 6)], trns := some [9, 8] }
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [9]] ==
  some { palette := some [(1, 2, 3), (4, 5, 6)], trns := some [9] }
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [9, 8, 7]] ==
  none
#guard colours .strict (hdr 2 1 0 2 3) {} [mk "tRNS" [9]] == none
-- `reject` is no image, `drop` is as if the chunk were absent (`ignoreInvalidTrns`)
#guard colours .libpng (hdr 2 1 0 2 3) {} [mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [9, 8, 7]] ==
  some { palette := some [(1, 2, 3), (4, 5, 6)] }
#guard colours .libpng (hdr 2 1) {} [mk "tRNS" [7]] == some {}
#guard colours .strict (hdr 2 1) {} [mk "tRNS" [7]] == none
-- a grey or truecolour tRNS chunk keeps its two or six bytes
#guard colours .strict (hdr 2 1) {} [mk "tRNS" [0, 7]] == some { trns := some [0, 7] }
#guard colours .strict (hdr 1 1 0 8 2) {} [mk "tRNS" [0, 1, 0, 2, 0, 3]] ==
  some { trns := some [0, 1, 0, 2, 0, 3] }
-- the unused high bits of a sample are masked to 0 (`png-3.md §11.3.1.1`), or kept by libpng
#guard colours .strict (hdr 2 1 0 4) {} [mk "tRNS" [0x12, 0x34]] == some { trns := some [0, 4] }
#guard colours .libpng (hdr 2 1 0 4) {} [mk "tRNS" [0x12, 0x34]] ==
  some { trns := some [0x12, 0x34] }
-- a PLTE chunk in a greyscale image is rejected, or dropped (`ignorePlteInGrey`)
#guard colours .strict (hdr 2 1) {} [mk "PLTE" [1, 2, 3]] == none
#guard colours .libpng (hdr 2 1) {} [mk "PLTE" [1, 2, 3]] == some {}
-- other chunks are not read
#guard colours .strict (hdr 2 1) {} [mk "gAMA" [0, 0, 0, 1], mk "IDAT", mk "IEND"] == some {}

-- `pixels`: the samples of a row cut into pixels of `channels` samples
#guard pixels 3 2 [1, 2, 3, 4, 5, 6] == [[1, 2, 3], [4, 5, 6]]
#guard pixels 1 3 [7, 8, 9] == [[7], [8], [9]]
#guard pixels 2 0 [] == []
#guard pixels 4 1 [1, 2, 3, 4] == [[1, 2, 3, 4]]

-- `passRows`: the scanlines reconstructed, their samples unpacked, in pixels (`png-3.md §9.2`,
-- `png-3.md §7.2`). Two 8-bit grey scanlines of three pixels, None and Sub:
#guard passRows (hdr 3 2) 3 2 [0, 1, 2, 3, 1, 4, 5, 6] == some [[[1], [2], [3]], [[4], [9], [15]]]
-- Up, the prior row being the reconstructed one; Average; Paeth
#guard passRows (hdr 2 2) 2 2 [0, 10, 20, 2, 1, 2] == some [[[10], [20]], [[11], [22]]]
#guard passRows (hdr 2 2) 2 2 [0, 10, 20, 3, 2, 4] == some [[[10], [20]], [[7], [17]]]
#guard passRows (hdr 2 2) 2 2 [0, 10, 20, 4, 1, 1] == some [[[10], [20]], [[11], [21]]]
-- one 16-bit RGB pixel: three samples of two bytes, most significant first
#guard passRows (hdr 1 1 0 16 2) 1 1 [0, 1, 2, 3, 4, 5, 6] == some [[[258, 772, 1286]]]
-- an RGBA pixel of 8 bits
#guard passRows (hdr 2 1 0 8 6) 2 1 [0, 1, 2, 3, 4, 5, 6, 7, 8] ==
  some [[[1, 2, 3, 4], [5, 6, 7, 8]]]
-- three 1-bit pixels, the five padding bits of the byte not read
#guard passRows (hdr 3 1 0 1) 3 1 [0, 0b10100000] == some [[[1], [0], [1]]]
#guard passRows (hdr 3 1 0 1) 3 1 [0, 0b10111111] == some [[[1], [0], [1]]]
-- a width of the pass, not of the image, sets the number of pixels and the scanline's bytes
#guard passRows (hdr 9 9 1 1) 2 1 [0, 0b01000000] == some [[[0], [1]]]
-- a filter type above 4, data that is not exactly the scanlines
#guard passRows (hdr 1 1) 1 1 [5, 0] == none
#guard passRows (hdr 1 1) 1 1 [0] == none
#guard passRows (hdr 1 1) 1 1 [0, 0, 0] == none

-- `sevenPassSizes`: the size of every pass, the empty ones too (`png-3.md §8.1`)
#guard sevenPassSizes (hdr 5 5 1) == [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1), (2, 3), (5, 2)]
#guard sevenPassSizes (hdr 3 3 1) == [(1, 1), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (3, 1)]
#guard sevenPassSizes (hdr 1 1 1) == [(1, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)]
#guard sevenPassSizes (hdr 16 16 1) ==
  [(2, 2), (2, 2), (4, 2), (4, 4), (8, 4), (8, 8), (16, 8)]
-- and the passes of `Scanline.passSizes` are the others (`passSizes_eq_filter`)
#guard [(1, 1), (2, 2), (3, 3), (5, 5), (1, 9), (9, 1), (8, 8), (17, 3), (4, 9)].all fun (w, ht) =>
  (sevenPassSizes (hdr w ht 1)).filter (fun s => 0 < s.1 && 0 < s.2) ==
    Scanline.passSizes (hdr w ht 1)

/-- The 3x3 8-bit grey image 1 to 9 in Adam7 order, with filter type 0: pass 1 is pixel 1, pass 4
is pixel 3, pass 5 is pixels 7 and 9, pass 6 is pixels 2 and 8 in two scanlines, pass 7 is pixels
4, 5 and 6; passes 2 and 3 are empty and have no filter type byte (`png-3.md §8.1`, worked out
from the pattern there). -/
def grey3Data : List UInt8 := [0, 1, 0, 3, 0, 7, 9, 0, 2, 0, 8, 0, 4, 5, 6]

-- `readPasses`: one reduced image for each pass, an empty pass being `[]` and taking no byte
#guard readPasses (hdr 3 3 1) (sevenPassSizes (hdr 3 3 1)) grey3Data ==
  some [[[[1]]], [], [], [[[3]]], [[[7], [9]]], [[[2]], [[8]]], [[[4], [5], [6]]]]
-- one pass of an image without interlacing
#guard readPasses (hdr 3 1) [(3, 1)] [0, 4, 5, 6] == some [[[[4], [5], [6]]]]
-- bytes left, or too few, or a filter type above 4, are no image
#guard readPasses (hdr 3 3 1) (sevenPassSizes (hdr 3 3 1)) (grey3Data ++ [0]) == none
#guard readPasses (hdr 3 3 1) (sevenPassSizes (hdr 3 3 1)) grey3Data.dropLast == none
#guard readPasses (hdr 3 3 1) (sevenPassSizes (hdr 3 3 1)) ([5] ++ grey3Data.tail) == none
#guard readPasses (hdr 3 3 1) [] [] == some []
#guard readPasses (hdr 3 3 1) [] [0] == none

-- `imageRows`: the image, rows of pixels. Adam7 puts the reduced images back at their places
#guard imageRows (hdr 3 3 1) grey3Data ==
  some [[[1], [2], [3]], [[4], [5], [6]], [[7], [8], [9]]]
-- an image without interlacing is its one pass
#guard imageRows (hdr 2 2) [0, 16, 32, 0, 48, 64] == some [[[16], [32]], [[48], [64]]]
#guard imageRows (hdr 1 2 0 8 2) [0, 1, 2, 3, 0, 4, 5, 6] == some [[[1, 2, 3]], [[4, 5, 6]]]
-- the same bytes read as interlaced or not are different images
#guard imageRows (hdr 3 3) grey3Data == none
-- data of another length than the scanlines' is no image, interlaced or not
#guard imageRows (hdr 2 2) [0, 16, 32, 0, 48] == none
#guard imageRows (hdr 2 2) [0, 16, 32, 0, 48, 64, 0] == none
#guard imageRows (hdr 3 3 1) (grey3Data ++ [0]) == none
-- every colour type and bit depth, every shape: with `Scanline.dataSize h` zero bytes, `imageRows`
-- has `width * height` pixels of `channels` samples, so `deinterlace` finds every pixel; one byte
-- more or less is no image
#guard [(1, 1), (2, 2), (3, 3), (5, 5), (1, 9), (9, 1), (8, 8), (17, 3), (4, 9)].all fun (w, ht) =>
  [0, 1].all fun i =>
    [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (2, 8), (2, 16), (3, 1), (3, 2), (3, 4), (3, 8),
     (4, 8), (4, 16), (6, 8), (6, 16)].all fun (ct, d) =>
      let h := hdr w ht i d ct
      let n := Scanline.dataSize h
      (imageRows h (List.replicate n 0)).map (fun r => r.flatten.flatten.length) ==
          some (w * ht * h.channels) &&
        (imageRows h (List.replicate (n + 1) 0)).isNone &&
        (imageRows h (List.replicate (n - 1) 0)).isNone

/-! ### The whole decode -/

-- The IHDR chunk is found by its type, after unknown ancillary chunks (`allowUnknownBeforeIhdr`).
#guard dec stored .libpng (signature ++ chunk "teSt" [1] ++ chunk "teST" [] ++
    (png 2 2 8 0 0 [0, 16, 32, 0, 48, 64]).drop 8) == dec stored .strict minimal
#guard (dec stored .strict (signature ++ chunk "teSt" [1] ++
    (png 2 2 8 0 0 [0, 16, 32, 0, 48, 64]).drop 8)).isNone
-- The IDAT payloads are taken one by one, wherever the chunks end: in the zlib header, between a
-- stored block's fields, at the trailer, and with empty chunks between them (`png-3.md §10.2`).
#guard [0, 1, 2, 7, 10, 13, 17].all fun i => [0, 1, 2, 7, 10, 13, 17].all fun j =>
  j < i || dec stored .strict (stream 2 2 8 0 0 []
      [(zlibStored [0, 16, 32, 0, 48, 64]).take i,
       ((zlibStored [0, 16, 32, 0, 48, 64]).take j).drop i,
       (zlibStored [0, 16, 32, 0, 48, 64]).drop j]) == dec stored .strict minimal
#guard dec stored .libpng (stream 2 2 8 0 0 [] [[], (zlibStored [0, 16, 32, 0, 48, 64]).take 7,
    [], (zlibStored [0, 16, 32, 0, 48, 64]).drop 7, []]) == dec stored .strict minimal
-- Where the chunks end decides what follows the image (`allowTrailingIdatData`): a byte after
-- the zlib stream in an IDAT chunk that another follows is an error for the standard, which
-- ignores such bytes in the final IDAT chunk only (`png-3.md §11.2.3`).
#guard (dec stored .strict (stream 2 2 8 0 0 []
    [zlibStored [0, 16, 32, 0, 48, 64] ++ [9], [0]])).isNone
#guard dec stored .libpng (stream 2 2 8 0 0 []
    [zlibStored [0, 16, 32, 0, 48, 64] ++ [9], [0]]) == dec stored .strict minimal
#guard dec stored .strict (stream 2 2 8 0 0 [] [zlibStored [0, 16, 32, 0, 48, 64] ++ [9]]) ==
  dec stored .strict minimal

-- The palette is kept for truecolour images too, and an indexed image may use all of its 256
-- entries (`png-3.md §11.2.2`).
#guard decodesTo 2 1 8 2 0 [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 4, 5, 6] (plte := [1, 2, 3, 4, 5, 6])
#guard decodesTo 1 1 8 6 0 [0, 1, 2, 3, 4] [1, 2, 3, 4] (plte := [9, 9, 9])
#guard decodesTo 4 1 8 3 0 [0, 0, 255, 7, 128] [0, 255, 7, 128] (plte := ramp 768)
#guard (dec stored .strict (png 4 1 8 3 0 [0, 0, 255, 7, 128] (chunk "PLTE" (ramp 768)))).map
  (·.palette.length) == some 256
-- The unused high bits of a tRNS sample are masked to 0 (`png-3.md §11.3.1.1`), unless the quirk
-- `keepUnmaskedTrns` keeps them as libpng does.
#guard (dec stored .strict (png 2 1 4 0 0 [0, 0x12] (chunk "tRNS" [0x12, 0x34]))).map
  (·.trns) == some (some [0, 4])
#guard (dec stored .libpng (png 2 1 4 0 0 [0, 0x12] (chunk "tRNS" [0x12, 0x34]))).map
  (·.trns) == some (some [0x12, 0x34])
-- A tRNS chunk of the wrong length is an error, or with `ignoreInvalidTrns` dropped.
#guard (dec stored .strict (png 2 1 8 0 0 [0, 5, 6] (chunk "tRNS" [7]))).isNone
#guard (dec stored .libpng (png 2 1 8 0 0 [0, 5, 6] (chunk "tRNS" [7]))).map (·.trns) ==
  some none
-- A PLTE chunk in a greyscale image is an error, or with `ignorePlteInGrey` ignored, and the
-- palette of the image is then empty.
#guard (dec stored .strict (png 2 1 8 0 0 [0, 5, 6] (chunk "PLTE" [1, 2, 3]))).isNone
#guard (dec stored .libpng (png 2 1 8 0 0 [0, 5, 6] (chunk "PLTE" [1, 2, 3]))).map
  (·.palette) == some []
-- `Image.interlaced` is the interlace method.
#guard (dec stored .strict (png 3 3 8 0 1 grey3Data)).map (·.interlaced) == some true
#guard (dec stored .strict minimal).map (·.interlaced) == some false

-- Any inflate: one that ends its stream at the first call with these bytes decodes the image
-- they stand for, whatever the IDAT data is; bytes that are not the image's rows are no image
-- (`png-3.md §10.2`).
/-- An inflate whose first call writes `out` (as far as there is room) and ends the stream, having
read all its input. -/
def writes (out : List UInt8) : Inflate where
  State := Unit
  init := ()
  step := fun _ input room =>
    ({ out := out.take room, used := input.length, status := .streamEnd }, ())

#guard dec (writes [0, 16, 32, 0, 48, 64]) .strict minimal == dec stored .strict minimal
#guard dec (writes [0, 16, 32, 0, 48, 64]) .strict (png 2 2 8 0 0 []) ==
  dec stored .strict minimal
#guard (dec (writes [0, 16, 32, 0, 48]) .strict minimal).isNone
#guard (dec (writes [0, 16, 32, 0, 48, 64, 0]) .strict minimal).isNone

-- The room of the calls after the last row is a row and its filter type byte, `1 + rowBytes` of the
-- width of the image, also in an interlaced image (`pngpread.c:528-529`, `pngpread.c:865-868`).
/-- An inflate that reads one input byte per call and never ends the stream. It writes `out`, as far
as there is room, then `extra` whole whenever the room is exactly as long as `extra`, and nothing
otherwise. Its state is how much of `out` it has written. -/
def blocks (out extra : List UInt8) : Inflate where
  State := Nat
  init := 0
  step := fun n input room =>
    let used := min 1 input.length
    if n < out.length then
      let w := (out.drop n).take room
      ({ out := w, used, status := .needMore }, n + w.length)
    else if room = extra.length then ({ out := extra, used, status := .needMore }, n)
    else ({ out := [], used, status := .needMore }, n)

-- 3x1 grey: rows of 4 bytes, so `extra` of 4 bytes is more data than the image, which libpng
-- takes and the standard does not; of 3 or 5 bytes it is never written, and the IDAT data runs out.
#guard (dec (blocks [0, 1, 2, 3] [9, 9, 9, 9]) .libpng (stream 3 1 8 0 0 [] [[0, 0]])).map
  (·.samples) == some [1, 2, 3]
#guard (dec (blocks [0, 1, 2, 3] [9, 9, 9, 9]) .strict (stream 3 1 8 0 0 [] [[0, 0]])).isNone
#guard (dec (blocks [0, 1, 2, 3] [9, 9, 9]) .libpng (stream 3 1 8 0 0 [] [[0, 0]])).isNone
#guard (dec (blocks [0, 1, 2, 3] [9, 9, 9, 9, 9]) .libpng (stream 3 1 8 0 0 [] [[0, 0]])).isNone
-- 3x2 grey: the room of the second row is its own, 4 bytes, and that of the call after it too.
#guard (dec (blocks [0, 1, 2, 3, 0, 4, 5, 6] [9, 9, 9, 9]) .libpng
  (stream 3 2 8 0 0 [] [[0, 0, 0]])).map (·.samples) == some [1, 2, 3, 4, 5, 6]
-- 2x1 RGB: rows of 7 bytes.
#guard (dec (blocks [0, 1, 2, 3, 4, 5, 6] (List.replicate 7 9)) .libpng
  (stream 2 1 8 2 0 [] [[0, 0]])).map (·.samples) == some [1, 2, 3, 4, 5, 6]
#guard (dec (blocks [0, 1, 2, 3, 4, 5, 6] (List.replicate 6 9)) .libpng
  (stream 2 1 8 2 0 [] [[0, 0]])).isNone
-- 3x3 grey Adam7: six rows in five passes, and then a row of the image's width, 4 bytes.
#guard (dec (blocks grey3Data [9, 9, 9, 9]) .libpng
  (stream 3 3 8 0 1 [] [List.replicate 7 0])).map (·.samples) == some [1, 2, 3, 4, 5, 6, 7, 8, 9]
-- 3x1 grey Adam7: three passes of a pixel each, the last of them 1 + 1 bytes, and then the room of
-- the image's width, 1 + 3 bytes: libpng sets it for pass 7, which is empty (`pngpread.c:865-868`).
#guard (dec (blocks [0, 1, 0, 3, 0, 2] [9, 9, 9, 9]) .libpng
  (stream 3 1 8 0 1 [] [List.replicate 4 0])).map (·.samples) == some [1, 2, 3]
#guard (dec (blocks [0, 1, 0, 3, 0, 2] [9, 9]) .libpng
  (stream 3 1 8 0 1 [] [List.replicate 4 0])).isNone

/-! ### Rejections -/

-- A filter type above 4 (`png-3.md §9.2`, `png-3.md §13.1`).
#guard rejected (png 3 1 8 0 0 [5, 1, 2, 3])
#guard rejected (png 2 2 8 0 0 [0, 16, 32, 255, 48, 64])
#guard rejected (png 3 3 8 0 1 ([5] ++ grey3Data.tail))
-- Too little data: one byte short of the last scanline; no scanline at all.
#guard rejected (png 3 2 8 0 0 [0, 1, 2, 3, 0, 4, 5])
#guard rejected (png 3 2 8 0 0 [])
#guard rejected (png 3 3 8 0 1 grey3Data.dropLast)
-- Too much data is the departure `allowExtraImageData`: `Quirks.libpng` has it, `Quirks.strict`
-- rejects the image.
#guard (dec stored .strict (png 3 1 8 0 0 [0, 1, 2, 3, 9])).isNone
#guard (dec stored .libpng (png 3 1 8 0 0 [0, 1, 2, 3, 9])).isSome
#guard (dec stored .libpng (png 3 1 8 0 0 [0, 1, 2, 3, 9])).map (·.samples) == some [1, 2, 3]
-- A stream that is no zlib stream; an image that is not one.
#guard rejected (stream 3 1 8 0 0 [] [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]])
#guard rejected (stream 3 1 8 0 0 [] [])
#guard rejected []
#guard rejected (png 3 1 8 0 0 [0, 1, 2, 3]).tail
-- An indexed image needs a PLTE chunk (`png-3.md §11.2.2`).
#guard rejected (png 2 1 8 3 0 [0, 0, 1])
-- A header that is not valid (`png-3.md §11.2.1`): width 0, bit depth 3, a bit depth that does not
-- go with the colour type, interlace method 2.
#guard rejected (png 0 1 8 0 0 [0])
#guard rejected (png 1 0 8 0 0 [])
#guard rejected (png 1 1 3 0 0 [0, 0])
#guard rejected (png 1 1 16 3 0 [0, 0, 0])
#guard rejected (png 1 1 8 0 2 [0, 0])
-- An out-of-range palette index is an error (`png-3.md §11.2.2`), or with `allowIndexBeyondPalette`
-- kept as it is (`png-3.md §13.1` has a viewer show opaque black, which indexes do not). An index
-- of the number of entries is out of range, the last entry is not.
#guard decodesTo 2 1 8 3 0 [0, 0, 1] [0, 1] (plte := [1, 2, 3, 4, 5, 6])
#guard (dec stored .strict (png 2 1 8 3 0 [0, 0, 2] (colourChunks (ramp 6) none))).isNone
#guard (dec stored .libpng (png 2 1 8 3 0 [0, 0, 2] (colourChunks (ramp 6) none))).map
  (·.samples) == some [0, 2]
#guard (dec stored .strict (png 2 1 8 3 0 [0, 0, 200] (colourChunks (ramp 6) none))).isNone
-- Only an indexed image's samples are indexes: the samples of a truecolour image are not checked
-- against the palette it may have.
#guard (dec stored .strict
    (png 2 1 8 2 0 [0, 1, 2, 3, 4, 5, 6] (colourChunks (ramp 3) none))).map (·.samples) ==
  some [1, 2, 3, 4, 5, 6]
-- The check is of the palette kept: the PLTE chunk of three entries in an image of 1 bit is cut to
-- two by libpng (`truncatePalette`) and an error for the standard.
#guard decodesTo 2 1 1 3 0 [0, 0b01000000] [0, 1] (plte := [1, 2, 3, 4, 5, 6])
#guard (dec stored .libpng (png 2 1 1 3 0 [0, 0b01000000] (colourChunks (ramp 9) none))).map
  (·.palette.length) == some 2
#guard (dec stored .strict (png 2 1 1 3 0 [0, 0b01000000] (colourChunks (ramp 9) none))).isNone

end Png.Test.SpecDecode
