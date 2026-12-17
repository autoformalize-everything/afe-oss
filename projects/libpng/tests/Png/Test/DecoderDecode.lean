import Png.Decoder.Chunk
import Png.Decoder.Crc
import Png.Decoder.Decode
import Png.Decoder.Outcome
import Png.Decoder.Zlib
import Png.Spec.Quirks

/-!
Unit tests of `Png.Decoder.Decode`: datastreams built here, chunk by chunk with their CRCs and a
stored zlib stream, of every colour type and bit depth, interlaced and not, with the filter types,
palettes and tRNS data of `png-3.md §7.2`-`§11.3.1.1`; the stages of the pipeline (`rowSizes`, the
header found by its type, the PLTE and tRNS chunks, the rejections of the IDAT data); `Limits` and
`decodeWith`; and headers that claim an image of 1,000,000 by 1,000,000 pixels over a few bytes
of data, which must fail on the data at once. The expected samples and filtered bytes of the
curated images were made by an independent encoder (rows of an image packed, filtered forwards and
cut into passes), not by the decoder. The 21 quirk witnesses are in `checks/decoder/decode.lean`.
-/

open Png.Spec Png.Decoder.Decode Png.Decoder.Zlib Png.Decoder.Outcome

namespace Png.Test.DecoderDecode

/-- A chunk: its length, type, data and the CRC of the type and the data (`png-3.md §5.3`). -/
def chunk (type : String) (data : List UInt8) : List UInt8 :=
  let t := type.toUTF8.toList
  be32 data.length ++ t ++ data ++ be32 (Png.Decoder.Crc.chunkCrc t data).toNat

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
  Png.Decoder.Chunk.signature ++ chunk "IHDR" (ihdr w h depth color interlace) ++ before ++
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
    { width := w, height := h, bitDepth := depth, colorType := color, interlaced := interlace != 0,
      palette := rgbs plte, trns, samples }
  [Quirks.strict, Quirks.libpng].all fun q =>
    decode stored q (png w h depth color interlace data (colourChunks plte trns)) == some img

/-- Whether the datastream is rejected under `Quirks.strict` and under `Quirks.libpng`. -/
def rejected (input : List UInt8) : Bool :=
  [Quirks.strict, Quirks.libpng].all fun q => (decode stored q input).isNone

/-- The 2x2 grey image of `checks/decoder/decode.lean`'s `minimal`, the bytes of that check. -/
def minimal : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

-- The builders write the bytes of `minimal`, the datastream of `checks/decoder/decode.lean`.
#guard png 2 2 8 0 0 [0, 16, 32, 0, 48, 64] == minimal
#guard decodesTo 2 2 8 0 0 [0, 16, 32, 0, 48, 64] [16, 32, 48, 64]
#guard encode (decode stored .strict minimal) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]

/-! ### Every colour type and bit depth, each filter type, interlaced and not -/

-- grey 1-bit 9x2: the padding bits of each scanline are 1 and never read
#guard decodesTo 9 2 1 0 0
  [0, 179, 127, 0, 76, 255]
  [1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1]

-- grey 2-bit 5x2: Sub, Up
#guard decodesTo 5 2 2 0 0
  [1, 201, 55, 2, 79, 192]
  [3, 0, 2, 1, 0, 0, 1, 2, 0, 3]

-- grey 4-bit 3x3: Average
#guard decodesTo 3 3 4 0 0
  [3, 60, 130, 3, 182, 70, 3, 172, 245]
  [3, 12, 10, 13, 4, 0, 1, 6, 0]

-- grey 8-bit 3x3: Paeth, Up, Average
#guard decodesTo 3 3 8 0 0
  [4, 3, 9, 14, 2, 42, 56, 70, 3, 107, 68, 77]
  [3, 12, 26, 45, 68, 96, 129, 166, 208]

-- grey 16-bit 2x3: Sub, Up, Paeth (two bytes to the pixel)
#guard decodesTo 2 3 16 0 0
  [1, 0, 3, 46, 225, 2, 117, 51, 164, 21, 4, 211, 246, 2, 215]
  [3, 12004, 30006, 54009, 18476, 54480]

-- RGB 8-bit 3x2: Sub, Paeth (three bytes to the pixel)
#guard decodesTo 3 2 8 2 0
  [1, 3, 52, 126, 222, 40, 114, 188, 6, 80, 4, 52, 18, 240, 206, 172, 138, 104, 160, 36]
  [3, 52, 126, 225, 92, 240, 157, 98, 64, 55, 70, 110, 175, 8, 122, 5, 168, 100]

-- RGB 16-bit 2x2: Average (six bytes to the pixel)
#guard decodesTo 2 2 16 2 0
  [3, 0, 3, 64, 79, 160, 193, 33, 88, 162, 240, 50, 155, 3, 100, 4, 69, 14, 54, 43, 134, 216, 150,
   131, 39, 174]
  [3, 16463, 41153, 8537, 49687, 33531, 25605, 25909, 34443, 51207, 10665, 43889]

-- grey+alpha 8-bit 2x2: Up, Sub
#guard decodesTo 2 2 8 4 0
  [2, 3, 84, 206, 113, 1, 60, 48, 17, 98]
  [3, 84, 206, 113, 60, 48, 77, 146]

-- RGBA 8-bit 2x2: Paeth
#guard decodesTo 2 2 8 6 0
  [4, 3, 41, 99, 177, 14, 92, 170, 246, 4, 82, 238, 136, 34, 122, 88, 156, 98]
  [3, 41, 99, 177, 17, 133, 13, 167, 85, 23, 235, 211, 207, 221, 255, 53]

-- RGBA 16-bit 1x2: Average, Paeth (eight bytes to the pixel)
#guard decodesTo 1 2 16 6 0
  [3, 0, 3, 21, 92, 53, 98, 96, 21, 4, 149, 113, 192, 36, 235, 215, 21, 137]
  [3, 5468, 13666, 24597, 38260, 54656, 8249, 30110]

-- indexed 2-bit 5x2: a four-entry palette and a two-byte tRNS
#guard decodesTo 5 2 2 3 0
  [0, 201, 0, 1, 24, 168]
  [3, 0, 2, 1, 0, 0, 1, 2, 0, 3]
  (plte := [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120]) (trns := some [0, 128])

-- grey 8-bit 3x3 interlaced: every filter type
#guard decodesTo 3 3 8 0 1
  [0, 3, 1, 26, 2, 129, 208, 3, 12, 4, 154, 0, 45, 68, 96]
  [3, 12, 26, 45, 68, 96, 129, 166, 208]

-- grey 1-bit 9x9 interlaced: Sub, Up
#guard decodesTo 9 9 1 0 1
  [1, 192, 2, 128, 1, 0, 2, 0, 1, 0, 2, 0, 1, 192, 2, 128, 1, 0, 2, 232, 1, 192, 2, 224, 1, 96, 2,
   64, 1, 48, 2, 161, 128, 1, 6, 250, 2, 175, 128, 1, 110, 18]
  [1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
   1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0,
   1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1]

-- RGB 16-bit 2x2 interlaced: four of the seven passes are empty
#guard decodesTo 2 2 16 2 1
  [4, 0, 3, 26, 17, 65, 39, 3, 117, 69, 182, 105, 4, 149, 2, 95, 201, 200, 3, 61, 69, 191, 143, 78,
   223, 235, 55]
  [3, 6673, 16679, 30021, 46697, 1173, 24521, 51203, 15685, 49039, 20191, 60215]

-- grey 8-bit 5x5 interlaced: all seven passes
#guard decodesTo 5 5 8 0 1
  [4, 3, 3, 124, 2, 204, 251, 1, 46, 0, 82, 4, 54, 217, 251, 3, 20, 71, 2, 138, 55, 1, 139, 151, 0,
   176, 237, 50, 128, 215, 4, 229, 59, 156, 165, 63]
  [3, 20, 46, 81, 124, 176, 237, 50, 128, 215, 54, 158, 15, 136, 10, 149, 40, 196, 105, 22, 204,
   139, 82, 34, 251]

-- RGB 8-bit 3x3 interlaced: pixels of three samples
#guard decodesTo 3 3 8 2 1
  [1, 3, 17, 39, 2, 201, 3, 69, 3, 109, 255, 153, 21, 138, 131, 4, 69, 105, 149, 1, 59, 227, 147,
   2, 143, 223, 55, 151, 253, 107, 225, 93, 225]
  [3, 17, 39, 69, 105, 149, 201, 3, 69, 143, 223, 55, 151, 253, 107, 225, 93, 225, 109, 255, 153,
   59, 227, 147, 75, 9, 207]

-- grey 1-bit 1x1 interlaced
#guard decodesTo 1 1 1 0 1
  [0, 128]
  [1]

-- grey+alpha 16-bit 3x2 interlaced
#guard decodesTo 3 2 16 4 1
  [1, 0, 3, 11, 1, 4, 76, 249, 109, 245, 3, 27, 127, 49, 125, 1, 148, 113, 192, 107, 93, 116, 104,
   116, 116, 114, 127, 112]
  [3, 2817, 7039, 12669, 19705, 28149, 38001, 49259, 61925, 10463, 25943, 42831]

-- indexed 4-bit 4x3 interlaced: a sixteen-entry palette and a three-byte tRNS
#guard decodesTo 4 3 4 3 1
  [2, 48, 1, 160, 2, 2, 1, 205, 2, 45, 1, 64, 214]
  [3, 12, 10, 13, 4, 0, 1, 6, 0, 15, 2, 10]
  (plte := ramp 48) (trns := some [255, 0, 7])

-- grey 8-bit 1x9 interlaced: one column
#guard decodesTo 1 9 8 0 1
  [1, 3, 2, 45, 3, 180, 1, 66, 2, 23, 3, 28, 1, 117, 2, 139, 3, 190]
  [3, 28, 66, 117, 180, 0, 89, 190, 48]

-- grey 8-bit 9x1 interlaced: one row
#guard decodesTo 9 1 8 0 1
  [4, 3, 162, 4, 217, 4, 79, 82, 4, 33, 108, 168, 230]
  [3, 33, 79, 141, 217, 53, 161, 27, 165]

/-! ### The pipeline's stages -/

-- `rowSizes` is the size of each scanline of each non-empty pass, filter byte included
-- (`png-3.md §7.2`, `png-3.md §8.1`).
open Png.Decoder.Header in
/-- A header of the given fields: 8-bit greyscale unless said otherwise. -/
def hdr (w h : Nat) (interlace : Nat := 0) (depth : Nat := 8) (color : Nat := 0) : Header :=
  { width := w, height := h, bitDepth := depth, colorType := color, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := interlace }

#guard rowSizes (hdr 2 2) == [3, 3]
#guard rowSizes (hdr 3 3 1) == [2, 2, 3, 2, 2, 4]
#guard rowSizes (hdr 5 1 0 1) == [2]
#guard rowSizes (hdr 9 2 0 1) == [3, 3]
#guard rowSizes (hdr 9 9 1 1) == List.replicate 15 2 ++ List.replicate 4 3
#guard rowSizes (hdr 2 1 0 16 6) == [17]
#guard rowSizes (hdr 4 3 1 8 2) == [4, 4, 7, 7, 7, 13]
#guard (rowSizes (hdr 1000000 100000)).length == 100000
#guard (rowSizes (hdr 5 5 1)).length == 11

-- The palette is kept for truecolour images too, and an indexed image may use all of its 256
-- entries (`png-3.md §11.2.2`).
#guard decodesTo 2 1 8 2 0 [0, 1, 2, 3, 4, 5, 6] [1, 2, 3, 4, 5, 6] (plte := [1, 2, 3, 4, 5, 6])
#guard decodesTo 1 1 8 6 0 [0, 1, 2, 3, 4] [1, 2, 3, 4] (plte := [9, 9, 9])
#guard decodesTo 4 1 8 3 0 [0, 0, 255, 7, 128] [0, 255, 7, 128] (plte := ramp 768)
#guard (decode stored .strict (png 4 1 8 3 0 [0, 0, 255, 7, 128] (chunk "PLTE" (ramp 768)))).map
  (·.palette.length) == some 256
-- A tRNS chunk: the two bytes of a grey sample, six of a truecolour one, an alpha value per entry.
#guard decodesTo 2 1 8 0 0 [0, 5, 6] [5, 6] (trns := some [0, 7])
#guard decodesTo 1 1 8 2 0 [0, 1, 2, 3] [1, 2, 3] (trns := some [0, 1, 0, 2, 0, 3])
#guard decodesTo 2 1 8 3 0 [0, 1, 0] [1, 0] (plte := [1, 2, 3, 4, 5, 6]) (trns := some [128])
-- The unused high bits of a tRNS sample are masked to 0 (`png-3.md §11.3.1.1`), unless the quirk
-- `keepUnmaskedTrns` keeps them as libpng does.
#guard (decode stored .strict (png 2 1 4 0 0 [0, 0x12] (chunk "tRNS" [0x12, 0x34]))).map
  (·.trns) == some (some [0, 4])
#guard (decode stored .libpng (png 2 1 4 0 0 [0, 0x12] (chunk "tRNS" [0x12, 0x34]))).map
  (·.trns) == some (some [0x12, 0x34])
-- A tRNS chunk of the wrong length is rejected, or with `ignoreInvalidTrns` dropped.
#guard (decode stored .strict (png 2 1 8 0 0 [0, 5, 6] (chunk "tRNS" [7]))).isNone
#guard (decode stored .libpng (png 2 1 8 0 0 [0, 5, 6] (chunk "tRNS" [7]))).map (·.trns) ==
  some none
-- The IHDR chunk is found by its type, after unknown ancillary chunks (`allowUnknownBeforeIhdr`).
#guard decode stored .libpng (Png.Decoder.Chunk.signature ++ chunk "teSt" [1] ++ chunk "teST" [] ++
    (png 2 2 8 0 0 [0, 16, 32, 0, 48, 64]).drop 8) == decode stored .strict minimal
#guard (decode stored .strict (Png.Decoder.Chunk.signature ++ chunk "teSt" [1] ++
    (png 2 2 8 0 0 [0, 16, 32, 0, 48, 64]).drop 8)).isNone
-- The IDAT payloads are taken one by one, wherever the chunks end: in the zlib header, between two
-- stored blocks' fields, at the trailer, and empty chunks between them (`png-3.md §10.2`).
#guard [0, 1, 2, 7, 10, 13, 17].all fun i => [0, 1, 2, 7, 10, 13, 17].all fun j =>
  j < i || decode stored .strict (stream 2 2 8 0 0 []
      [(zlibStored [0, 16, 32, 0, 48, 64]).take i,
       ((zlibStored [0, 16, 32, 0, 48, 64]).take j).drop i,
       (zlibStored [0, 16, 32, 0, 48, 64]).drop j]) == decode stored .strict minimal
#guard decode stored .libpng (stream 2 2 8 0 0 [] [[], (zlibStored [0, 16, 32, 0, 48, 64]).take 7,
    [], (zlibStored [0, 16, 32, 0, 48, 64]).drop 7, []]) == decode stored .strict minimal

/-! ### Rejections -/

-- A filter type above 4 (`png-3.md §9.2`, `png-3.md §13.1`).
#guard rejected (png 3 1 8 0 0 [5, 1, 2, 3])
#guard rejected (png 2 2 8 0 0 [0, 16, 32, 255, 48, 64])
-- Too little data: one byte short of the last scanline; no scanline at all.
#guard rejected (png 3 2 8 0 0 [0, 1, 2, 3, 0, 4, 5])
#guard rejected (png 3 2 8 0 0 [])
-- Too much data is the departure `allowExtraImageData`: `Quirks.libpng` has it, `Quirks.strict`
-- rejects the image.
#guard (decode stored .strict (png 3 1 8 0 0 [0, 1, 2, 3, 9])).isNone
#guard (decode stored .libpng (png 3 1 8 0 0 [0, 1, 2, 3, 9])).isSome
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
-- An out-of-range palette index is an error (`png-3.md §11.2.2`), or kept with the quirk.
#guard (decode stored .strict (png 2 1 8 3 0 [0, 1, 2] (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).isNone
#guard (decode stored .libpng (png 2 1 8 3 0 [0, 1, 2] (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).map
  (·.samples) == some [1, 2]
#guard (decode stored { Quirks.strict with allowIndexBeyondPalette := true }
    (png 2 1 8 3 0 [0, 1, 2] (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).map (·.samples) == some [1, 2]
#guard (decode stored .strict (png 2 1 8 3 0 [0, 1, 1] (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).isSome
-- The same, in the reduced images of an interlaced image.
#guard (decode stored .strict (png 3 3 8 3 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
    (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).isNone
#guard (decode stored .libpng (png 3 3 8 3 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
    (chunk "PLTE" [1, 2, 3, 4, 5, 6]))).map (·.samples) == some [0, 0, 0, 0, 0, 0, 0, 2, 0]

/-! ### Limits -/

#guard Limits.libpng == { maxWidth := 1000000, maxHeight := 1000000 }
-- The limits compare with `≤` on both dimensions, before anything else is read of the image.
#guard (decodeWith ⟨2, 2⟩ stored .strict minimal).isSome
#guard decodeWith ⟨2, 2⟩ stored .strict minimal == decode stored .strict minimal
#guard decodeWith ⟨2147483647, 2147483647⟩ stored .strict minimal == decode stored .strict minimal
#guard (decodeWith ⟨1, 2⟩ stored .strict minimal).isNone
#guard (decodeWith ⟨2, 1⟩ stored .strict minimal).isNone
#guard (decodeWith ⟨0, 0⟩ stored .libpng minimal).isNone
#guard (decodeWith ⟨1, 1000000⟩ stored .libpng (png 1 4 8 0 0 [0, 1, 0, 2, 0, 3, 0, 4])).isSome
#guard (decodeWith ⟨1, 3⟩ stored .libpng (png 1 4 8 0 0 [0, 1, 0, 2, 0, 3, 0, 4])).isNone
#guard (decodeWith ⟨5, 5⟩ stored .libpng (png 5 5 8 0 1
    [0, 3, 3, 124, 2, 204, 251, 1, 46, 0, 82, 4, 54, 217, 251, 3, 20, 71, 2, 138, 55, 1, 139, 151,
     0, 176, 237, 50, 128, 215, 4, 229, 59, 156, 165, 63])).isSome
#guard (decodeWith ⟨4, 5⟩ stored .libpng (png 5 5 8 0 1
    [0, 3, 3, 124, 2, 204, 251, 1, 46, 0, 82, 4, 54, 217, 251, 3, 20, 71, 2, 138, 55, 1, 139, 151,
     0, 176, 237, 50, 128, 215, 4, 229, 59, 156, 165, 63])).isNone

/-! ### Headers that claim a huge image over a few bytes of data -/

-- The largest header libpng's limits allow, a million columns and a million rows, 10 ^ 12 pixels,
-- over five bytes of data: `decompress` runs out of data within the first scanline, at once,
-- and nothing the size of the image is built.
#guard (decode stored .libpng (png 1000000 1000000 8 0 0 [0, 1, 2, 3, 4])).isNone
#guard (decode stored .strict (png 1000000 1000000 16 6 0 [0, 1, 2, 3, 4])).isNone
-- The same for a hundred thousand rows, whatever the colour type, bit depth and interlace method
-- (some of them here). The list of row sizes has one number per scanline, and the interpreter
-- that runs this test cannot sum the 1,875,000 of an interlaced image of a million rows (in
-- `decompress`), so the interlaced ones are a hundred thousand rows high.
#guard (decode stored .libpng (png 1000000 100000 8 0 0 [0, 1, 2, 3, 4])).isNone
#guard (decode stored .strict (png 1000000 100000 1 0 0 [0, 1, 2, 3, 4])).isNone
#guard (decode stored .libpng (png 1000000 100000 16 6 0 [0, 1, 2, 3, 4])).isNone
#guard (decode stored .libpng (png 1000000 100000 16 6 1 [0, 1, 2, 3, 4])).isNone
#guard (decode stored .libpng (png 1000000 100000 8 3 0 [0, 1, 2, 3, 4]
    (chunk "PLTE" [1, 2, 3]))).isNone
#guard (decode stored .libpng (png 1000000 100000 8 0 1 [])).isNone
-- Two valid scanlines of a million pixels: the rest of the rows are missing.
#guard (decode stored .libpng (png 1000000 3 1 0 0
    ([0] ++ List.replicate 125000 0 ++ [0] ++ List.replicate 125000 255))).isNone
-- One column too many for libpng's limits: rejected, whatever the data.
#guard (decode stored .libpng (png 1000001 1 8 0 0 [0, 1, 2, 3, 4])).isNone

end Png.Test.DecoderDecode
