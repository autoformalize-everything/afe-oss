import Png.Oracle.PlteTrns

/-! Unit tests of `Png.Oracle.PlteTrns`: `png_handle_PLTE` (`pngrutil.c:987-1084`),
`png_handle_tRNS` (`pngrutil.c:1695-1774`), `png_handle_bKGD` (`pngrutil.c:1780-1885`),
`png_set_PLTE` (`pngset.c:749-831`) and `png_set_tRNS` (`pngset.c:1181-1271`). -/

namespace Png.Test.OraclePlteTrns

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.PlteTrns

/-- A new read struct. -/
def start : PngStruct stored := PngStruct.init stored {}

/-- The four bytes of a big-endian integer. -/
def be32 (n : UInt32) : List UInt8 :=
  [(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

/-- A chunk of this type with this data and its right CRC. -/
def chunk (name : String) (data : List UInt8) : List UInt8 :=
  let typ := name.toUTF8.toList
  be32 data.length.toUInt32 ++ typ ++ data ++ be32 (crc32 0 ⟨(typ ++ data).toArray⟩)

/-- The signature-less start of a file: an IHDR chunk of a 1 by 1 image. -/
def ihdr (bd ct : UInt8) : List UInt8 :=
  chunk "IHDR" (be32 1 ++ be32 1 ++ [bd, ct, 0, 0, 0])

/-- An IHDR chunk, then the chunks given, each read with `readChunkHeader` and handled, from the
state `s`; the result of each. -/
def goFrom (s : PngStruct stored) (hs : List (UInt32 → M stored HandleResult))
    (bytes : List UInt8) : Except Failure (List HandleResult) × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      let first ← handleIHDR n
      let mut rs := [first]
      for h in hs do
        let n ← readChunkHeader
        rs := rs ++ [← h n]
      pure rs) s

/-- `goFrom` on a new read struct. -/
def go (hs : List (UInt32 → M stored HandleResult)) (bytes : List UInt8) :=
  goFrom start hs bytes

/-- The results of `go`, if it did not end in an error. -/
def results (hs : List (UInt32 → M stored HandleResult)) (bytes : List UInt8) :
    Option (List HandleResult) :=
  (go hs bytes).1.toOption

/-- The events of `go`. -/
def events (hs : List (UInt32 → M stored HandleResult)) (bytes : List UInt8) : Array Event :=
  (go hs bytes).2.events

/-- A grey image of 8 bits. -/
def gray8 := ihdr 8 0
/-- A grey image of 2 bits. -/
def gray2 := ihdr 2 0
/-- An RGB image of 8 bits. -/
def rgb8 := ihdr 8 2
/-- An RGB image of 16 bits. -/
def rgb16 := ihdr 16 2
/-- A palette image of 1 bit. -/
def pal1 := ihdr 1 3
/-- A palette image of 8 bits. -/
def pal8 := ihdr 8 3
/-- A grey image with alpha, 8 bits. -/
def ga8 := ihdr 8 4

/-- A `PLTE` chunk of `n` entries, valued 1, 2, 3, ... -/
def plte (n : Nat) : List UInt8 :=
  chunk "PLTE" ((List.range (3 * n)).map fun i => (i + 1).toUInt8)

/-! ## `png_handle_PLTE` -/

-- A palette image: the entries are kept in both structs, 256 of them, zero after the palette.
#guard results [handlePLTE] (pal8 ++ plte 3) == some [.ok, .ok]
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.numPalette == 3
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.infoNumPalette == 3
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.palette.size == 256
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.palette.toList.take 4 ==
  [⟨1, 2, 3⟩, ⟨4, 5, 6⟩, ⟨7, 8, 9⟩, ⟨0, 0, 0⟩]
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.infoPalette ==
  (go [handlePLTE] (pal8 ++ plte 3)).2.palette
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.valid &&& Info.plte != 0
#guard (go [handlePLTE] (pal8 ++ plte 3)).2.mode &&& Mode.havePlte != 0
#guard events [handlePLTE] (pal8 ++ plte 3) == #[]
-- The length may be 256 entries for 8 bits, but 4 bytes of a 1-bit image's palette is cut to 2.
#guard (go [handlePLTE] (pal8 ++ plte 256)).2.numPalette == 256
#guard (go [handlePLTE] (pal1 ++ plte 4)).2.numPalette == 2
#guard events [handlePLTE] (pal1 ++ plte 4) == #[]
-- A palette image with an empty PLTE: `png_set_PLTE`'s error, after `PNG_HAVE_PLTE` is set.
#guard events [handlePLTE] (pal8 ++ plte 0) == #[Event.error "Invalid palette"]
#guard ((go [handlePLTE] (pal8 ++ plte 0)).2.mode &&& Mode.havePlte != 0)
-- Wrong lengths: more than 256 entries, not a multiple of 3.
#guard events [handlePLTE] (pal8 ++ plte 257) == #[Event.error "PLTE: invalid"]
#guard events [handlePLTE] (pal8 ++ chunk "PLTE" [1, 2, 3, 4]) == #[Event.error "PLTE: invalid"]
#guard (go [handlePLTE] (pal8 ++ chunk "PLTE" [1, 2, 3, 4])).2.mode &&& Mode.havePlte == 0
-- A second PLTE.
#guard events [handlePLTE, handlePLTE] (pal8 ++ plte 3 ++ plte 3) ==
  #[Event.error "PLTE: duplicate"]
-- PLTE after IDAT.
/-- A state that has seen the first `IDAT`. -/
def idatSeen : PngStruct stored := { start with mode := start.mode ||| Mode.haveIdat }
#guard (goFrom idatSeen [handlePLTE] (pal8 ++ plte 3)).2.events ==
  #[Event.error "PLTE: out of place"]
-- In a grey image PLTE is ignored with a warning (a benign error), and nothing is kept.
#guard results [handlePLTE] (gray8 ++ plte 3) == some [.ok, .error]
#guard events [handlePLTE] (gray8 ++ plte 3) == #[Event.warning "PLTE: ignored in grayscale PNG"]
#guard (go [handlePLTE] (gray8 ++ plte 3)).2.numPalette == 0
#guard (go [handlePLTE] (gray8 ++ plte 3)).2.mode &&& Mode.havePlte == 0
-- An RGB image keeps its palette, silently, even a long one; a wrong length is a warning.
#guard results [handlePLTE] (rgb8 ++ plte 256) == some [.ok, .ok]
#guard (go [handlePLTE] (rgb8 ++ plte 256)).2.numPalette == 256
#guard events [handlePLTE] (rgb8 ++ plte 257) == #[Event.warning "PLTE: invalid"]
#guard results [handlePLTE] (rgb8 ++ plte 257) == some [.ok, .error]
#guard events [handlePLTE, handlePLTE] (rgb8 ++ plte 2 ++ plte 2) ==
  #[Event.warning "PLTE: duplicate"]
-- The chunks seen: a `tRNS` or a `bKGD` before the PLTE of an RGB image drops the palette, not
-- the one of a palette image (`pngrutil.c:1022-1024`).
/-- A state in which the chunk of this index has been seen. -/
def withChunk (i : Nat) : PngStruct stored := { start with chunks := chunkFlagFromIndex i }
#guard (goFrom (withChunk indexTRNS) [handlePLTE] (rgb8 ++ plte 2)).2.events ==
  #[Event.warning "PLTE: out of place"]
#guard (goFrom (withChunk indexBKGD) [handlePLTE] (rgb8 ++ plte 2)).2.events ==
  #[Event.warning "PLTE: out of place"]
#guard (goFrom (withChunk indexBKGD) [handlePLTE] (rgb8 ++ plte 2)).2.numPalette == 0
#guard (goFrom (withChunk 9) [handlePLTE] (rgb8 ++ plte 2)).2.events == #[]
#guard (goFrom (withChunk indexTRNS) [handlePLTE] (pal8 ++ plte 2)).2.events == #[]
#guard (goFrom (withChunk indexBKGD) [handlePLTE] (pal8 ++ plte 2)).2.numPalette == 2
-- The index of the flags.
#guard chunkFlagFromIndex indexBKGD == 0x20
#guard chunkFlagFromIndex indexTRNS == 0x4000000
#guard hasChunk 0x4000020 indexBKGD && hasChunk 0x4000020 indexTRNS && !hasChunk 0x20 indexTRNS
-- The CRC: wrong for a palette image is an error, for an RGB image a warning (an ancillary
-- chunk's) and the palette is kept.
/-- The chunk with its CRC's last bit flipped. -/
def badCrc (c : List UInt8) : List UInt8 := c.dropLast ++ [c.getLast! ^^^ 1]
#guard events [handlePLTE] (pal8 ++ badCrc (plte 3)) == #[Event.error "PLTE: CRC error"]
#guard events [handlePLTE] (rgb8 ++ badCrc (plte 3)) == #[Event.warning "PLTE: CRC error"]
#guard results [handlePLTE] (rgb8 ++ badCrc (plte 3)) == some [.ok, .ok]
#guard (go [handlePLTE] (rgb8 ++ badCrc (plte 3))).2.numPalette == 3
-- Without `png_set_benign_errors`' warnings the benign error is an error.
/-- A state that has called `png_set_benign_errors(0)`. -/
def strictErrors : PngStruct stored :=
  PngStruct.init stored { benignErrors := some false }
#guard (goFrom strictErrors [handlePLTE] (gray8 ++ plte 3)).2.events ==
  #[Event.error "PLTE: ignored in grayscale PNG"]
#guard (goFrom strictErrors [handlePLTE] (gray8 ++ plte 3)).1.toOption.isNone

/-! ## `png_handle_tRNS` -/

/-- A `tRNS` chunk. -/
def trns (data : List UInt8) := chunk "tRNS" data

-- Grey: one 16-bit sample; the info struct has it too, `num_trans` is 1.
#guard results [handletRNS] (gray8 ++ trns [0, 7]) == some [.ok, .ok]
#guard (go [handletRNS] (gray8 ++ trns [0, 7])).2.transColor.gray == 7
#guard (go [handletRNS] (gray8 ++ trns [0, 7])).2.infoTransColor.gray == 7
#guard (go [handletRNS] (gray8 ++ trns [0, 7])).2.numTrans == 1
#guard (go [handletRNS] (gray8 ++ trns [0, 7])).2.infoNumTrans == 1
#guard (go [handletRNS] (gray8 ++ trns [0, 7])).2.valid &&& Info.trns != 0
#guard events [handletRNS] (gray8 ++ trns [0, 7]) == #[]
#guard events [handletRNS] (gray8 ++ trns [0, 7, 0]) == #[Event.warning "tRNS: invalid"]
#guard results [handletRNS] (gray8 ++ trns [0, 7, 0]) == some [.ok, .error]
#guard (go [handletRNS] (gray8 ++ trns [0, 7, 0])).2.numTrans == 0
#guard events [handletRNS] (gray8 ++ trns [7]) == #[Event.warning "tRNS: invalid"]
-- A sample that the bit depth cannot hold: kept, with a warning.
#guard events [handletRNS] (gray2 ++ trns [0, 4]) ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
#guard (go [handletRNS] (gray2 ++ trns [0, 4])).2.infoTransColor.gray == 4
#guard events [handletRNS] (gray2 ++ trns [0, 3]) == #[]
#guard events [handletRNS] (gray2 ++ trns [1, 0]) ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
-- RGB: three samples.
#guard results [handletRNS] (rgb16 ++ trns [0, 1, 0, 2, 0, 3]) == some [.ok, .ok]
#guard (go [handletRNS] (rgb16 ++ trns [1, 1, 2, 2, 3, 3])).2.transColor ==
  { red := 0x101, green := 0x202, blue := 0x303 }
#guard (go [handletRNS] (rgb16 ++ trns [1, 1, 2, 2, 3, 3])).2.infoTransColor ==
  { red := 0x101, green := 0x202, blue := 0x303 }
#guard events [handletRNS] (rgb16 ++ trns [1, 1, 2, 2, 3, 3]) == #[]
#guard events [handletRNS] (rgb8 ++ trns [1, 0, 0, 2, 0, 3]) ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
#guard events [handletRNS] (rgb8 ++ trns [0, 1, 0, 2, 0, 3]) == #[]
#guard events [handletRNS] (rgb8 ++ trns [0, 1, 0, 2]) == #[Event.warning "tRNS: invalid"]
-- Palette: one alpha value for entries up to the `PLTE`'s; `PLTE` first.
#guard results [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8]) == some [.ok, .ok, .ok]
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.numTrans == 2
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.infoNumTrans == 2
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.transAlpha.size == 256
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.transAlpha.toList.take 4 ==
  [9, 8, 255, 255]
#guard
  (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.infoTransAlpha.toList.take 4 ==
  [9, 8, 255, 255]
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8])).2.valid &&& Info.trns != 0
#guard events [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8, 7]) == #[]
#guard events [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns [9, 8, 7, 6]) ==
  #[Event.warning "tRNS: invalid"]
#guard events [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ trns []) ==
  #[Event.warning "tRNS: invalid"]
#guard events [handletRNS] (pal8 ++ trns [9]) == #[Event.warning "tRNS: out of place"]
#guard results [handletRNS] (pal8 ++ trns [9]) == some [.ok, .error]
#guard (go [handletRNS] (pal8 ++ trns [9])).2.valid &&& Info.trns == 0
-- With an alpha channel, and the other colour types.
#guard events [handletRNS] (ga8 ++ trns [9]) == #[Event.warning "tRNS: invalid with alpha channel"]
#guard (go [handletRNS] (ga8 ++ trns [9])).2.numTrans == 0
-- A wrong CRC drops the chunk (an ancillary chunk's CRC error is a warning).
#guard events [handletRNS] (gray8 ++ badCrc (trns [0, 7])) == #[Event.warning "tRNS: CRC error"]
#guard results [handletRNS] (gray8 ++ badCrc (trns [0, 7])) == some [.ok, .error]
#guard (go [handletRNS] (gray8 ++ badCrc (trns [0, 7]))).2.numTrans == 0
#guard (go [handletRNS] (gray8 ++ badCrc (trns [0, 7]))).2.valid &&& Info.trns == 0
-- The grey sample was stored before the CRC was checked and is not undone.
#guard (go [handletRNS] (gray8 ++ badCrc (trns [0, 7]))).2.transColor.gray == 7
#guard (go [handlePLTE, handletRNS] (pal8 ++ plte 3 ++ badCrc (trns [9]))).2.numTrans == 0
-- A benign error is an error without the warnings.
#guard (goFrom strictErrors [handletRNS] (gray8 ++ trns [7])).2.events ==
  #[Event.error "tRNS: invalid"]

/-! ## `png_handle_bKGD` -/

/-- A `bKGD` chunk. -/
def bkgd (data : List UInt8) := chunk "bKGD" data

-- Valid chunks give `ok`, without events; the state keeps no background.
#guard results [handlebKGD] (gray8 ++ bkgd [0, 5]) == some [.ok, .ok]
#guard events [handlebKGD] (gray8 ++ bkgd [0, 5]) == #[]
#guard results [handlebKGD] (rgb8 ++ bkgd [0, 1, 0, 2, 0, 3]) == some [.ok, .ok]
#guard results [handlebKGD] (rgb16 ++ bkgd [1, 1, 2, 2, 3, 3]) == some [.ok, .ok]
#guard (go [handlebKGD] (gray8 ++ bkgd [0, 5])).2.chunks == 0
#guard results [handlePLTE, handlebKGD] (pal8 ++ plte 3 ++ bkgd [2]) == some [.ok, .ok, .ok]
-- A palette image needs its PLTE.
#guard events [handlebKGD] (pal8 ++ bkgd [0]) == #[Event.warning "bKGD: out of place"]
#guard results [handlebKGD] (pal8 ++ bkgd [0]) == some [.ok, .error]
-- Wrong lengths.
#guard events [handlebKGD] (gray8 ++ bkgd [0]) == #[Event.warning "bKGD: invalid"]
#guard events [handlebKGD] (rgb8 ++ bkgd [0, 1]) == #[Event.warning "bKGD: invalid"]
#guard events [handlebKGD] (ga8 ++ bkgd [0, 1, 0, 2, 0, 3]) == #[Event.warning "bKGD: invalid"]
#guard events [handlePLTE, handlebKGD] (pal8 ++ plte 3 ++ bkgd [0, 1]) ==
  #[Event.warning "bKGD: invalid"]
-- A palette index must be in the palette.
#guard events [handlePLTE, handlebKGD] (pal8 ++ plte 3 ++ bkgd [3]) ==
  #[Event.warning "bKGD: invalid index"]
#guard results [handlePLTE, handlebKGD] (pal8 ++ plte 3 ++ bkgd [3]) == some [.ok, .ok, .error]
#guard events [handlePLTE, handlebKGD] (pal8 ++ plte 3 ++ bkgd [2]) == #[]
-- Grey: below `1 << bit_depth` up to 8 bits; anything for 16.
#guard events [handlebKGD] (gray2 ++ bkgd [0, 4]) == #[Event.warning "bKGD: invalid gray level"]
#guard events [handlebKGD] (gray2 ++ bkgd [1, 0]) == #[Event.warning "bKGD: invalid gray level"]
#guard events [handlebKGD] (gray2 ++ bkgd [0, 3]) == #[]
#guard events [handlebKGD] (ihdr 16 0 ++ bkgd [1, 0]) == #[]
-- Colour: samples below 256 up to 8 bits.
#guard events [handlebKGD] (rgb8 ++ bkgd [1, 0, 0, 0, 0, 0]) ==
  #[Event.warning "bKGD: invalid color"]
#guard events [handlebKGD] (rgb8 ++ bkgd [0, 0, 1, 0, 0, 0]) ==
  #[Event.warning "bKGD: invalid color"]
#guard events [handlebKGD] (rgb8 ++ bkgd [0, 0, 0, 0, 1, 0]) ==
  #[Event.warning "bKGD: invalid color"]
#guard events [handlebKGD] (rgb16 ++ bkgd [1, 0, 1, 0, 1, 0]) == #[]
-- The CRC.
#guard results [handlebKGD] (gray8 ++ badCrc (bkgd [0, 5])) == some [.ok, .error]
#guard events [handlebKGD] (gray8 ++ badCrc (bkgd [0, 5])) == #[Event.warning "bKGD: CRC error"]

/-! ## `png_set_PLTE` and `png_set_tRNS` -/

/-- The state after `png_set_IHDR` of a 1 by 1 image of this bit depth and colour type. -/
def withInfo (bd ct : UInt8) : PngStruct stored :=
  (run (setIHDR 1 1 bd ct 0 0 0 : M stored Unit) start).2

/-- `png_set_PLTE` of `n` equal entries. -/
def setP (s : PngStruct stored) (n : Nat) :=
  run (setPLTE (Array.replicate n ((1 : UInt8), (2 : UInt8), (3 : UInt8))) : M stored Unit) s

#guard (setP (withInfo 8 3) 256).1.toOption == some ()
#guard (setP (withInfo 8 3) 256).2.infoNumPalette == 256
#guard (setP (withInfo 8 3) 256).2.numPalette == 256
#guard (setP (withInfo 8 3) 0).2.events == #[Event.error "Invalid palette"]
#guard (setP (withInfo 8 3) 257).2.events == #[Event.error "Invalid palette length"]
#guard (setP (withInfo 2 3) 4).1.toOption == some ()
#guard (setP (withInfo 2 3) 5).2.events == #[Event.error "Invalid palette length"]
#guard (setP (withInfo 2 3) 5).2.numPalette == 0
-- Another colour type: a warning, and the palette is not stored.
#guard (setP (withInfo 8 2) 257).2.events == #[Event.warning "Invalid palette length"]
#guard (setP (withInfo 8 2) 257).1.toOption == some ()
#guard (setP (withInfo 8 2) 257).2.numPalette == 0
#guard (setP (withInfo 8 2) 257).2.valid &&& Info.plte == 0
#guard (setP (withInfo 8 2) 256).2.infoNumPalette == 256
-- A second call replaces the first.
#guard (run (do setPLTE #[(1, 2, 3), (4, 5, 6)]; setPLTE #[(7, 8, 9)] : M stored Unit)
    (withInfo 8 3)).2.infoPalette.toList.take 2 == [⟨7, 8, 9⟩, ⟨0, 0, 0⟩]

/-- `png_set_tRNS` of these bytes, with the read struct's colour. -/
def setT (s : PngStruct stored) (bytes : List UInt8) (n : UInt32) :=
  run (settRNS ⟨bytes.toArray⟩ n : M stored Unit) s

#guard (setT (withInfo 8 3) [1, 2, 3] 3).2.infoNumTrans == 3
#guard (setT (withInfo 8 3) [1, 2, 3] 3).2.transAlpha.toList.take 5 == [1, 2, 3, 255, 255]
#guard (setT (withInfo 8 3) [1, 2, 3] 3).2.infoTransAlpha.size == 256
#guard (setT (withInfo 8 3) [1, 2, 3] 3).2.valid &&& Info.trns != 0
-- `png_ptr->num_trans` is not set by `png_set_tRNS`.
#guard (setT (withInfo 8 3) [1, 2, 3] 3).2.numTrans == 0
-- 256 is the largest; otherwise `trans_alpha` is not kept, and the count is.
#guard (setT (withInfo 8 3) (List.replicate 256 7) 256).2.infoTransAlpha.size == 256
#guard (setT (withInfo 8 3) (List.replicate 257 7) 257).2.infoTransAlpha.size == 0
#guard (setT (withInfo 8 3) (List.replicate 257 7) 257).2.transAlpha.size == 0
#guard (setT (withInfo 8 3) (List.replicate 257 7) 257).2.infoNumTrans == 257
#guard (setT (withInfo 8 3) (List.replicate 257 7) 257).2.valid &&& Info.trns != 0
-- A count of 0 is a count of 1 (the colour is given), and `trans_alpha` is dropped.
#guard (setT (withInfo 8 3) [] 0).2.infoNumTrans == 1
#guard (setT (withInfo 8 3) [] 0).2.infoTransAlpha.size == 0
#guard (setT (withInfo 8 3) [] 0).2.valid &&& Info.trns != 0
-- A new call drops what the earlier one stored.
#guard (run (do settRNS ⟨#[1, 2, 3]⟩ 3; settRNS ⟨#[9]⟩ 1 : M stored Unit)
    (withInfo 8 3)).2.infoTransAlpha.toList.take 3 == [9, 255, 255]
-- A negative count is not in 1 to 256, and is not 0.
#guard (setT (withInfo 8 3) [1] 0xffffffff).2.infoTransAlpha.size == 0
#guard (setT (withInfo 8 3) [1] 0xffffffff).2.infoNumTrans == 0xffff
-- The warning of out-of-range samples: grey and RGB below 16 bits only.
/-- `withInfo`, with the transparent colour of the read struct. -/
def withColor (bd ct : UInt8) (c : Color16) : PngStruct stored :=
  { withInfo bd ct with transColor := c }
#guard (setT (withColor 8 0 { gray := 256 }) [] 1).2.events ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
#guard (setT (withColor 8 0 { gray := 255 }) [] 1).2.events == #[]
#guard (setT (withColor 16 0 { gray := 65535 }) [] 1).2.events == #[]
#guard (setT (withColor 8 2 { blue := 256 }) [] 1).2.events ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
#guard (setT (withColor 8 2 { red := 255, green := 255, blue := 255 }) [] 1).2.events == #[]
#guard (setT (withColor 8 3 { gray := 256 }) [] 1).2.events == #[]
#guard (setT (withColor 8 2 { gray := 256 }) [] 1).2.events == #[]
#guard (setT (withColor 8 0 { red := 256 }) [] 1).2.events == #[]
#guard (setT (withColor 8 0 { gray := 256 }) [] 1).2.infoTransColor.gray == 256

end Png.Test.OraclePlteTrns
