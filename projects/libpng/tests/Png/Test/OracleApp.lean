import Png.Oracle.App
import Png.Oracle.Chunk

/-! Unit tests of `Png.Oracle.App`, beyond the examples of `checks/oracle/app.lean`: the Adam7
geometry against the macros of `png.h` (`png.h:2684-2719`) and against the 8 by 8 pattern of
`png-3.md §8.1`, the samples of a row's bytes (`png-3.md §7.2`), `assemble` on events written by
hand (the callbacks of `docs/PLAN.md`, "The reference application"), and files that a small
encoder writes for every colour type and bit depth, interlaced or not, with one stored zlib block:
`decodeAll` must give back the image the encoder started from. What the comments say of libpng is
the behaviour of its progressive reader (`png_process_data`) in the default `pnglibconf.h`
configuration of libpng 1.6.59, as in the module doc of `Png.Oracle.App`. -/

namespace Png.Test.OracleApp

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Outcome Png.Oracle.App

/-! ## The geometry: `png.h` and the standard -/

/-- `PNG_PASS_START_ROW` (`png.h:2684`), as written there. -/
def startRow (pass : UInt32) : UInt32 :=
  ((1 &&& ~~~pass) <<< ((3 : UInt32) - (pass >>> 1))) &&& 7

/-- `PNG_PASS_START_COL` (`png.h:2685`). -/
def startCol (pass : UInt32) : UInt32 :=
  ((1 &&& pass) <<< ((3 : UInt32) - ((pass + 1) >>> 1))) &&& 7

/-- `PNG_PASS_ROW_OFFSET` (`png.h:2692`): the distance between two rows of the pass. -/
def rowOffset (pass : UInt32) : UInt32 :=
  if pass > 2 then (8 : UInt32) >>> ((pass - 1) >>> 1) else 8

/-- `PNG_PASS_COL_OFFSET` (`png.h:2693`): the distance between two columns of the pass. -/
def colOffset (pass : UInt32) : UInt32 := (1 : UInt32) <<< ((7 - pass) >>> 1)

/-- `PNG_PASS_ROW_SHIFT` (`png.h:2699`). -/
def rowShift (pass : UInt32) : UInt32 := if pass > 2 then (8 - pass) >>> 1 else 3

/-- `PNG_PASS_COL_SHIFT` (`png.h:2700`). -/
def colShift (pass : UInt32) : UInt32 := if pass > 1 then (7 - pass) >>> 1 else 3

/-- `PNG_PASS_ROWS` (`png.h:2707-2708`). -/
def macroRows (height pass : UInt32) : UInt32 :=
  (height + (((1 <<< rowShift pass) - 1) - startRow pass)) >>> rowShift pass

/-- `PNG_PASS_COLS` (`png.h:2709-2710`). -/
def macroCols (width pass : UInt32) : UInt32 :=
  (width + (((1 <<< colShift pass) - 1) - startCol pass)) >>> colShift pass

/- The tables the reader uses are the macros: the first column and row of each pass and the
distances (`png.h:2684-2693`), on every pass, which is what `passPlace` says; and the shifts are
the logarithms of the distances (`png.h:2687-2700`). -/
#guard (List.range 7).all fun p =>
  passPlace true p == some ((startCol p.toUInt32).toNat, (colOffset p.toUInt32).toNat,
    (startRow p.toUInt32).toNat, (rowOffset p.toUInt32).toNat)
#guard (List.range 7).all fun p =>
  1 <<< colShift p.toUInt32 == colOffset p.toUInt32 &&
  1 <<< rowShift p.toUInt32 == rowOffset p.toUInt32
#guard passPlace false 0 == some (0, 1, 0, 1) && passPlace false 5 == some (0, 1, 0, 1)
#guard passPlace true 7 == none

/- The pixels and the rows of a pass, `PNG_PASS_COLS` and `PNG_PASS_ROWS`, on every pass, for the
sizes from 0 to 40 (a pass that does not exist has none). -/
#guard (List.range 41).all fun n => (List.range 7).all fun p =>
  passCols n p == (macroCols n.toUInt32 p.toUInt32).toNat &&
  passRows n p == (macroRows n.toUInt32 p.toUInt32).toNat
#guard passCols 40 7 == 0 && passRows 40 7 == 0 && passCols 40 200 == 0

/-- `PNG_COL_FROM_PASS_COL` (`png.h:2718-2719`). -/
def colFromPassCol (xIn pass : UInt32) : UInt32 := (xIn <<< colShift pass) + startCol pass

/-- `PNG_ROW_FROM_PASS_ROW` (`png.h:2716-2717`). -/
def rowFromPassRow (yIn pass : UInt32) : UInt32 := (yIn <<< rowShift pass) + startRow pass

/- Pixel `x_in` of row `y_in` of the pass is at `PNG_COL_FROM_PASS_COL`, `PNG_ROW_FROM_PASS_ROW`,
which is `x0 + x_in * dx` and `y0 + y_in * dy` of `passPlace`. -/
#guard (List.range 7).all fun p => (List.range 20).all fun i =>
  (passPlace true p).map (fun (x0, dx, y0, dy) => (x0 + i * dx, y0 + i * dy)) ==
    some ((colFromPassCol i.toUInt32 p.toUInt32).toNat,
      (rowFromPassRow i.toUInt32 p.toUInt32).toNat)

/-- The pattern of `png-3.md §8.1`: the pass (1 to 7) that pixel `(x mod 8, y mod 8)` is sent in. -/
def pattern : List (List Nat) :=
  [[1, 6, 4, 6, 2, 6, 4, 6], [7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 5, 6, 5, 6, 5, 6],
   [7, 7, 7, 7, 7, 7, 7, 7], [3, 6, 4, 6, 3, 6, 4, 6], [7, 7, 7, 7, 7, 7, 7, 7],
   [5, 6, 5, 6, 5, 6, 5, 6], [7, 7, 7, 7, 7, 7, 7, 7]]

/-- The pass (1 to 7) of the pixel in column `x`, row `y`. -/
def passOf (x y : Nat) : Nat := (pattern.getD (y % 8) []).getD (x % 8) 0

/-- The scanlines of pass `k` (1 to 7) of an image `w` by `h`: "within each pass, the selected
pixels are transmitted left to right within a scanline, and selected scanlines sequentially from
top to bottom" (`png-3.md §8.1`). Each scanline is its image row and the columns of its pixels. -/
def passLines (w h k : Nat) : List (Nat × List Nat) :=
  (List.range h).filterMap fun y =>
    let xs := (List.range w).filter fun x => passOf x y == k
    if xs.isEmpty then none else some (y, xs)

/- The pass pattern is what the tables say, pixel by pixel: the pixel of pass `p` (0 to 6) at pass
position `(x_in, y_in)` is in pass `p + 1` of the pattern, whatever the size; and the rows of
`rowCount` are the scanlines the pattern gives (an empty pass has none). -/
#guard (List.range 7).all fun p => (List.range 12).all fun i => (List.range 12).all fun j =>
  (passPlace true p).map (fun (x0, dx, y0, dy) => passOf (x0 + i * dx) (y0 + j * dy)) ==
    some (p + 1)
#guard (List.range 18).all fun w => (List.range 18).all fun h =>
  ({ width := w + 1, height := h + 1, bitDepth := 8, colorType := 0, interlaced := true } :
      Header).rowCount ==
    ((List.range 7).map fun p => (passLines (w + 1) (h + 1) (p + 1)).length).foldl (· + ·) 0
#guard (List.range 18).all fun w => (List.range 18).all fun h =>
  ((List.range 7).map fun p => (passLines (w + 1) (h + 1) (p + 1)).length).foldl (· + ·) 0 ==
    ((List.range 7).map fun p =>
      if passCols (w + 1) p == 0 then 0 else passRows (h + 1) p).foldl (· + ·) 0

/- A few counts by hand: the 1 by 1 image has one row; the 3 by 3 image of `checks/oracle/vm.lean`
has the rows of passes 0, 3, 4, 5 and 6: `1 + 1 + 1 + 2 + 1`; the 8 by 8 image has one row in each
of passes 0, 1 and 2, two in each of 3 and 4 and four in each of 5 and 6: 15. An image that is not
interlaced has its height. -/
#guard ({ width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := true } :
  Header).rowCount == 1
#guard ({ width := 3, height := 3, bitDepth := 8, colorType := 0, interlaced := true } :
  Header).rowCount == 6
#guard ({ width := 8, height := 8, bitDepth := 8, colorType := 0, interlaced := true } :
  Header).rowCount == 15
#guard ({ width := 8, height := 8, bitDepth := 8, colorType := 0, interlaced := false } :
  Header).rowCount == 8
#guard ({ width := 9, height := 4, bitDepth := 8, colorType := 0, interlaced := false } :
  Header).rowCount == 4

/-! ## Samples -/

/- The channels of the five colour types, and of a number that is none (`default:`). -/
#guard [0, 2, 3, 4, 6].map channels == [1, 3, 1, 2, 4]
#guard channels 1 == 1 && channels 5 == 1 && channels 255 == 1

/- One-bit samples: the leftmost in the high-order bit (`png-3.md §7.2`); two-bit and four-bit
samples likewise; and a sample that lies beyond the bytes is 0. -/
#guard (List.range 8).map (sampleAt #[0b10110100] 1) == [1, 0, 1, 1, 0, 1, 0, 0]
#guard (List.range 4).map (sampleAt #[0b11100100] 2) == [3, 2, 1, 0]
#guard (List.range 4).map (sampleAt #[0xA5, 0x3C] 4) == [10, 5, 3, 12]
#guard (List.range 3).map (sampleAt #[7, 255, 0] 8) == [7, 255, 0]
#guard (List.range 3).map (sampleAt #[0x01, 0x02, 0xFF, 0xFE] 16) == [258, 65534, 0]
#guard sampleAt #[0b10100000] 1 8 == 0 && sampleAt #[0b10100000] 1 9 == 0
#guard sampleAt #[0xFF] 4 5 == 0 && sampleAt #[] 16 0 == 0

/-! ## `assemble` on events written by hand -/

/-- The events of the 2 by 2 grey image of `docs/PLAN.md`. -/
def grey : List Event :=
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
   Event.finish #[] none]

/-- Its image. -/
def greyImage : Image :=
  { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false, palette := [],
    trns := none, samples := [16, 32, 48, 64] }

#guard assemble grey == some greyImage
#guard encode (assemble grey) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]
#guard assemble [] == none

/- An image needs the info callback, the end callback and no error. -/
#guard assemble (grey.drop 1) == none
#guard assemble (grey.take 3) == none
#guard assemble (grey ++ [Event.error "late"]) == none
#guard assemble (Event.error "early" :: grey) == none
#guard assemble (grey.take 2 ++ [Event.error "in the middle"] ++ grey.drop 2) == none

/- A warning is told nothing about the image. -/
#guard assemble (Event.warning "w" :: grey ++ [Event.warning "x"]) == some greyImage
#guard assemble (grey.take 2 ++ [Event.warning "w"] ++ grey.drop 2) == some greyImage

/- Every row of the image must arrive, no more and no less: one row of two is an error, and so are
three rows of two. The rows are counted, not checked off, so two rows that are both row 0 are the
right number: the image has the later one, and its row 1 is 0. -/
#guard assemble [Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.finish #[] none] ==
  none
#guard assemble (grey.take 3 ++ [Event.row 1 0 (some #[1, 2])] ++ grey.drop 3) == none
#guard assemble [Event.info 2 2 8 0 0, Event.row 0 0 (some #[1, 2]), Event.row 0 0 (some #[3, 4]),
  Event.finish #[] none] ==
  some { greyImage with samples := [3, 4, 0, 0] }

/- A `NULL` row is not a row: it is not counted and not placed. -/
#guard assemble (grey.take 2 ++ [Event.row 7 3 none] ++ grey.drop 2) == some greyImage
#guard assemble [Event.info 2 2 8 0 0, Event.row 0 0 none, Event.row 0 0 (some #[16, 32]),
  Event.row 1 0 none, Event.row 1 0 (some #[48, 64]), Event.finish #[] none] == some greyImage

/- A row is placed by its number, so rows that arrive in another order give the same image. -/
#guard assemble [Event.info 2 2 8 0 0, Event.row 1 0 (some #[48, 64]),
  Event.row 0 0 (some #[16, 32]), Event.finish #[] none] == some greyImage

/- The first info callback gives the header; a second, which a late IDAT provokes, is ignored. -/
#guard assemble (grey.take 1 ++ [Event.info 1 1 16 6 1] ++ grey.drop 1) == some greyImage
#guard assemble (grey.take 3 ++ [Event.info 1 1 16 6 1] ++ grey.drop 3) == some greyImage

/- The end callback's palette and tRNS bytes go into the image as they are; a palette image has
one sample for a pixel, its index. -/
#guard assemble [Event.info 2 1 8 3 0, Event.row 0 0 (some #[1, 0]),
    Event.finish #[(10, 20, 30), (40, 50, 60)] (some #[255, 128])] ==
  some { width := 2, height := 1, bitDepth := 8, colorType := 3, interlaced := false,
         palette := [(10, 20, 30), (40, 50, 60)], trns := some [255, 128], samples := [1, 0] }
#guard assemble [Event.info 1 1 8 2 0, Event.row 0 0 (some #[1, 2, 3]),
    Event.finish #[(7, 8, 9)] (some #[0, 1, 0, 2, 0, 3])] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 2, interlaced := false,
         palette := [(7, 8, 9)], trns := some [0, 1, 0, 2, 0, 3], samples := [1, 2, 3] }
#guard assemble [Event.info 1 1 8 2 0, Event.row 0 0 (some #[1, 2, 3]),
    Event.finish #[] (some #[])] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 2, interlaced := false,
         palette := [], trns := some [], samples := [1, 2, 3] }

/- The channels of a pixel are in order, and a sixteen-bit sample is two bytes big-endian. -/
#guard assemble [Event.info 2 1 16 6 0, Event.row 0 0 (some #[0, 1, 0, 2, 0, 3, 0, 4, 1, 0, 2, 0, 3,
    0, 4, 0xFF]), Event.finish #[] none] ==
  some { width := 2, height := 1, bitDepth := 16, colorType := 6, interlaced := false,
         palette := [], trns := none, samples := [1, 2, 3, 4, 256, 512, 768, 1024 + 255] }
#guard assemble [Event.info 3 1 2 0 0, Event.row 0 0 (some #[0b00_01_10_00]),
    Event.finish #[] none] ==
  some { width := 3, height := 1, bitDepth := 2, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := [0, 1, 2] }
#guard assemble [Event.info 9 2 1 0 0, Event.row 0 0 (some #[0xFF, 0x80]),
    Event.row 1 0 (some #[0x00, 0x00]), Event.finish #[] none] ==
  some { width := 9, height := 2, bitDepth := 1, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := List.replicate 9 1 ++ List.replicate 9 0 }

/-- The events of the 3 by 3 interlaced image of `checks/oracle/vm.lean`, whose passes 0, 3, 4, 5
and 6 hold 10; 20; 30, 31; 40, 41; 50, 51, 52. -/
def interlaced3 : List Event :=
  [Event.info 3 3 8 0 1, Event.row 0 0 (some #[10]), Event.row 0 3 (some #[20]),
   Event.row 0 4 (some #[30, 31]), Event.row 0 5 (some #[40]), Event.row 1 5 (some #[41]),
   Event.row 0 6 (some #[50, 51, 52]), Event.finish #[] none]

/- An interlaced image is the rows of its passes at their places (`png.h:2716-2719`). -/
#guard assemble interlaced3 ==
  some { width := 3, height := 3, bitDepth := 8, colorType := 0, interlaced := true,
         palette := [], trns := none, samples := [10, 40, 20, 50, 51, 52, 30, 41, 31] }
/- ... in whatever order the rows arrive, but not with one missing or one too many. -/
#guard assemble ([Event.info 3 3 8 0 1] ++ ((interlaced3.drop 1).take 6).reverse ++
  [Event.finish #[] none]) == assemble interlaced3
#guard assemble (interlaced3.take 5 ++ interlaced3.drop 6) == none
#guard assemble (interlaced3.take 6 ++ [Event.row 1 6 (some #[0, 0, 0])] ++ interlaced3.drop 6) ==
  none
/- A row of a pass that does not exist is a row that arrived and has no place. -/
#guard assemble [Event.info 1 1 8 0 1, Event.row 0 0 (some #[5]), Event.finish #[] none] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := true,
         palette := [], trns := none, samples := [5] }
#guard assemble [Event.info 1 1 8 0 1, Event.row 0 7 (some #[5]), Event.finish #[] none] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := true,
         palette := [], trns := none, samples := [0] }
/- The pass does not matter for an image that is not interlaced. -/
#guard assemble [Event.info 1 1 8 0 0, Event.row 0 5 (some #[5]), Event.finish #[] none] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := [5] }
/- A row beyond the image counts but is not placed. -/
#guard assemble [Event.info 1 1 8 0 0, Event.row 4 0 (some #[5]), Event.finish #[] none] ==
  some { width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := [0] }
/- A header that claims far more than arrives is an error, and nothing is allocated for it. -/
#guard assemble [Event.info 1000000 1000000 16 6 0, Event.row 0 0 (some #[0, 0, 0, 0]),
  Event.finish #[] none] == none
#guard assemble [Event.info 1000000 1000000 16 6 1, Event.row 0 0 (some #[0, 0, 0, 0]),
  Event.finish #[] none] == none

/-! ## The callbacks one by one -/

/- The info callback keeps the first header; the row callback keeps rows with data; the end
callback keeps what the end gave; the error function records. -/
#guard (infoFn {} 7 9 8 2 1).header ==
  some { width := 7, height := 9, bitDepth := 8, colorType := 2, interlaced := true }
#guard (infoFn (infoFn {} 7 9 8 2 1) 1 1 1 0 0).header ==
  some { width := 7, height := 9, bitDepth := 8, colorType := 2, interlaced := true }
#guard (infoFn {} 7 9 8 2 0).header.map (·.interlaced) == some false
#guard (infoFn {} 7 9 8 2 7).header.map (·.interlaced) == some true
#guard (rowFn {} 3 2 none).rows.size == 0
#guard (rowFn {} 3 2 (some #[1, 2])).rows == #[{ number := 3, pass := 2, data := #[1, 2] }]
#guard (endFn {} #[⟨1, 2, 3⟩] (some #[4])).finish == some (#[⟨1, 2, 3⟩], some #[4])
#guard (endFn (endFn {} #[⟨1, 2, 3⟩] none) #[] (some #[4])).finish == some (#[], some #[4])
#guard (callback {} (Event.error "e")).failed && !(callback {} (Event.warning "w")).failed
#guard callback {} (Event.warning "w") == {}
#guard callback {} (Event.info 2 2 8 0 0) == infoFn {} 2 2 8 0 0
#guard callback {} (Event.row 1 0 (some #[1])) == rowFn {} 1 0 (some #[1])
#guard callback {} (Event.finish #[] none) == endFn {} #[] none

/-! ## Files of every kind, written by a small encoder -/

/-- The four bytes of a big-endian integer. -/
def be32 (n : Nat) : List UInt8 :=
  [(n / 2 ^ 24 % 256).toUInt8, (n / 2 ^ 16 % 256).toUInt8, (n / 2 ^ 8 % 256).toUInt8,
   (n % 256).toUInt8]

/-- A chunk of this type with this data and its right CRC. -/
def chunk (name : String) (data : List UInt8) : List UInt8 :=
  let typ := name.toUTF8.toList
  be32 data.length ++ typ ++ data ++
    be32 (Png.Oracle.Chunk.crc32 0 ⟨(typ ++ data).toArray⟩).toNat

/-- A zlib stream of one stored block holding `data` (below 65536 bytes). -/
def zlibStored (data : List UInt8) : List UInt8 :=
  let n := data.length
  [0x78, 0x01, 0x01, (n % 256).toUInt8, (n / 256).toUInt8, (255 - n % 256).toUInt8,
   (255 - n / 256).toUInt8] ++ data ++
    be32 (Png.Oracle.Zlib.Stored.adler32 1 ⟨data.toArray⟩).toNat

/-- The signature, the header, the palette if there is one, the image data and the end of a PNG. -/
def png (w h bd ct il : Nat) (data : List UInt8) (plte : List UInt8 := []) : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10] ++
    chunk "IHDR" (be32 w ++ be32 h ++ [bd.toUInt8, ct.toUInt8, 0, 0, il.toUInt8]) ++
    (if plte.isEmpty then [] else chunk "PLTE" plte) ++
    chunk "IDAT" (zlibStored data) ++ chunk "IEND" []

/-- The channels of a colour type, as the standard has it: the interpretation of a pixel in
Table 12 of `png-3.md §11.2.1`. -/
def chans (ct : Nat) : Nat := if ct == 2 then 3 else if ct == 4 then 2 else if ct == 6 then 4 else 1

/-- The sample of channel `c` of the pixel at column `x`, row `y`: a number of `bd` bits that
differs from its neighbours; at most 3 for a palette image (`ct = 3`), which has four entries. -/
def sample (bd ct c x y : Nat) : Nat :=
  (x * 7919 + y * 6151 + c * 977 + 12345) % (if ct == 3 then min 4 (2 ^ bd) else 2 ^ bd)

/-- The bytes of `ss`, samples of `bd` bits, packed `per` to a byte with the leftmost in the
high-order bits and the last byte padded with zero bits; `fuel` bounds the number of bytes. -/
def packBits (bd per : Nat) : Nat → List Nat → List UInt8
  | 0, _ => []
  | _, [] => []
  | fuel + 1, ss =>
    let byte := (List.range per).foldl (fun acc i => acc * 2 ^ bd + ss.getD i 0) 0
    byte.toUInt8 :: packBits bd per fuel (ss.drop per)

/-- The bytes of a scanline of samples: sixteen-bit samples big-endian, eight-bit ones as they are,
and 1, 2 or 4 bits packed with the leftmost sample in the high-order bits, the last byte padded
with zero bits (`png-3.md §7.2`). -/
def pack (bd : Nat) (samples : List Nat) : List UInt8 :=
  if bd == 16 then samples.flatMap fun s => [(s / 256).toUInt8, (s % 256).toUInt8]
  else if bd == 8 then samples.map Nat.toUInt8
  else packBits bd (8 / bd) samples.length samples

/-- The samples of the pixels in columns `xs` of row `y`, channel by channel. -/
def lineSamples (bd ct y : Nat) (xs : List Nat) : List Nat :=
  xs.flatMap fun x => (List.range (chans ct)).map fun c => sample bd ct c x y

/-- The palette of the palette images: four entries, of which a one-bit image keeps two (`png-3.md
§11.2.2` allows no more than `2 ^ bit depth`). -/
def entries : List (UInt8 × UInt8 × UInt8) :=
  [(10, 20, 30), (40, 50, 60), (70, 80, 90), (100, 110, 120)]

/-- The image: `w` by `h`, the depth, the colour type and whether it is interlaced, the palette of a
palette image (as many entries as a depth of `bd` bits has room for, at most four), no tRNS, and
the samples, row by row. -/
def image (w h bd ct il : Nat) : Image :=
  { width := w, height := h, bitDepth := bd, colorType := ct, interlaced := il == 1,
    palette := if ct == 3 then entries.take (2 ^ bd) else [], trns := none,
    samples := (List.range h).flatMap fun y => lineSamples bd ct y (List.range w) }

/-- The scanlines of the image as they are sent: the rows of the image, or the rows of the seven
passes in turn (`png-3.md §8.1`), each as its image row and the columns of its pixels. -/
def lines (w h il : Nat) : List (Nat × Nat × List Nat) :=
  if il == 0 then (List.range h).map fun y => (0, y, List.range w)
  else (List.range 7).flatMap fun p => (passLines w h (p + 1)).map fun (y, xs) => (p, y, xs)

/-- The filtered image data: every scanline with the filter type 0 (none) in front. -/
def imageData (w h bd ct il : Nat) : List UInt8 :=
  (lines w h il).flatMap fun (_, y, xs) => 0 :: pack bd (lineSamples bd ct y xs)

/-- The file of the image. -/
def file (w h bd ct il : Nat) : ByteArray :=
  ⟨(png w h bd ct il (imageData w h bd ct il) (if ct == 3 then
    (entries.take (2 ^ bd)).flatMap fun (r, g, b) => [r, g, b] else [])).toArray⟩

/-- The events of the run on that file, written down: the info callback, the rows of the scanlines
(a row's number is its number in the pass) and the end callback. -/
def events (w h bd ct il : Nat) : List Event :=
  let rows := (List.range 7).flatMap fun p =>
    let ls := (lines w h il).filter fun (q, _, _) => q == p
    ((List.range ls.length).zip ls).map fun (i, _, y, xs) =>
      Event.row i.toUInt32 p.toUInt8 (some (pack bd (lineSamples bd ct y xs)).toArray)
  [Event.info w.toUInt32 h.toUInt32 bd.toUInt8 ct.toUInt8 il.toUInt8] ++ rows ++
    [Event.finish ((if ct == 3 then entries.take (2 ^ bd) else []).toArray.map
      fun (r, g, b) => ⟨r, g, b⟩) none]

/-- The depths a colour type may have (`png-3.md §11.2.1`, the allowed bit depths of Table 12). -/
def depths (ct : Nat) : List Nat :=
  if ct == 0 then [1, 2, 4, 8, 16] else if ct == 3 then [1, 2, 4, 8] else [8, 16]

/-- Every colour type and depth, with the sizes `sizes`, interlaced or not. -/
def allKinds (sizes : List (Nat × Nat)) (p : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  [0, 2, 3, 4, 6].all fun ct => (depths ct).all fun bd => sizes.all fun (w, h) =>
    [0, 1].all fun il => p w h bd ct il

/- The encoder agrees with the file of `checks/oracle/app.lean`: the 2 by 2 grey image's bytes are
those of the minimal datastream when its data is that one, and it is that image. -/
#guard png 2 2 8 0 0 [0, 16, 32, 0, 48, 64] ==
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]
/- ... and `pack` is the packing of the standard. -/
#guard pack 1 [1, 0, 1, 1, 0, 1, 0, 0, 1] == [0b10110100, 0b10000000]
#guard pack 2 [3, 2, 1, 0, 2] == [0b11100100, 0b10000000]
#guard pack 4 [10, 5, 3] == [0xA5, 0x30]
#guard pack 16 [258, 65534] == [1, 2, 255, 254]
#guard pack 8 [7, 255] == [7, 255]

/- The events written down are those of the reader, the file is decoded to the image, and
`assemble` of the written events is that image: for every colour type and depth, non-interlaced and
interlaced, for the sizes 1 by 1, 3 by 2, and 9 by 9, in which all seven passes have pixels. -/
#guard allKinds [(1, 1), (3, 2)] fun w h bd ct il =>
  Png.Oracle.Vm.run stored [Png.Oracle.Vm.Op.feedAll] (file w h bd ct il) == events w h bd ct il
#guard allKinds [(1, 1), (3, 2)] fun w h bd ct il =>
  assemble (events w h bd ct il) == some (image w h bd ct il)
#guard allKinds [(1, 1), (3, 2)] fun w h bd ct il =>
  decodeAll stored (file w h bd ct il) == some (image w h bd ct il)
#guard allKinds [(9, 9)] fun w h bd ct il =>
  Png.Oracle.Vm.run stored [Png.Oracle.Vm.Op.feedAll] (file w h bd ct il) == events w h bd ct il
#guard allKinds [(9, 9)] fun w h bd ct il =>
  assemble (events w h bd ct il) == some (image w h bd ct il)
#guard allKinds [(9, 9)] fun w h bd ct il =>
  decodeAll stored (file w h bd ct il) == some (image w h bd ct il)

/-! ## The whole decode -/

open Png.Oracle.Vm (Op chunked run)

/-- A file whose zlib stream ends after two of the three rows of the image. -/
def shortFile : ByteArray := ⟨(png 2 3 8 0 0 [0, 1, 2, 0, 3, 4]).toArray⟩

/- Image data that stops early is not an error of libpng's: the chunk after the image data is an
error only if the zlib stream has not ended (`pngpread.c:420-427`), so the end callback comes at
IEND, after the rows that did arrive (`docs/surface-area/format.md`, section 4.5). It is not an
image: the application waits for every row. -/
#guard run stored [Op.feedAll] shortFile ==
  [Event.info 2 3 8 0 0, Event.row 0 0 (some #[1, 2]), Event.row 1 0 (some #[3, 4]),
   Event.finish #[] none]
#guard decodeAll stored shortFile == none
/- The same two rows are an image of two rows. -/
#guard decodeAll stored ⟨(png 2 2 8 0 0 [0, 1, 2, 0, 3, 4]).toArray⟩ ==
  some { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := [1, 2, 3, 4] }

/-- The file of that image without its IEND chunk (12 bytes: length, type, CRC). -/
def noIendFile : ByteArray :=
  let f := png 2 2 8 0 0 [0, 1, 2, 0, 3, 4]
  ⟨(f.take (f.length - 12)).toArray⟩

/- Without the IEND chunk there is no end callback and no image, with all the rows there. -/
#guard run stored [Op.feedAll] noIendFile ==
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[1, 2]), Event.row 1 0 (some #[3, 4])]
#guard decodeAll stored noIendFile == none

/- A filter type of 9 is an error of libpng's before its row is given: "bad adaptive filter value"
(`png_push_process_row`, `pngpread.c:621-627`) comes before the row callback, so no row arrives. -/
#guard run stored [Op.feedAll] ⟨(png 1 1 8 0 0 [9, 5]).toArray⟩ ==
  [Event.info 1 1 8 0 0, Event.error "bad adaptive filter value"]
#guard decodeAll stored ⟨(png 1 1 8 0 0 [9, 5]).toArray⟩ == none

/-- The file of the 2 by 2 image of `noIendFile` with a chunk of the type `name`, without data,
between its image data and its IEND chunk. -/
def chunkBeforeIendFile (name : String) : ByteArray :=
  let f := png 2 2 8 0 0 [0, 1, 2, 0, 3, 4]
  ⟨(f.take (f.length - 12) ++ chunk name [] ++ chunk "IEND" []).toArray⟩

/- An error of libpng's after all the rows have arrived is still an error: a chunk of an unknown
critical type is "unhandled critical chunk" (`png_handle_unknown`, `pngrutil.c:2964-2966`; the name
of the chunk comes first, `png_chunk_error`, `pngerror.c:425-438`), a fatal condition for the
standard too (`png-3.md §13.1`). Both rows arrive and there is no end callback. -/
#guard run stored [Op.feedAll] (chunkBeforeIendFile "ABCD") ==
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[1, 2]), Event.row 1 0 (some #[3, 4]),
   Event.error "ABCD: unhandled critical chunk"]
#guard decodeAll stored (chunkBeforeIendFile "ABCD") == none
/- The same chunk with a lower-case first letter is ancillary, and an unknown ancillary chunk is not
an error (`pngrutil.c:2965-2966`: only a critical one is; `png-3.md §13.1`): the image comes out. -/
#guard decodeAll stored (chunkBeforeIendFile "abCD") ==
  some { greyImage with samples := [1, 2, 3, 4] }

/- Image data beyond the image is a warning and the image stays (`allowExtraImageData`, with the
warning "Extra compressed data in IDAT"). -/
#guard run stored [Op.feedAll] ⟨(png 2 2 8 0 0 [0, 1, 2, 0, 3, 4, 0, 5, 6]).toArray⟩ ==
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[1, 2]), Event.row 1 0 (some #[3, 4]),
   Event.warning "Extra compressed data in IDAT", Event.finish #[] none]
#guard decodeAll stored ⟨(png 2 2 8 0 0 [0, 1, 2, 0, 3, 4, 0, 5, 6]).toArray⟩ ==
  some { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false,
         palette := [], trns := none, samples := [1, 2, 3, 4] }

/- `decode` runs a program: the chunking of the input does not change an image that arrives, a
program that feeds too little gives no image, and one that feeds nothing none. -/
#guard [1, 2, 3, 7, 64, 1000].all fun n =>
  decode stored (chunked n (file 3 3 16 2 1).size) (file 3 3 16 2 1) ==
    decodeAll stored (file 3 3 16 2 1)
#guard [1, 5, 40].all fun n =>
  decode stored (chunked n (file 9 9 1 3 1).size) (file 9 9 1 3 1) ==
    some (image 9 9 1 3 1)
#guard decode stored [] (file 3 3 8 0 0) == none
#guard decode stored [Op.feed 10] (file 3 3 8 0 0) == none
#guard decode stored [Op.feed 40, Op.feedAll] (file 3 3 8 0 0) == some (image 3 3 8 0 0)
#guard decode stored [Op.feedAll] ByteArray.empty == none
#guard decodeAll stored (file 3 3 8 0 0) == decode stored [Op.feedAll] (file 3 3 8 0 0)

/- A program that calls `png_set_interlace_handling` (`pngtrans.c:126-138`) is not this
application's: it changes nothing for an image that is not interlaced, and for the 1 by 1
interlaced image, whose one row is the same row; but for a larger interlaced image the rows come
spread over the width and numbered by image row, there are more of them than the image has, and
the result is an error. -/
#guard decode stored [Op.setInterlace true, Op.feedAll] (file 3 3 8 0 0) ==
  decodeAll stored (file 3 3 8 0 0)
#guard decode stored [Op.setInterlace true, Op.feedAll] (file 1 1 8 0 1) ==
  decodeAll stored (file 1 1 8 0 1)
#guard decode stored [Op.setInterlace true, Op.feedAll] (file 3 3 8 0 1) == none

end Png.Test.OracleApp
