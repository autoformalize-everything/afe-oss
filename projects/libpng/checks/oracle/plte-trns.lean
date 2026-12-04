import Png.Oracle.PlteTrns
import Png.Oracle.Ihdr

/-!
What task `libpng/oracle/plte-trns` provides: the chunks whose handlers look at the palette and at each other:
`PLTE`, `tRNS` and `bKGD` (`png_handle_PLTE` sees whether `tRNS` or `bKGD` came first), with the info-struct
setters they call. The warnings and errors are libpng 1.6.59's, measured with a reference application.

`go` reads an IHDR chunk first, with `handleIHDR`, the work of `libpng/oracle/ihdr` (a dependency of this task).
This file imports that module itself, so `Png.Oracle.PlteTrns` has no need to.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.PlteTrns

#check (handlePLTE : UInt32 → M stored HandleResult)
#check (handletRNS : UInt32 → M stored HandleResult)
#check (handlebKGD : UInt32 → M stored HandleResult)
#check (setPLTE : Array (UInt8 × UInt8 × UInt8) → M stored Unit)
#check (settRNS : ByteArray → UInt32 → M stored Unit)

def start : PngStruct stored := PngStruct.init stored {}

/- An IHDR chunk, then the chunks given, each read with `readChunkHeader` and handled; the result of each. -/
def go (hs : List (UInt32 → M stored HandleResult)) (bytes : List UInt8) :
    Except Failure (List HandleResult) × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      let first ← handleIHDR n
      let mut rs := [first]
      for h in hs do
        let n ← readChunkHeader
        rs := rs ++ [← h n]
      pure rs) start

def pal1 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 206, 236, 237, 201]
def plte2 : List UInt8 :=
  [0, 0, 0, 6, 80, 76, 84, 69, 255, 0, 0, 0, 255, 0, 210, 135, 239, 113]
def plteBig : List UInt8 :=
  [0, 0, 0, 12, 80, 76, 84, 69, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 112, 117, 6, 188]
def plteBad : List UInt8 :=
  [0, 0, 0, 4, 80, 76, 84, 69, 1, 2, 3, 4, 35, 219, 138, 171]
def trns79 : List UInt8 :=
  [0, 0, 0, 2, 116, 82, 78, 83, 7, 9, 64, 14, 227, 91]
def trnsLong : List UInt8 :=
  [0, 0, 0, 3, 116, 82, 78, 83, 7, 9, 1, 89, 252, 89, 132]
def gray : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]
def trns15 : List UInt8 :=
  [0, 0, 0, 2, 116, 82, 78, 83, 1, 5, 31, 226, 8, 246]

/- A palette image: PLTE then tRNS are both kept. -/
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trns79)).1.toOption ==
  some [HandleResult.ok, HandleResult.ok, HandleResult.ok]
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trns79)).2.numPalette == 2
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trns79)).2.numTrans == 2
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trns79)).2.mode &&& Mode.havePlte != 0
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trns79)).2.events.size == 0

/- More palette entries than the bit depth allows (up to 256) are cut to what it allows, silently
(`pngrutil.c:1028-1041`). -/
#guard (go [handlePLTE] (pal1 ++ plteBig)).2.numPalette == 2
#guard (go [handlePLTE] (pal1 ++ plteBig)).2.events.size == 0

/- tRNS before PLTE in a palette image is a benign error: a warning, and the chunk is dropped. -/
#guard (go [handletRNS, handlePLTE] (pal1 ++ trns79 ++ plte2)).1.toOption ==
  some [HandleResult.ok, HandleResult.error, HandleResult.ok]
#guard (go [handletRNS, handlePLTE] (pal1 ++ trns79 ++ plte2)).2.events ==
  #[Event.warning "tRNS: out of place"]
#guard (go [handlePLTE, handletRNS] (pal1 ++ plte2 ++ trnsLong)).2.events == #[Event.warning "tRNS: invalid"]

/- A palette chunk of the wrong size is an error for a palette image. -/
#guard (go [handlePLTE] (pal1 ++ plteBad)).2.events == #[Event.error "PLTE: invalid"]

/- In a grey image PLTE is ignored with a warning, and tRNS keeps samples that the bit depth cannot hold,
with `png_set_tRNS`'s warning (`pngset.c:1240-1258`). -/
#guard (go [handlePLTE] (gray ++ plte2)).2.events == #[Event.warning "PLTE: ignored in grayscale PNG"]
#guard (go [handletRNS] (gray ++ trns15)).2.events ==
  #[Event.warning "tRNS chunk has out-of-range samples for bit_depth"]
#guard (go [handletRNS] (gray ++ trns15)).2.numTrans == 1
