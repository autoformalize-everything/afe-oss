import Png.Oracle.Ihdr

/-!
What task `libpng/oracle/ihdr` provides: `png_handle_IHDR` and `png_check_IHDR` with the header fields they
set. The warnings and errors are libpng 1.6.59's, measured with a reference application; in particular the
progressive reader never sets `PNG_HAVE_PNG_SIGNATURE`, so a filter method other than 0 gives one warning here
(the sequential reader gives two: `png.c:2089-2108`).
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr

#check (checkIHDR : UInt32 → UInt32 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → M stored Unit)
#check (setIHDR : UInt32 → UInt32 → UInt8 → UInt8 → UInt8 → UInt8 → UInt8 → M stored Unit)
#check (handleIHDR : UInt32 → M stored HandleResult)

def start : PngStruct stored := PngStruct.init stored {}

def readIhdr (bytes : List UInt8) : Except Failure HandleResult × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      handleIHDR n) start

def ihdrOk : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]

#guard (readIhdr ihdrOk).1.toOption == some HandleResult.ok
#guard (readIhdr ihdrOk).2.width == 2 && (readIhdr ihdrOk).2.height == 2
#guard (readIhdr ihdrOk).2.bitDepth == 8 && (readIhdr ihdrOk).2.colorType == 0
#guard (readIhdr ihdrOk).2.channels == 1 && (readIhdr ihdrOk).2.pixelDepth == 8
#guard (readIhdr ihdrOk).2.rowbytes == 2
#guard (readIhdr ihdrOk).2.mode &&& Mode.haveIhdr != 0
#guard (readIhdr ihdrOk).2.events.size == 0

/- Every test of `png_check_IHDR` that fails is a warning, then one error ends it (`png.c:2002-2121`). -/
def ihdrW0 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 83, 40, 130, 197]
def ihdrBd3 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 3, 0, 0, 0, 0, 32, 13, 99, 233]
def ihdrF1 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 1, 0, 78, 198, 99, 185]
def ihdrCrc : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0]

def bad (bytes : List UInt8) : Array Event := (readIhdr bytes).2.events

#guard bad ihdrW0 == #[Event.warning "Image width is zero in IHDR", Event.error "Invalid IHDR data"]
#guard bad ihdrBd3 == #[Event.warning "Invalid bit depth in IHDR", Event.error "Invalid IHDR data"]
#guard bad ihdrF1 == #[Event.warning "Unknown filter method in IHDR", Event.error "Invalid IHDR data"]
#guard bad ihdrCrc == #[Event.error "IHDR: CRC error"]

/- The width and the height are read with `png_get_uint_31` (`pngrutil.c:924-925`): above 2^31 - 1 that is an
error of its own, before `png_check_IHDR` runs; 2^31 - 1 itself gets as far as the user limit. -/
def ihdrBigW : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 128, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0, 243, 66, 167, 210]
def ihdrBigH : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 128, 0, 0, 0, 8, 0, 0, 0, 0, 124, 64, 243, 188]
def ihdrMaxW : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 127, 255, 255, 255, 0, 0, 0, 2, 8, 0, 0, 0, 0, 3, 201, 30, 175]

#guard bad ihdrBigW == #[Event.error "PNG unsigned integer out of range"]
#guard bad ihdrBigH == #[Event.error "PNG unsigned integer out of range"]
#guard bad ihdrMaxW ==
  #[Event.warning "Image width exceeds user limit in IHDR", Event.error "Invalid IHDR data"]

/- The user limits (`png_set_user_limits`) are checked in the same place. -/
#guard (run (checkIHDR 1000001 1 8 0 0 0 0 : M stored Unit) start).2.events ==
  #[Event.warning "Image width exceeds user limit in IHDR", Event.error "Invalid IHDR data"]
#guard (run (checkIHDR 1000000 1000000 8 0 0 0 0 : M stored Unit) start).1.toOption == some ()
