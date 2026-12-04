import Png.Oracle.Ihdr

/-! Unit tests of `Png.Oracle.Ihdr`: `png_check_IHDR` (`png.c:1960-2122`) test by test, in the
C's order, `png_set_IHDR` (`pngset.c:434-472`) and `png_handle_IHDR` (`pngrutil.c:907-980`). -/

namespace Png.Test.OracleIhdr

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr

/-- A new read struct with the library's limits. -/
def start : PngStruct stored := PngStruct.init stored {}

/-- The events `checkIHDR` gives for these arguments. -/
def events (w h : UInt32) (bd ct il cm fm : UInt8) : Array Event :=
  (run (checkIHDR w h bd ct il cm fm : M stored Unit) start).2.events

/-- The warnings and the error that end `checkIHDR`. -/
def invalid (ws : List String) : Array Event :=
  (ws.map Event.warning).toArray ++ #[Event.error "Invalid IHDR data"]

#guard events 1 1 8 0 0 0 0 == #[]
#guard events 0 1 8 0 0 0 0 == invalid ["Image width is zero in IHDR"]
#guard events 0x80000000 1 8 0 0 0 0 ==
  invalid ["Invalid image width in IHDR", "Image width exceeds user limit in IHDR"]
#guard events 1 0 8 0 0 0 0 == invalid ["Image height is zero in IHDR"]
#guard events 1 0x80000000 8 0 0 0 0 ==
  invalid ["Invalid image height in IHDR", "Image height exceeds user limit in IHDR"]
#guard events 1 1000001 8 0 0 0 0 == invalid ["Image height exceeds user limit in IHDR"]
#guard events 1000000 1000000 8 0 0 0 0 == #[]
#guard events 0xffffffff 0 8 0 0 0 0 ==
  invalid ["Invalid image width in IHDR", "Image width exceeds user limit in IHDR",
    "Image height is zero in IHDR"]
#guard events 1 1 3 0 0 0 0 == invalid ["Invalid bit depth in IHDR"]
#guard events 1 1 0 0 0 0 0 == invalid ["Invalid bit depth in IHDR"]
#guard events 1 1 8 1 0 0 0 == invalid ["Invalid color type in IHDR"]
#guard events 1 1 8 5 0 0 0 == invalid ["Invalid color type in IHDR"]
#guard events 1 1 8 7 0 0 0 == invalid ["Invalid color type in IHDR"]
#guard events 1 1 8 255 0 0 0 == invalid ["Invalid color type in IHDR"]
#guard events 1 1 16 3 0 0 0 == invalid ["Invalid color type/bit depth combination in IHDR"]
#guard events 1 1 4 2 0 0 0 == invalid ["Invalid color type/bit depth combination in IHDR"]
#guard events 1 1 4 4 0 0 0 == invalid ["Invalid color type/bit depth combination in IHDR"]
#guard events 1 1 4 6 0 0 0 == invalid ["Invalid color type/bit depth combination in IHDR"]
#guard events 1 1 1 0 0 0 0 == #[]
#guard events 1 1 16 6 0 0 0 == #[]
#guard events 1 1 8 3 1 0 0 == #[]
#guard events 1 1 8 0 2 0 0 == invalid ["Unknown interlace method in IHDR"]
#guard events 1 1 8 0 255 0 0 == invalid ["Unknown interlace method in IHDR"]
#guard events 1 1 8 0 0 1 0 == invalid ["Unknown compression method in IHDR"]
#guard events 1 1 8 0 0 0 1 == invalid ["Unknown filter method in IHDR"]
-- Filter method 64 is not allowed either: `mng_features_permitted` is 0 (`png.c:2096`).
#guard events 1 1 8 2 0 0 64 == invalid ["Unknown filter method in IHDR"]
-- Every test fails, in the C's order.
#guard events 0 0 3 1 2 1 1 ==
  invalid ["Image width is zero in IHDR", "Image height is zero in IHDR",
    "Invalid bit depth in IHDR", "Invalid color type in IHDR",
    "Unknown interlace method in IHDR", "Unknown compression method in IHDR",
    "Unknown filter method in IHDR"]

/-- The user limits are `png_struct`'s: smaller ones are used. -/
def small : PngStruct stored := { start with userWidthMax := 10, userHeightMax := 20 }

#guard (run (checkIHDR 10 20 8 0 0 0 0 : M stored Unit) small).1.toOption == some ()
#guard (run (checkIHDR 11 20 8 0 0 0 0 : M stored Unit) small).2.events ==
  invalid ["Image width exceeds user limit in IHDR"]
#guard (run (checkIHDR 10 21 8 0 0 0 0 : M stored Unit) small).2.events ==
  invalid ["Image height exceeds user limit in IHDR"]

/-- With `PNG_HAVE_PNG_SIGNATURE` set (the sequential reader) a filter method gives both
warnings (`png.c:2099-2108`); the progressive reader never sets it. -/
def withSig : PngStruct stored := { start with mode := start.mode ||| Mode.havePngSignature }

#guard (run (checkIHDR 1 1 8 0 0 0 1 : M stored Unit) withSig).2.events ==
  invalid ["Unknown filter method in IHDR", "Invalid filter method in IHDR"]
#guard (run (checkIHDR 1 1 8 0 0 0 0 : M stored Unit) withSig).2.events == #[]

/-- `png_set_IHDR` on a new read struct. -/
def set (w h : UInt32) (bd ct il cm fm : UInt8) :=
  run (setIHDR w h bd ct il cm fm : M stored Unit) start

#guard (set 5 7 8 2 1 0 0).1.toOption == some ()
#guard (set 5 7 8 2 1 0 0).2.infoWidth == 5 && (set 5 7 8 2 1 0 0).2.infoHeight == 7
#guard (set 5 7 8 2 1 0 0).2.infoBitDepth == 8 && (set 5 7 8 2 1 0 0).2.infoColorType == 2
#guard (set 5 7 8 2 1 0 0).2.infoInterlaceType == 1
#guard (set 5 7 8 2 1 0 0).2.infoCompressionType == 0
#guard (set 5 7 8 2 1 0 0).2.infoFilterType == 0
#guard (set 5 7 8 2 1 0 0).2.infoChannels == 3 && (set 5 7 8 2 1 0 0).2.infoPixelDepth == 24
#guard (set 5 7 8 2 1 0 0).2.infoRowbytes == 15
-- Channels per colour type, pixel depth and row bytes (`PNG_ROWBYTES`, `pngpriv.h:754-757`).
#guard (set 3 1 1 0 0 0 0).2.infoChannels == 1 && (set 3 1 1 0 0 0 0).2.infoRowbytes == 1
#guard (set 9 1 1 0 0 0 0).2.infoRowbytes == 2
#guard (set 3 1 4 0 0 0 0).2.infoRowbytes == 2
#guard (set 3 1 8 3 0 0 0).2.infoChannels == 1 && (set 3 1 8 3 0 0 0).2.infoRowbytes == 3
#guard (set 3 1 16 4 0 0 0).2.infoChannels == 2 && (set 3 1 16 4 0 0 0).2.infoPixelDepth == 32
#guard (set 3 1 16 4 0 0 0).2.infoRowbytes == 12
#guard (set 3 1 16 6 0 0 0).2.infoChannels == 4 && (set 3 1 16 6 0 0 0).2.infoPixelDepth == 64
-- A row of the largest width, with the user limit lifted (`size_t` does not wrap).
#guard (run (setIHDR 0x7fffffff 1 16 6 0 0 0 : M stored Unit)
    { start with userWidthMax := 0x7fffffff }).2.infoRowbytes == 0x7fffffff * 8
-- A failed check leaves the stored header and not the computed fields.
#guard (set 5 7 3 2 0 0 0).1.toOption == none
#guard (set 5 7 3 2 0 0 0).2.infoBitDepth == 3 && (set 5 7 3 2 0 0 0).2.infoWidth == 5
#guard (set 5 7 3 2 0 0 0).2.infoChannels == 0 && (set 5 7 3 2 0 0 0).2.infoRowbytes == 0
#guard (set 5 7 3 2 0 0 0).2.events ==
  invalid ["Invalid bit depth in IHDR", "Invalid color type/bit depth combination in IHDR"]

/-- The chunk `IHDR` with these 13 bytes of data and the CRC `crc`. -/
def chunk (data : List UInt8) (crc : List UInt8) : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82] ++ data ++ crc

/-- `png_handle_IHDR` on the bytes of a chunk, after `png_read_chunk_header`. -/
def read (bytes : List UInt8) :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      handleIHDR n) start

/-- A 5 x 7 image, 8 bits, RGB, Adam7, the CRC from Python's `zlib.crc32`. -/
def rgb57 : List UInt8 :=
  chunk [0, 0, 0, 5, 0, 0, 0, 7, 8, 2, 0, 0, 1] [0x38, 0xc2, 0x20, 0x2f]

#guard (read rgb57).1.toOption == some HandleResult.ok
#guard (read rgb57).2.events == #[]
#guard (read rgb57).2.mode &&& Mode.haveIhdr != 0
#guard (read rgb57).2.width == 5 && (read rgb57).2.height == 7
#guard (read rgb57).2.bitDepth == 8 && (read rgb57).2.colorType == 2
#guard (read rgb57).2.interlaced == 1
#guard (read rgb57).2.compressionType == 0 && (read rgb57).2.filterType == 0
#guard (read rgb57).2.channels == 3 && (read rgb57).2.pixelDepth == 24
#guard (read rgb57).2.rowbytes == 15
#guard (read rgb57).2.infoWidth == 5 && (read rgb57).2.infoChannels == 3
#guard (read rgb57).2.infoRowbytes == 15

/-- An invalid colour type: the fields are stored in the struct (`pngrutil.c:933-967`) before
`png_set_IHDR` finds the error, with the channels of the default case (`pngrutil.c:945`). -/
def badColor : List UInt8 :=
  chunk [0, 0, 0, 5, 0, 0, 0, 7, 8, 9, 0, 0, 0] [152, 196, 151, 184]

#guard (read badColor).1.toOption == none
#guard (read badColor).2.events == invalid ["Invalid color type in IHDR"]
#guard (read badColor).2.mode &&& Mode.haveIhdr != 0
#guard (read badColor).2.width == 5 && (read badColor).2.colorType == 9
#guard (read badColor).2.channels == 1 && (read badColor).2.rowbytes == 5
#guard (read badColor).2.infoColorType == 9 && (read badColor).2.infoChannels == 0

/-- An invalid bit depth for RGB. -/
def badDepth : List UInt8 :=
  chunk [0, 0, 0, 5, 0, 0, 0, 7, 3, 2, 0, 0, 0] [56, 21, 33, 168]

#guard (read badDepth).2.events ==
  invalid ["Invalid bit depth in IHDR", "Invalid color type/bit depth combination in IHDR"]
#guard (read badDepth).2.pixelDepth == 9 && (read badDepth).2.rowbytes == 5

/-- A width above 2^31 - 1: the error of `png_get_uint_31` (`pngrutil.c:924`), nothing stored. -/
def bigWidth : List UInt8 :=
  chunk [0x80, 0, 0, 0, 0, 0, 0, 7, 8, 2, 0, 0, 0] [9, 134, 254, 234]

#guard (read bigWidth).2.events == #[Event.error "PNG unsigned integer out of range"]
#guard (read bigWidth).2.width == 0 && (read bigWidth).2.mode &&& Mode.haveIhdr != 0

/-- A wrong CRC of a critical chunk is an error before any field is read (`pngrutil.c:922`). -/
def badCrc : List UInt8 := chunk [0, 0, 0, 5, 0, 0, 0, 7, 8, 2, 0, 0, 0] [0, 0, 0, 0]

#guard (read badCrc).2.events == #[Event.error "IHDR: CRC error"]
#guard (read badCrc).2.width == 0 && (read badCrc).2.mode &&& Mode.haveIhdr != 0

end Png.Test.OracleIhdr
