import Png.Oracle.Vm

/-! Unit tests of `Png.Oracle.Vm`, beyond the examples of `checks/oracle/vm.lean`: the program
format at its edges, the settings against the C functions they mirror (`pngrtran.c:41-106`,
`pngset.c:1869-1943`), the errors and `RESUME`, and the trace format. The 2 by 2 grey image and
the 3 by 3 interlaced image are those of the check, with zlib streams of stored blocks. -/

namespace Png.Test.OracleVm

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Vm

/-- A whole PNG file: a 2 by 2 grey 8-bit image. -/
def base : ByteArray :=
  ⟨#[137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0,
    0, 0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32,
    0, 48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96,
    130]⟩

/-- The events of that image. -/
def done : List Event :=
  [Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
   Event.finish #[] none]

/-- A whole PNG file: a 3 by 3 grey image, interlaced. -/
def interlaced : ByteArray :=
  ⟨#[137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 3, 0, 0, 0, 3, 8, 0,
    0, 0, 1, 4, 68, 218, 245, 0, 0, 0, 26, 73, 68, 65, 84, 120, 1, 1, 15, 0, 240, 255, 0, 10, 0,
    20, 0, 30, 31, 0, 40, 0, 41, 0, 50, 51, 52, 6, 227, 1, 70, 5, 64, 119, 15, 0, 0, 0, 0, 73,
    69, 78, 68, 174, 66, 96, 130]⟩

/-- Its events without interlace handling: the rows of each pass. -/
def plain : List Event :=
  [Event.info 3 3 8 0 1, Event.row 0 0 (some #[10]), Event.row 0 3 (some #[20]),
    Event.row 0 4 (some #[30, 31]), Event.row 0 5 (some #[40]), Event.row 1 5 (some #[41]),
    Event.row 0 6 (some #[50, 51, 52]), Event.finish #[] none]

/-- The flags of a new read struct after the setting `m`, and its events. -/
def after (m : M stored Unit) : UInt32 × List Event :=
  let s := (Png.Oracle.State.run m (PngStruct.init stored {})).2
  (s.flags, s.events.toList)

/-- The flags of a new read struct. -/
def start : UInt32 := (after (pure ())).1

/- The program format: every instruction round-trips, and its bytes are the PLAN's. -/
#guard encodeProgram [] == ⟨#[0]⟩
#guard encodeProgram [Op.setCrc 1 2, Op.setBenign true, Op.resume false] ==
  ⟨#[0x04, 1, 2, 0x05, 1, 0x09, 0, 0x00]⟩
#guard encodeProgram [Op.setLimits 0x01020304 0x0A0B0C0D, Op.setChunkCache 258,
    Op.setChunkMalloc 0xFFFFFFFF] ==
  ⟨#[0x06, 4, 3, 2, 1, 13, 12, 11, 10, 0x07, 2, 1, 0, 0, 0x08, 255, 255, 255, 255, 0x00]⟩
#guard decodeProgram (encodeProgram [Op.setLimits 0x01020304 0x0A0B0C0D, Op.feed 65535]) ==
  [Op.setLimits 0x01020304 0x0A0B0C0D, Op.feed 65535]
#guard decodeProgram ⟨#[]⟩ == [] && decodeProgram ⟨#[0x00, 0x02]⟩ == []

/- Every operand cut short ends the program, with what came before it. -/
#guard decodeProgram ⟨#[0x02, 0x01, 5]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x03]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x04, 1]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x06, 1, 0, 0, 0, 1, 0, 0]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x07, 1, 0, 0]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x08]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x02, 0x09]⟩ == [Op.feedAll]
#guard decodeProgram ⟨#[0x0A, 0x02]⟩ == []

/- A flag operand is true for any byte that is not zero (`pngset.c:1936`). -/
#guard decodeProgram ⟨#[0x05, 7, 0x03, 0, 0x09, 2]⟩ ==
  [Op.setBenign true, Op.setInterlace false, Op.resume true]

/- `chunked`: the pieces cover the input, and `n` is in the range of the operand. -/
#guard chunked 0 3 == [Op.feed 1, Op.feed 1, Op.feed 1]
#guard chunked 3 6 == [Op.feed 3, Op.feed 3] && chunked 4 5 == [Op.feed 4, Op.feed 4]
#guard chunked 100000 70000 == [Op.feed 65535, Op.feed 65535]
#guard (chunked 7 74).length == 11

/- Feeding: a piece past the end is what is left, and an empty piece changes nothing. -/
#guard run stored [Op.feed 0, Op.feed 74, Op.feed 5, Op.feedAll] base == done
#guard run stored [] base == [] && run stored [Op.feedAll] ByteArray.empty == []
#guard run stored (chunked 7 74) base == done

/- `png_set_crc_action` (`pngrtran.c:41-106`): the flags of each action. -/
#guard (after (setCrcAction 3 3)).1 == Flag.crcCriticalUse ||| Flag.crcAncillaryUse |||
  Flag.benignErrorsWarn ||| Flag.appWarningsWarn
#guard (after (setCrcAction 4 4)).1 ==
  Flag.crcCriticalUse ||| Flag.crcCriticalIgnore ||| Flag.crcAncillaryUse |||
  Flag.crcAncillaryNowarn ||| Flag.benignErrorsWarn ||| Flag.appWarningsWarn
#guard (after (setCrcAction 0 1)).1 == Flag.crcAncillaryNowarn ||| start
#guard (after (setCrcAction 1 2)).1 == start
#guard (after (setCrcAction 3 3 *> setCrcAction 5 5)).1 == (after (setCrcAction 3 3)).1
#guard (after (setCrcAction 4 4 *> setCrcAction 200 77)).1 == start
#guard (after (setCrcAction 3 4 *> setCrcAction 4 3)).1 ==
  Flag.crcCriticalUse ||| Flag.crcCriticalIgnore ||| Flag.crcAncillaryUse ||| start
/- Discarding critical data is not valid (`pngrtran.c:65-67`): a warning, then the default. -/
#guard (after (setCrcAction 2 2)) ==
  (start, [Event.warning "Can't discard critical data on CRC error"])
#guard (after (setCrcAction 5 2)) == (start, [])

/- `png_set_benign_errors` (`pngset.c:1926-1943`): the three flags together; `start` has the first
two (`pngread.c:62`, `pngread.c:68`). -/
#guard (after (setBenignErrors true)).1 ==
  Flag.benignErrorsWarn ||| Flag.appWarningsWarn ||| Flag.appErrorsWarn
#guard (after (setBenignErrors false)).1 == 0
#guard (after (setBenignErrors false *> setBenignErrors true)).1 ==
  Flag.benignErrorsWarn ||| Flag.appWarningsWarn ||| Flag.appErrorsWarn

/- The other flags survive the setting. -/
#guard (after (setCrcAction 3 3 *> setBenignErrors false)).1 ==
  Flag.crcCriticalUse ||| Flag.crcAncillaryUse

/- `png_set_user_limits`, `png_set_chunk_cache_max`, `png_set_chunk_malloc_max`
(`pngset.c:1869-1920`): 0 is unlimited for the last one only. -/
/-- The four limits of a new read struct after the setting `m`: width, height, chunk cache, chunk
malloc. -/
def limitsOf (m : M stored Unit) : UInt32 × UInt32 × UInt32 × UInt64 :=
  let s := (Png.Oracle.State.run m (PngStruct.init stored {})).2
  (s.userWidthMax, s.userHeightMax, s.userChunkCacheMax, s.userChunkMallocMax)

#guard limitsOf (pure ()) == (1000000, 1000000, 1000, 8000000)
#guard limitsOf (setUserLimits 7 9) == (7, 9, 1000, 8000000)
#guard limitsOf (setChunkCacheMax 0) == (1000000, 1000000, 0, 8000000)
#guard limitsOf (setChunkMallocMax 0) == (1000000, 1000000, 1000, 0xFFFFFFFFFFFFFFFF)
#guard limitsOf (setChunkMallocMax 99) == (1000000, 1000000, 1000, 99)

/- A limit smaller than the image is the IHDR's warnings and its error (`png_set_IHDR`'s checks); a
limit that is enough is not seen; after the error `RESUME` goes on with what is left. -/
#guard run stored [Op.setLimits 1 1, Op.feedAll] base ==
  [Event.warning "Image width exceeds user limit in IHDR",
   Event.warning "Image height exceeds user limit in IHDR", Event.error "Invalid IHDR data"]
#guard run stored [Op.setLimits 2 2, Op.feedAll] base == done
#guard run stored [Op.setLimits 1 100, Op.resume true, Op.feedAll] base ==
  [Event.warning "Image width exceeds user limit in IHDR", Event.error "Invalid IHDR data"]
#guard run stored [Op.feed 20, Op.setLimits 1 1, Op.feedAll] base ==
  [Event.warning "Image width exceeds user limit in IHDR",
   Event.warning "Image height exceeds user limit in IHDR", Event.error "Invalid IHDR data"]

/- An error stops the run unless `RESUME` is set; the piece that failed is spent. -/
/-- Eight bytes that are not a signature. -/
def junk : ByteArray := ⟨#[104, 101, 108, 108, 111, 32, 119, 111]⟩
#guard run stored [Op.feed 8, Op.feedAll] (junk ++ base) == [Event.error "Not a PNG file"]
#guard run stored [Op.resume true, Op.feed 8, Op.feedAll] (junk ++ base) ==
  [Event.error "Not a PNG file", Event.error "PNG file corrupted by ASCII conversion"]
#guard run stored [Op.resume true, Op.resume false, Op.feed 8, Op.feedAll] (junk ++ base) ==
  [Event.error "Not a PNG file"]
#guard run stored [Op.feed 8, Op.resume true, Op.feedAll] (junk ++ base) ==
  [Event.error "Not a PNG file"]

/- The CRC of the IHDR is wrong: an error, or with `SETCRC` the data is used, with a warning for
`PNG_CRC_WARN_USE` and without one for `PNG_CRC_QUIET_USE`. -/
/-- The file with the CRC of its IHDR changed. -/
def badCrc : ByteArray := base.set! 32 0
#guard run stored [Op.feedAll] badCrc == [Event.error "IHDR: CRC error"]
#guard run stored [Op.setCrc 4 0, Op.feedAll] badCrc == done
#guard run stored [Op.setCrc 3 0, Op.feedAll] badCrc == Event.warning "IHDR: CRC error" :: done
#guard run stored [Op.setCrc 2 0, Op.feedAll] badCrc ==
  [Event.warning "Can't discard critical data on CRC error", Event.error "IHDR: CRC error"]
#guard run stored [Op.setCrc 3 0, Op.setCrc 5 5, Op.feedAll] badCrc ==
  Event.warning "IHDR: CRC error" :: done
#guard run stored [Op.setCrc 3 0, Op.setCrc 1 5, Op.feedAll] badCrc ==
  [Event.error "IHDR: CRC error"]

/- `SETINTERLACE`: it takes effect until the info callback has run, the last setting counts, and an
image that is not interlaced does not change. -/
#guard run stored [Op.setInterlace true, Op.setInterlace false, Op.feedAll] interlaced == plain
#guard run stored [Op.feed 41, Op.setInterlace true, Op.feedAll] interlaced == plain
#guard run stored [Op.feed 40, Op.setInterlace true, Op.feedAll] interlaced != plain
#guard run stored [Op.setInterlace true, Op.feedAll] base == done

/- The trace: a row of no bytes, a message with its length, a finish with a palette and tRNS. -/
#guard encodeTrace [] == ByteArray.empty
#guard encodeTrace [Event.row 1 2 (some #[])] == ⟨#[2, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0]⟩
#guard encodeTrace [Event.row 256 0 (some #[9])] == ⟨#[2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 9]⟩
#guard encodeTrace [Event.warning ""] == ⟨#[4, 0, 0]⟩
#guard encodeTrace [Event.warning (String.ofList (List.replicate 300 'a'))] ==
  ⟨#[4, 1, 44] ++ Array.replicate 300 97⟩
#guard encodeTrace [Event.info 0x01020304 0x0A0B0C0D 16 6 1] ==
  ⟨#[1, 1, 2, 3, 4, 10, 11, 12, 13, 16, 6, 1]⟩
#guard encodeTrace [Event.finish #[(1, 2, 3), (255, 0, 9)] none] ==
  ⟨#[3, 0, 0, 0, 2, 1, 2, 3, 255, 0, 9, 0]⟩
#guard encodeTrace [Event.finish #[] (some #[])] == ⟨#[3, 0, 0, 0, 0, 1, 0, 0, 0, 0]⟩
#guard (encodeTrace (run stored [Op.feedAll] base)).size == 44

/- The normalisation drops the warnings that name a chunk of the PLAN's list, exactly: the name and
`: ` at the start of the text. -/
#guard filterWarnings [Event.warning "zTXt: bad", Event.warning "sPLT: x", Event.warning "tIME: y",
    Event.warning "cICP: z", Event.warning "mDCV: z", Event.warning "cLLI: z"] == []
#guard filterWarnings [Event.warning "tEXt:", Event.warning "tEXt : x", Event.warning "text: x",
    Event.warning "in tEXt: x", Event.warning "acTL: x", Event.warning "bKGD: x",
    Event.warning "IDAT: x", Event.warning "IEND: x", Event.warning ""] ==
  [Event.warning "tEXt:", Event.warning "tEXt : x", Event.warning "text: x",
    Event.warning "in tEXt: x", Event.warning "acTL: x", Event.warning "bKGD: x",
    Event.warning "IDAT: x", Event.warning "IEND: x", Event.warning ""]
#guard filterWarnings [Event.error "gAMA: x", Event.info 1 1 8 0 0] ==
  [Event.error "gAMA: x", Event.info 1 1 8 0 0]

end Png.Test.OracleVm
