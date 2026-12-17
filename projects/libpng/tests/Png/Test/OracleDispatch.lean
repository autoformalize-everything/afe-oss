import Png.Oracle.Dispatch

/-! Unit tests of `Png.Oracle.Dispatch`: the table `read_chunks` (`pngrutil.c:2995-3092`),
`png_chunk_index_from_name` (`pngrutil.c:3095-3113`), `png_handle_chunk` (`pngrutil.c:3115-3226`),
`png_handle_IEND` (`pngrutil.c:1091-1105`) and `png_handle_unknown` (`pngrutil.c:2769-2969`). -/

namespace Png.Test.OracleDispatch

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.PlteTrns
open Png.Oracle.Dispatch

/-- A new read struct. -/
def start : PngStruct stored := PngStruct.init stored {}

/-- The four bytes of a big-endian integer. -/
def be32 (n : UInt32) : List UInt8 :=
  [(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

/-- A chunk of this type with this data and its right CRC. -/
def chunk (name : String) (data : List UInt8) : List UInt8 :=
  let typ := name.toUTF8.toList
  be32 data.length.toUInt32 ++ typ ++ data ++ be32 (crc32 0 ⟨(typ ++ data).toArray⟩)

/-- The chunk with its CRC wrong. -/
def badCrc (name : String) (data : List UInt8) : List UInt8 :=
  (chunk name data).dropLast ++ [0]

/-- The first chunk of a file: the header of a 1 by 1 image of this bit depth and colour type. -/
def ihdr (bd ct : UInt8) : List UInt8 :=
  chunk "IHDR" (be32 1 ++ be32 1 ++ [bd, ct, 0, 0, 0])

/-- An IHDR of a grey 8-bit image. -/
def gray8 := ihdr 8 0

/-- `n` bytes. -/
def bytes (n : Nat) : List UInt8 := List.replicate n 7

/-- Each of `n` chunks is read with `readChunkHeader` and given to `handleChunk`, from the
state `s`. -/
def goFrom (s : PngStruct stored) (n : Nat) (input : List UInt8) :
    Except Failure (List HandleResult) × PngStruct stored :=
  run (do
      restoreBuffer ⟨input.toArray⟩
      let mut rs := []
      for _ in [0:n] do
        let len ← readChunkHeader
        rs := rs ++ [← handleChunk len]
      pure rs) s

/-- `goFrom` on a new read struct. -/
def go (n : Nat) (input : List UInt8) := goFrom start n input

/-- The results of `go`, if it did not end in an error. -/
def results (n : Nat) (input : List UInt8) : Option (List HandleResult) :=
  (go n input).1.toOption

/-- The events of `go`. -/
def events (n : Nat) (input : List UInt8) : Array Event := (go n input).2.events

/-- The state after the image data (`pngpread.c:226-238`). -/
def afterIdat : PngStruct stored :=
  { start with mode := start.mode ||| Mode.haveIdat ||| Mode.afterIdat }

/-- The state of a chunk between the image data chunks and the end: `PNG_HAVE_IDAT` only. -/
def haveIdat : PngStruct stored :=
  { start with mode := start.mode ||| Mode.haveIdat }

/-! ## The table -/

-- 28 known chunks, each name once, and the indexes that `PlteTrns` uses (`pngpriv.h:965-990`).
#guard chunkTable.size == 28
#guard chunkTable.all fun (n, _) => (chunkTable.filter (·.1 == n)).size == 1
#guard chunkIndexFromName Name.IHDR == some 0
#guard chunkIndexFromName Name.PLTE == some 1
#guard chunkIndexFromName Name.IDAT == some 2
#guard chunkIndexFromName Name.IEND == some 3
#guard chunkIndexFromName Name.tRNS == some indexTRNS
#guard chunkIndexFromName (pngU32 98 75 71 68) == some indexBKGD
#guard chunkIndexFromName (pngU32 122 84 88 116) == some 27
#guard chunkIndexFromName (pngU32 116 101 83 116) == none
#guard chunkIndexFromName 0 == none

-- The chunk names are four letters, and the ones with the ancillary bit clear are the critical
-- chunks: IHDR, PLTE, IDAT, IEND.
#guard chunkTable.all fun (n, _) => checkChunkName n
#guard (chunkTable.filter fun (n, _) => !chunkAncillary n).map (·.1) ==
  #[Name.IHDR, Name.PLTE, Name.IDAT, Name.IEND]

-- The chunks without a handler in this build: IDAT and the APNG chunks.
#guard (chunkTable.filter fun (_, i) => !i.supported).map (·.1) ==
  #[Name.IDAT, pngU32 97 99 84 76, pngU32 102 99 84 76, pngU32 102 100 65 84]
#guard (chunkInfo Name.IDAT).map (·.supported) == some false
#guard (chunkInfo (pngU32 97 99 84 76)).map (·.supported) == some false

-- Some entries as the `CD...` macros have them.
#guard chunkInfo Name.IHDR ==
  some { supported := true, maxLength := 13, minLength := 13, posBefore := Mode.haveIhdr,
         posAfter := 0, multiple := false }
#guard chunkInfo Name.PLTE ==
  some { supported := true, maxLength := noCheck, minLength := 0, posBefore := 0,
         posAfter := Mode.haveIhdr, multiple := true }
#guard chunkInfo Name.IEND ==
  some { supported := true, maxLength := noCheck, minLength := 0, posBefore := 0,
         posAfter := Mode.afterIdat, multiple := false }
#guard (chunkInfo (pngU32 104 73 83 84)).map (·.posAfter) == some Mode.havePlte
#guard (chunkInfo (pngU32 99 72 82 77)).map (fun i => (i.maxLength, i.minLength, i.posBefore)) ==
  some (32, 32, Mode.havePlte ||| Mode.haveIdat)
#guard (chunkInfo (pngU32 105 67 67 80)).map (fun i => (i.maxLength, i.minLength)) ==
  some (noCheck, 14)
#guard (chunkInfo (pngU32 101 88 73 102)).map (fun i => (i.maxLength, i.minLength)) ==
  some (limit, 4)
#guard (chunkInfo (pngU32 116 73 77 69)).map (fun i => (i.maxLength, i.minLength, i.posBefore)) ==
  some (7, 7, 0)
#guard (chunkInfo (pngU32 115 66 73 84)).map (fun i => (i.maxLength, i.minLength)) == some (4, 1)
#guard (chunkInfo (pngU32 102 99 84 76)).map (fun i => (i.maxLength, i.minLength)) == some (25, 26)
#guard (chunkInfo (pngU32 116 101 83 116)).isNone

-- `png_chunk_max` is the memory limit of the struct (8,000,000 by default).
#guard chunkMax start == 8000000

/-! ## Known ancillary chunks: skipped, seen -/

#guard results 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 1]) == some [.ok, .ok]
#guard events 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 1]) == #[]
-- The chunk is marked as seen by its index (gAMA is 12), and nothing else is.
#guard (go 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 1])).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex 12
#guard (go 2 (gray8 ++ chunk "tEXt" [107, 0, 118])).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex 24
-- A content that libpng's handler would refuse (`invalid`, `pngrutil.c:1125`) is not looked at.
#guard events 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 0]) == #[]
-- The data is read with the CRC: after the chunk nothing is left of the input.
#guard (go 2 (gray8 ++ chunk "pHYs" (bytes 9))).2.bufferSize == 0
-- A bad CRC of an ancillary chunk is a warning, the result is `error` and the chunk is not seen.
#guard results 2 (gray8 ++ badCrc "gAMA" [0, 0, 0, 1]) == some [.ok, .error]
#guard events 2 (gray8 ++ badCrc "gAMA" [0, 0, 0, 1]) == #[Event.warning "gAMA: CRC error"]
#guard (go 2 (gray8 ++ badCrc "gAMA" [0, 0, 0, 1])).2.chunks == chunkFlagFromIndex 0
-- ... so a second, good gAMA is not a duplicate.
#guard results 3 (gray8 ++ badCrc "gAMA" [0, 0, 0, 1] ++ chunk "gAMA" [0, 0, 0, 1]) ==
  some [.ok, .error, .ok]
-- With the CRC of ancillary chunks ignored (`png_set_crc_action`), it is no error.
#guard (goFrom (PngStruct.init stored
      { crcAncillary := Flag.crcAncillaryUse ||| Flag.crcAncillaryNowarn })
    2 (gray8 ++ badCrc "gAMA" [0, 0, 0, 1])).1.toOption == some [.ok, .ok]

/-! ## The checks, in order -/

-- A chunk before IHDR (`pngrutil.c:3142-3144`): an error, critical or not; the data is not read.
#guard events 1 (chunk "tEXt" [107, 0, 118]) == #[Event.error "tEXt: missing IHDR"]
#guard events 1 (chunk "PLTE" (bytes 3)) == #[Event.error "PLTE: missing IHDR"]
#guard (go 1 (chunk "tEXt" [107, 0, 118])).1.toOption.isNone
#guard (go 1 (chunk "tEXt" [107, 0, 118])).2.bufferSize == 15 - 8
-- ... but an unknown chunk is not checked for it (`pngrutil.c:3132-3137`).
#guard results 1 (chunk "teSt" [1, 2]) == some [.discarded]
#guard events 1 (chunk "teSt" [1, 2]) == #[]

-- Out of place: IHDR twice (critical, an error); gAMA after PLTE or IDAT (`hCOL`), a benign error.
#guard events 2 (gray8 ++ gray8) == #[Event.error "IHDR: out of place"]
#guard (go 2 (gray8 ++ gray8)).1.toOption.isNone
#guard events 2 (ihdr 8 3 ++ chunk "gAMA" [0, 0, 0, 1]) == #[]
#guard (goFrom { start with mode := start.mode ||| Mode.havePlte } 2
    (gray8 ++ chunk "gAMA" [0, 0, 0, 1])).2.events == #[Event.warning "gAMA: out of place"]
#guard (goFrom haveIdat 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 1])).2.events ==
  #[Event.warning "gAMA: out of place"]
#guard (goFrom haveIdat 2 (gray8 ++ chunk "gAMA" [0, 0, 0, 1])).1.toOption ==
  some [.ok, .error]
-- tIME may come after the image data has begun; tRNS and pHYs must precede it (`hIDAT`).
#guard (goFrom haveIdat 2 (gray8 ++ chunk "tIME" (bytes 7))).2.events == #[]
#guard (go 2 (gray8 ++ chunk "tRNS" [0, 1])).2.events == #[]
#guard (goFrom haveIdat 2 (gray8 ++ chunk "pHYs" (bytes 9))).2.events ==
  #[Event.warning "pHYs: out of place"]
#guard (goFrom haveIdat 2 (gray8 ++ chunk "tRNS" [0, 1])).2.events ==
  #[Event.warning "tRNS: out of place"]
-- IEND without the image data is out of place and an error, with the data (`pngrutil.c:3209-3210`).
#guard events 2 (gray8 ++ chunk "IEND" []) == #[Event.error "IEND: out of place"]
#guard events 2 (gray8 ++ chunk "IEND" [1]) == #[Event.error "IEND: out of place"]
-- hIST needs a PLTE before it (`PNG_HAVE_PLTE`) and no IDAT.
#guard (go 2 (gray8 ++ chunk "hIST" [])).2.events == #[Event.warning "hIST: out of place"]
#guard (goFrom { start with mode := start.mode ||| Mode.havePlte } 2
    (gray8 ++ chunk "hIST" [])).2.events == #[]
-- A critical chunk out of place after the image data: a PLTE after IDAT is the handler's own.
#guard (goFrom afterIdat 2 (gray8 ++ chunk "PLTE" (bytes 3))).2.events ==
  #[Event.warning "PLTE: out of place"]

-- Duplicates: each of gAMA, tIME, an unknown name is allowed or not as the table says.
#guard events 3 (gray8 ++ chunk "gAMA" [0, 0, 0, 1] ++ chunk "gAMA" [0, 0, 0, 1]) ==
  #[Event.warning "gAMA: duplicate"]
#guard results 3 (gray8 ++ chunk "gAMA" [0, 0, 0, 1] ++ chunk "gAMA" [0, 0, 0, 1]) ==
  some [.ok, .ok, .error]
-- ... the duplicate's data is skipped with the CRC, so the next chunk is read.
#guard results 4
    (gray8 ++ chunk "tIME" (bytes 7) ++ chunk "tIME" (bytes 7) ++ chunk "tEXt" [1, 0]) ==
  some [.ok, .ok, .error, .ok]
#guard events 3 (gray8 ++ chunk "tEXt" [107, 0, 118] ++ chunk "tEXt" [107, 0, 118]) == #[]
#guard events 3 (gray8 ++ chunk "teSt" [1] ++ chunk "teSt" [1]) == #[]
-- A duplicate with a bad CRC: the skipping reports the CRC (a warning) before the duplicate.
#guard events 3 (gray8 ++ chunk "tIME" (bytes 7) ++ badCrc "tIME" (bytes 7)) ==
  #[Event.warning "tIME: CRC error", Event.warning "tIME: duplicate"]

-- Too short (`min_length`): the data is skipped.
#guard events 2 (gray8 ++ chunk "gAMA" [0, 0, 1]) == #[Event.warning "gAMA: too short"]
#guard events 2 (gray8 ++ chunk "tEXt" [1]) == #[Event.warning "tEXt: too short"]
#guard events 2 (gray8 ++ chunk "iCCP" (bytes 13)) == #[Event.warning "iCCP: too short"]
#guard events 2 (gray8 ++ chunk "iCCP" (bytes 14)) == #[]
#guard events 2 (gray8 ++ chunk "sBIT" []) == #[Event.warning "sBIT: too short"]
#guard events 2 (gray8 ++ chunk "sBIT" [1]) == #[]
-- IHDR is checked by the table too: 12 bytes is too short, 14 too long (a critical chunk, error).
#guard events 1 (chunk "IHDR" (bytes 12)) == #[Event.error "IHDR: too short"]
#guard events 1 (chunk "IHDR" (bytes 14)) == #[Event.error "IHDR: too long"]

-- Too long (`max_length`): 33 bytes of cHRM, 257 of tRNS, 10 of pHYs.
#guard events 2 (gray8 ++ chunk "cHRM" (bytes 33)) == #[Event.warning "cHRM: too long"]
#guard events 2 (gray8 ++ chunk "pHYs" (bytes 10)) == #[Event.warning "pHYs: too long"]
#guard events 2 (gray8 ++ chunk "tRNS" (bytes 257)) == #[Event.warning "tRNS: too long"]
#guard (go 2 (gray8 ++ chunk "tRNS" (bytes 257))).1.toOption == some [.ok, .error]
#guard events 2 (gray8 ++ chunk "hIST" (bytes 1025)) ==
  #[Event.warning "hIST: out of place"] -- no PLTE: the position is checked first
#guard (goFrom { start with mode := start.mode ||| Mode.havePlte } 2
    (gray8 ++ chunk "hIST" (bytes 1025))).2.events == #[Event.warning "hIST: too long"]
-- The check order: a chunk both out of place and a duplicate is out of place; a duplicate that is
-- too short is a duplicate.
#guard (goFrom { haveIdat with chunks := chunkFlagFromIndex 12 } 2
    (gray8 ++ chunk "gAMA" [1])).2.events == #[Event.warning "gAMA: out of place"]
#guard (goFrom { start with chunks := chunkFlagFromIndex 12 } 2
    (gray8 ++ chunk "gAMA" [1])).2.events == #[Event.warning "gAMA: duplicate"]

-- `Limit`: no longer than `png_chunk_max` (`user_chunk_malloc_max`).
#guard events 2 (gray8 ++ chunk "eXIf" (bytes 8)) == #[]
#guard (goFrom (PngStruct.init stored { chunkMallocMax := 8 }) 2
    (gray8 ++ chunk "eXIf" (bytes 8))).2.events == #[]
#guard (goFrom (PngStruct.init stored { chunkMallocMax := 7 }) 2
    (gray8 ++ chunk "eXIf" (bytes 8))).2.events ==
  #[Event.warning "eXIf: length exceeds libpng limit"]
#guard (goFrom (PngStruct.init stored { chunkMallocMax := 7 }) 2
    (gray8 ++ chunk "eXIf" (bytes 8))).1.toOption == some [.ok, .error]
#guard (goFrom (PngStruct.init stored { chunkMallocMax := 20 }) 2
    (gray8 ++ chunk "zTXt" (bytes 21))).2.events ==
  #[Event.warning "zTXt: length exceeds libpng limit"]
-- `NoCheck` has no limit: a tEXt chunk over the memory limit is handled.
#guard (goFrom (PngStruct.init stored { chunkMallocMax := 7 }) 2
    (gray8 ++ chunk "tEXt" (bytes 8))).2.events == #[]

-- With benign errors off (`png_set_benign_errors(0)`), an ancillary chunk's message is an error.
#guard (goFrom (PngStruct.init stored { benignErrors := some false }) 3
    (gray8 ++ chunk "gAMA" [1])).2.events == #[Event.error "gAMA: too short"]
#guard (goFrom (PngStruct.init stored { benignErrors := some false }) 3
    (gray8 ++ chunk "gAMA" [1])).1.toOption.isNone

/-! ## The handlers called -/

-- IHDR is handled by `handleIHDR`, PLTE by `handlePLTE`, tRNS and bKGD by their handlers.
#guard (go 1 gray8).2.width == 1
#guard (go 1 gray8).2.mode &&& Mode.haveIhdr != 0
#guard (go 2 (ihdr 8 3 ++ chunk "PLTE" (bytes 3))).2.numPalette == 1
#guard (go 2 (ihdr 8 3 ++ chunk "PLTE" (bytes 3))).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex 1
#guard (go 3 (ihdr 8 3 ++ chunk "PLTE" (bytes 3) ++ chunk "tRNS" [9])).2.numTrans == 1
#guard (go 3 (ihdr 8 3 ++ chunk "PLTE" (bytes 3) ++ chunk "tRNS" [9])).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex 1 ||| chunkFlagFromIndex indexTRNS
#guard (go 2 (gray8 ++ chunk "tRNS" [0, 5])).2.numTrans == 1
#guard (go 2 (gray8 ++ chunk "bKGD" [0, 5])).2.events == #[]
#guard (go 2 (gray8 ++ chunk "bKGD" [0, 5])).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex indexBKGD
-- A handler's own error is not counted as seen, and the table is not asked again (tRNS twice
-- is a duplicate only if the first was good).
#guard events 3 (gray8 ++ chunk "tRNS" [0, 5] ++ chunk "tRNS" [0, 5]) ==
  #[Event.warning "tRNS: duplicate"]
#guard events 3 (gray8 ++ chunk "tRNS" [0, 5, 5] ++ chunk "tRNS" [0, 5]) ==
  #[Event.warning "tRNS: invalid"]
#guard results 3 (gray8 ++ chunk "tRNS" [0, 5, 5] ++ chunk "tRNS" [0, 5]) ==
  some [.ok, .error, .ok]
-- PLTE has no table limit: the handler says `invalid`; a critical error for a palette image.
#guard (go 2 (ihdr 8 3 ++ chunk "PLTE" (bytes 4))).2.events == #[Event.error "PLTE: invalid"]
#guard results 2 (gray8 ++ chunk "PLTE" (bytes 3)) == some [.ok, .error]
-- IDAT has no handler here (`png_push_read_chunk` handles it): `handleChunk` takes it for unknown,
-- critical.
#guard events 2 (gray8 ++ chunk "IDAT" [1]) == #[Event.error "IDAT: unhandled critical chunk"]

/-! ## `png_handle_IEND` -/

#guard results 2 (gray8 ++ chunk "IEND" []) |>.isNone
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" [])).1.toOption == some [.ok, .ok]
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" [])).2.mode &&& Mode.haveIend != 0
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" [])).2.chunks ==
  chunkFlagFromIndex 0 ||| chunkFlagFromIndex 3
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" [])).2.events == #[]
-- Data in IEND is `invalid`, a warning, and skipped (`pngrutil.c:1098-1101`).
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" (bytes 5))).2.events ==
  #[Event.warning "IEND: invalid"]
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" (bytes 5))).1.toOption == some [.ok, .ok]
#guard (goFrom afterIdat 2 (gray8 ++ chunk "IEND" (bytes 5))).2.bufferSize == 0
-- A bad CRC is a warning (handled as ancillary), and the result is still `ok`.
#guard (goFrom afterIdat 2 (gray8 ++ badCrc "IEND" [])).2.events ==
  #[Event.warning "IEND: CRC error"]
#guard (goFrom afterIdat 2 (gray8 ++ badCrc "IEND" [])).1.toOption == some [.ok, .ok]
-- ... unless the CRC of critical chunks is ignored: then there is nothing to report.
#guard (goFrom { PngStruct.init stored { crcCritical := Flag.crcCriticalIgnore } with
      mode := Mode.isReadStruct ||| Mode.haveIdat ||| Mode.afterIdat } 2
    (gray8 ++ badCrc "IEND" [])).2.events == #[]
-- With benign errors off, data in IEND is an error.
#guard (goFrom { PngStruct.init stored { benignErrors := some false } with
      mode := Mode.isReadStruct ||| Mode.haveIdat ||| Mode.afterIdat } 2
    (gray8 ++ chunk "IEND" (bytes 5))).2.events == #[Event.error "IEND: invalid"]

/-! ## `png_handle_unknown` -/

-- An unknown ancillary chunk is skipped, with its CRC, and not marked as seen.
#guard results 2 (gray8 ++ chunk "teSt" [1, 2]) == some [.ok, .discarded]
#guard events 2 (gray8 ++ chunk "teSt" [1, 2]) == #[]
#guard (go 2 (gray8 ++ chunk "teSt" [1, 2])).2.chunks == chunkFlagFromIndex 0
#guard (go 2 (gray8 ++ chunk "teSt" [1, 2])).2.bufferSize == 0
-- An unknown critical chunk is an error, after its data was skipped.
#guard events 2 (gray8 ++ chunk "ABCD" []) == #[Event.error "ABCD: unhandled critical chunk"]
#guard (go 2 (gray8 ++ chunk "ABCD" (bytes 3))).2.bufferSize == 0
#guard (go 2 (gray8 ++ chunk "ABCD" [])).1.toOption.isNone
-- A bad CRC of an unknown ancillary chunk is a warning only; of a critical one a warning first
-- when the CRC of critical chunks is used, else an error and nothing more.
#guard events 2 (gray8 ++ badCrc "teSt" [1]) == #[Event.warning "teSt: CRC error"]
#guard results 2 (gray8 ++ badCrc "teSt" [1]) == some [.ok, .discarded]
#guard events 2 (gray8 ++ badCrc "ABCD" []) == #[Event.error "ABCD: CRC error"]
-- The APNG chunks have no handler: unknown, ancillary, skipped, not seen even though known.
#guard results 2 (gray8 ++ chunk "acTL" (bytes 8)) == some [.ok, .discarded]
#guard results 3 (gray8 ++ chunk "acTL" (bytes 3) ++ chunk "acTL" (bytes 100)) ==
  some [.ok, .discarded, .discarded]
#guard (go 2 (gray8 ++ chunk "fdAT" (bytes 8))).2.chunks == chunkFlagFromIndex 0
#guard events 2 (gray8 ++ chunk "fcTL" (bytes 8)) == #[]
-- `handleSkipped`'s result: `ok` with a good CRC, `error` with a bad one.
#guard (go 2 (gray8 ++ chunk "tEXt" [1, 2])).1.toOption == some [.ok, .ok]
#guard (go 2 (gray8 ++ badCrc "tEXt" [1, 2])).1.toOption == some [.ok, .error]

end Png.Test.OracleDispatch
