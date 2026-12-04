import Png.Oracle.Chunk

/-! Unit tests of `Png.Oracle.Chunk`: zlib's `crc32`, `png_get_uint_32` and `png_get_uint_31`
(`pngrutil.c:40-72`), `png_sig_cmp`'s clamping (`png.c:79-97`), `check_chunk_name`
(`pngrutil.c:152-177`), `png_read_chunk_header` (`pngrutil.c:182-222`) and the CRC flags of
`png_calculate_crc` (`png.c:151-200`), `png_crc_error` and `png_crc_finish_critical`
(`pngrutil.c:238-357`). The expected CRCs are Python's `zlib.crc32`. -/

namespace Png.Test.OracleChunk

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk

/-- A new read struct with the CRC flags `critical` and `ancillary` (`png_set_crc_action`). -/
def fresh (critical ancillary : UInt32 := 0) : PngStruct stored :=
  PngStruct.init stored { crcCritical := critical, crcAncillary := ancillary }

/-- The error message of an outcome, `none` if there was none. -/
def msg {α : Type} (r : Except Failure α × PngStruct stored) : Option String :=
  match r.1 with
  | .error f => some f.msg
  | .ok _ => none

/-- A whole chunk read: the header, `crcRead` of `read` bytes, then `crcFinishCritical` of the
rest, on a read struct `s` given `bytes`. -/
def chunk (bytes : List UInt8) (read : UInt32 := 0) (asAncillary : Bool := false)
    (s : PngStruct stored := fresh) : Except Failure Bool × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      let _ ← crcRead read
      crcFinishCritical (n - read) asAncillary) s

/-- The bytes of a string. -/
def str (s : String) : List UInt8 := s.toUTF8.toList

/-- A chunk with this type and data, and the CRC `crc` (right or not). -/
def mk (type : String) (data : List UInt8) (crc : UInt32) : List UInt8 :=
  let be (v : UInt32) : List UInt8 := [(v >>> 24).toUInt8, (v >>> 16).toUInt8,
    (v >>> 8).toUInt8, v.toUInt8]
  be data.length.toUInt32 ++ str type ++ data ++ be crc

/- zlib's `crc32`: the table (`png-3.md §D`) and known CRCs of chunk types. -/
#guard crcTable[1] == 0x77073096 && crcTable[255] == 0x2D02EF8D
#guard crc32 0 "IEND".toUTF8 == 0xAE426082
#guard crc32 (crc32 0 "tEXt".toUTF8) ⟨#[107, 0, 118]⟩ == 0xCB04F390
#guard crc32 0 ⟨#[0]⟩ == 0xD202EF8D

/- `png_get_uint_32` is big-endian; `png_get_uint_31` errors above `2^31 - 1`, with no chunk
name in the message. -/
#guard getUint32 ⟨#[0xFF, 0xFE, 0xFD, 0xFC]⟩ 0 == 0xFFFEFDFC
#guard (run (getUint31 ⟨#[0x7F, 0xFF, 0xFF, 0xFF]⟩ 0) fresh).1.toOption == some 0x7FFFFFFF
#guard msg (run (getUint31 ⟨#[0x80, 0, 0, 0]⟩ 0) fresh) ==
  some "PNG unsigned integer out of range"
#guard (run (getUint31 ⟨#[0xFF, 0, 0, 0]⟩ 0) fresh).2.events ==
  #[Event.error "PNG unsigned integer out of range"]

/- `png_sig_cmp`: `num_to_check` is clamped to 8 and to the end of the signature, bytes before
`start` are not compared, and the sign is that of the first difference. -/
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 0 100 == 0
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 4 8 == 0
#guard sigCmp ⟨#[0, 0, 0, 0, 13, 10, 26, 10]⟩ 4 4 == 0
#guard sigCmp ⟨#[137, 80, 78, 88, 13, 10, 26, 10]⟩ 0 3 == 0
#guard sigCmp ⟨#[137, 80, 78, 88, 13, 10, 26, 10]⟩ 0 4 > 0
#guard sigCmp ⟨#[137, 80, 78, 70, 13, 10, 26, 10]⟩ 0 4 < 0
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 7 1 == 0
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 100 8 == -1

/- `check_chunk_name`: letters only (`@` and `[` are just outside), the third upper case. -/
#guard checkChunkName 0x49444154 && checkChunkName 0x69644174 && checkChunkName 0x5A5A5A7A
#guard !checkChunkName 0x69646174 && !checkChunkName 0x49444140 && !checkChunkName 0x5B444154
#guard !checkChunkName 0xC9444154 && !checkChunkName 0x49443154 && !checkChunkName 0x4944417B

/- `png_read_chunk_header` reads across the saved and the current buffer. -/
#guard (run (do
    restoreBuffer ⟨#[0, 0, 0, 13]⟩
    saveBuffer
    restoreBuffer ⟨#[73, 72, 68, 82]⟩
    readChunkHeader) fresh).1.toOption == some 13

/- A bad length errors before `chunk_name` is stored, so the message names no chunk. -/
#guard (run (do restoreBuffer ⟨#[0x80, 0, 0, 0, 73, 72, 68, 82]⟩; readChunkHeader)
  fresh).2.chunkName == 0

/- A good chunk: `false`, and every byte read. -/
#guard (chunk (mk "IEND" [] 0xAE426082)).1.toOption == some false
#guard (chunk (mk "IEND" [] 0xAE426082)).2.bufferSize == 0

/- Data over `PNG_INFLATE_BUF_SIZE` is skipped in pieces, all through the CRC. -/
#guard (chunk (mk "teSt" (List.replicate 3000 0) 0xBBC018D1)).1.toOption == some false
#guard (chunk (mk "teSt" (List.replicate 3000 0) 0xBBC018D1) 1000).1.toOption == some false
#guard (chunk (mk "teSt" (List.replicate 3000 0) 0xBBC018D1)).2.bufferSize == 0
#guard (chunk (mk "teSt" (List.replicate 3000 0) 0)).2.events == #[Event.warning "teSt: CRC error"]

/- A bad CRC on a critical chunk: an error by default, a warning with `PNG_FLAG_CRC_CRITICAL_USE`,
nothing with `PNG_FLAG_CRC_CRITICAL_IGNORE` (no CRC is computed: `crc` stays at 0). -/
#guard msg (chunk (mk "IEND" [] 0)) == some "IEND: CRC error"
#guard (chunk (mk "IEND" [] 0) (s := fresh Flag.crcCriticalUse)).1.toOption == some true
#guard (chunk (mk "IEND" [] 0) (s := fresh Flag.crcCriticalUse)).2.events ==
  #[Event.warning "IEND: CRC error"]
#guard (chunk (mk "IEND" [] 0) (s := fresh Flag.crcCriticalIgnore)).1.toOption == some false
#guard (chunk (mk "IEND" [] 0) (s := fresh Flag.crcCriticalIgnore)).2.events == #[]
#guard (chunk (mk "IEND" [] 0) (s := fresh Flag.crcCriticalIgnore)).2.crc == 0

/- A bad CRC on an ancillary chunk: a warning by default, an error with
`PNG_FLAG_CRC_ANCILLARY_NOWARN` alone, nothing with `USE` and `NOWARN` (no CRC computed). -/
#guard (chunk (mk "tEXt" [107, 0, 118] 0) 3).2.events == #[Event.warning "tEXt: CRC error"]
#guard msg (chunk (mk "tEXt" [107, 0, 118] 0) 3 (s := fresh 0 Flag.crcAncillaryNowarn)) ==
  some "tEXt: CRC error"
#guard (chunk (mk "tEXt" [107, 0, 118] 0) 3 (s := fresh 0 Flag.crcAncillaryUse)).2.events ==
  #[Event.warning "tEXt: CRC error"]
#guard (chunk (mk "tEXt" [107, 0, 118] 0) 3
  (s := fresh 0 Flag.crcAncillaryMask)).1.toOption == some false
#guard (chunk (mk "tEXt" [107, 0, 118] 0) 3 (s := fresh 0 Flag.crcAncillaryMask)).2.crc == 0
#guard (chunk (mk "tEXt" [107, 0, 118] 0xCB04F390) 3).2.crc == 0xCB04F390

/- A critical chunk handled as ancillary (as `png_handle_PLTE` and `png_handle_IEND` ask): a bad
CRC is a warning; with `PNG_FLAG_CRC_ANCILLARY_USE` and `NOWARN` its CRC is not compared (though
it was computed); with `PNG_FLAG_CRC_CRITICAL_IGNORE` it is handled as critical again, with no
CRC. -/
#guard (chunk (mk "IEND" [] 0) (asAncillary := true)).2.events ==
  #[Event.warning "IEND: CRC error"]
#guard (chunk (mk "IEND" [] 0) (asAncillary := true)).1.toOption == some true
#guard (chunk (mk "IEND" [] 0) (asAncillary := true)
  (s := fresh 0 Flag.crcAncillaryMask)).1.toOption == some false
#guard (chunk (mk "IEND" [] 0) (asAncillary := true)
  (s := fresh 0 Flag.crcAncillaryMask)).2.crc == 0xAE426082
#guard (chunk (mk "IEND" [] 1) (asAncillary := true)
  (s := fresh Flag.crcCriticalIgnore Flag.crcAncillaryNowarn)).1.toOption == some false

end Png.Test.OracleChunk
