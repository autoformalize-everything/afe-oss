import Png.Oracle.Idat
import Png.Oracle.Ihdr

/-! Unit tests of `Png.Oracle.Idat`: `png_process_IDAT_data` (`pngpread.c:496-606`) and
`png_push_read_IDAT` (`pngpread.c:403-494`) on a 2 by 2 grey 8-bit image whose zlib stream is made
of stored blocks. The CRCs are computed with `crc32`, which `Png.Test.OracleChunk` checks against
Python's `zlib.crc32`. -/

namespace Png.Test.OracleIdat

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.Rows
open Png.Oracle.Idat

/-- The IHDR chunk of a 2 by 2 grey 8-bit image, with its CRC. -/
def ihdr22 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]

/-- The zlib stream of the rows `[16, 32]` and `[48, 64]` (filter byte 0 each). -/
def z : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]

/-- The same, with a wrong Adler-32. -/
def zBad : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 18, 52, 86, 120]

/-- The state after an IHDR chunk and `png_start_read_image`; `cfg` is the application's setup. -/
def readyWith (cfg : Config := {}) : PngStruct stored :=
  (run (do
      restoreBuffer ⟨ihdr22.toArray⟩
      let n ← readChunkHeader
      let _ ← handleIHDR n
      startReadImage) (PngStruct.init stored cfg)).2

/-- `readyWith` as `png_push_read_IDAT` finds it: chunk mode has handed over to IDAT mode. -/
def ready (cfg : Config := {}) : PngStruct stored :=
  { readyWith cfg with processMode := ProcessMode.idat, chunkName := Name.IDAT }

/-- The big-endian bytes of `v`. -/
def be (v : UInt32) : List UInt8 :=
  [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

/-- A chunk of this type and data, with its CRC and (if `crcOk` is false) a wrong one. -/
def mk (type : List UInt8) (data : List UInt8) (crcOk : Bool := true) : List UInt8 :=
  let crc := crc32 0 ⟨(type ++ data).toArray⟩
  be data.length.toUInt32 ++ type ++ data ++ be (if crcOk then crc else crc + 1)

/-- The type `IDAT`. -/
def idat : List UInt8 := [73, 68, 65, 84]

/-- The type `IEND`. -/
def iend : List UInt8 := [73, 69, 78, 68]

/-- The outcome of `m` on `s`: the error message if there was one, the state afterwards. -/
def go (m : M stored Unit) (s : PngStruct stored) : Option String × PngStruct stored :=
  let r := run m s
  (match r.1 with | .error f => some f.msg | .ok _ => none, r.2)

/-- One `png_process_data` call as the loop of `libpng/oracle/push` would make it for IDAT data:
the bytes become the current buffer and `png_push_read_IDAT` runs. -/
def call (bytes : List UInt8) : M stored Unit := do
  restoreBuffer ⟨bytes.toArray⟩
  pushReadIDAT

/-- The row callback's event for the first row. -/
def row0 : Event := Event.row 0 0 (some #[16, 32])
/-- The row callback's event for the second row. -/
def row1 : Event := Event.row 1 0 (some #[48, 64])

/- A whole IDAT chunk in one call: both rows, then the end of the chunk (`pngpread.c:486-493`):
no chunk header, `PNG_AFTER_IDAT`, no owner of the zstream, nothing left. -/
#guard (go (call (mk idat z)) (ready)).1 == none
#guard (go (call (mk idat z)) (ready)).2.events == #[row0, row1]
#guard (go (call (mk idat z)) (ready)).2.mode &&& Mode.haveChunkHeader == 0
#guard (go (call (mk idat z)) (ready)).2.mode &&& Mode.afterIdat != 0
#guard (go (call (mk idat z)) (ready)).2.zowner == 0
#guard (go (call (mk idat z)) (ready)).2.bufferSize == 0
#guard (go (call (mk idat z)) (ready)).2.idatSize == 0
#guard (go (call (mk idat z)) (ready)).2.flags &&& Flag.zstreamEnded != 0
#guard (go (call (mk idat z)) (ready)).2.pushLength == 17

/- A wrong CRC at the end of the chunk: `png_crc_finish` (`pngpread.c:489`) is an error for a
critical chunk (`pngrutil.c:311-357`), after the rows. -/
#guard (go (call (mk idat z false)) (ready)).1 == some "IDAT: CRC error"
#guard (go (call (mk idat z false)) (ready)).2.events ==
  #[row0, row1, Event.error "IDAT: CRC error"]

/- The data in two chunks: the second chunk's header is read afresh after the first chunk's end. -/
#guard (go (do call (mk idat (z.take 9)); call (mk idat (z.drop 9))) (ready)).1 == none
#guard (go (do call (mk idat (z.take 9)); call (mk idat (z.drop 9))) (ready)).2.events ==
  #[row0, row1]

/- The chunk's CRC split over two calls: two of its four bytes arrive in the first, which saves
them (`pngpread.c:488`), and the chunk ends in the next. -/
/-- A whole IDAT chunk of the zlib stream. -/
def chunkBytes : List UInt8 := mk idat z
#guard (go (call (chunkBytes.take 27)) (ready)).2.saveBufferSize == 2
#guard (go (call (chunkBytes.take 27)) (ready)).2.mode &&& Mode.haveChunkHeader != 0
#guard (go (call (chunkBytes.take 27)) (ready)).2.mode &&& Mode.afterIdat == 0
#guard (go (do call (chunkBytes.take 27); call (chunkBytes.drop 27)) (ready)).1 == none
#guard (go (do call (chunkBytes.take 27); call (chunkBytes.drop 27)) (ready)).2.mode &&&
  Mode.afterIdat != 0

/- Fewer than 8 bytes: the header is saved (`pngpread.c:412`) and read when the rest comes. -/
#guard (go (call (chunkBytes.take 5)) (ready)).2.saveBufferSize == 5
#guard (go (call (chunkBytes.take 5)) (ready)).2.mode &&& Mode.haveChunkHeader == 0
#guard (go (do call (chunkBytes.take 5); call (chunkBytes.drop 5)) (ready)).2.events ==
  #[row0, row1]

/- The data in pieces: `idat_size` counts what is left (`pngpread.c:453-456`,
`pngpread.c:479-482`). -/
#guard (go (call (chunkBytes.take 15)) (ready)).2.idatSize == 10
#guard (go (call (chunkBytes.take 15)) (ready)).2.currentBufferSize == 0
#guard (go (call (chunkBytes.take 15)) (ready)).2.bufferSize == 0
#guard (go (do call (chunkBytes.take 15); call (chunkBytes.drop 15)) (ready)).2.events ==
  #[row0, row1]

/-- A read struct in the middle of an IDAT chunk (`pngpread.c:433-458`): 10 bytes of the data
saved and the rest, with the CRC, in the current buffer. -/
def withSaved : PngStruct stored :=
  { ready with
    mode := Mode.haveChunkHeader ||| Mode.haveIdat, chunkName := Name.IDAT, pushLength := 17,
    idatSize := 17, crc := crc32 0 ⟨idat.toArray⟩,
    saveBuffer := ⟨(z.take 10).toArray ++ #[0, 0, 0]⟩, saveBufferSize := 10, saveBufferMax := 13,
    currentBuffer := ⟨(z.drop 10 ++ be (crc32 0 ⟨(idat ++ z).toArray⟩)).toArray⟩,
    currentBufferPtr := 0, currentBufferSize := 11, bufferSize := 21 }
#guard (go pushReadIDAT withSaved).1 == none
#guard (go pushReadIDAT withSaved).2.events == #[row0, row1]
#guard (go pushReadIDAT withSaved).2.saveBufferSize == 0
#guard (go pushReadIDAT withSaved).2.bufferSize == 0
#guard (go pushReadIDAT withSaved).2.mode &&& Mode.afterIdat != 0

/- A chunk that is not IDAT (`pngpread.c:420-428`): chunk mode again; an error if the zlib stream
has not ended, with the chunk header read all the same. -/
#guard (go (call (mk iend [])) (ready)).1 == some "Not enough compressed data"
#guard (go (call (mk iend [])) (ready)).2.processMode == ProcessMode.chunk
#guard (go (call (mk iend [])) (ready)).2.chunkName == Name.IEND
#guard (go (call (mk iend [])) (ready)).2.mode &&& Mode.haveChunkHeader != 0
#guard (go (call (mk iend [])) (ready)).2.events == #[Event.error "Not enough compressed data"]
#guard (go (do call (mk idat z); call (mk iend [])) (ready)).1 == none
#guard (go (do call (mk idat z); call (mk iend [])) (ready)).2.processMode == ProcessMode.chunk
#guard (go (do call (mk idat z); call (mk iend [])) (ready)).2.chunkName == Name.IEND
/- The name is not checked (`pngpread.c:412-418`), and an IDAT of a length above 2^31 - 1 is the
error of `png_get_uint_31`, with the length not stored. -/
#guard (go (call (mk [1, 2, 3, 4] [])) (ready)).1 == some "Not enough compressed data"
#guard (go (call ([128, 0, 0, 0] ++ idat)) (ready)).1 == some "PNG unsigned integer out of range"
#guard (go (call ([128, 0, 0, 0] ++ idat)) (ready)).2.pushLength == 0

/- The input of `png_process_IDAT_data`: empty is an error (`pngpread.c:501-502`). -/
#guard (go (processIDATData ⟨#[]⟩) (ready)).1 == some "No IDAT data (internal error)"
#guard (go (processIDATData ⟨#[]⟩) (ready)).2.events ==
  #[Event.error "No IDAT data (internal error)"]

/- A failing `inflate` call before the last row (`pngpread.c:553-562`): `Z_DATA_ERROR` is the benign
error, a warning with the chunk's name unless `png_set_benign_errors(0)` made it an error; another
failure (here a compressed block, which the reference does not read: `Z_ERRNO`) is an error. The
stream ends and the zstream has no owner. -/
#guard (go (processIDATData ⟨#[0x88, 0, 0, 0]⟩) (ready)).1 == none
#guard (go (processIDATData ⟨#[0x88, 0, 0, 0]⟩) (ready)).2.events ==
  #[Event.warning "IDAT: IDAT: ADLER32 checksum mismatch"]
#guard (go (processIDATData ⟨#[0x88, 0, 0, 0]⟩) (ready { benignErrors := some false })).1 ==
  some "IDAT: IDAT: ADLER32 checksum mismatch"
#guard (go (processIDATData ⟨#[120, 1, 3]⟩) (ready)).1 == some "Decompression error in IDAT"
#guard (go (processIDATData ⟨#[120, 1, 3]⟩) (ready)).2.events ==
  #[Event.error "Decompression error in IDAT"]
#guard (go (processIDATData ⟨#[120, 1, 3]⟩) (ready)).2.flags &&& Flag.zstreamEnded != 0
#guard (go (processIDATData ⟨#[120, 1, 3]⟩) (ready)).2.zowner == 0

/- The same failure once all the rows are done is the truncation warning (`pngpread.c:553-555`):
the stored stream ends after the rows' bytes but for the trailer, which is wrong here. -/
#guard (go (processIDATData ⟨zBad.toArray⟩) (ready)).2.events ==
  #[row0, Event.warning "IDAT: IDAT: ADLER32 checksum mismatch"]
#guard (go (do processIDATData ⟨(zBad.take 13).toArray⟩; processIDATData ⟨(zBad.drop 13).toArray⟩)
    (ready)).2.events == #[row0, row1, Event.warning "Truncated compressed data in IDAT"]

/- Bytes after the stream (`pngpread.c:604-605`): the warning; given later, once the stream has
ended, the loop does not run and `avail_in` is the whole input. -/
#guard (go (processIDATData ⟨(z ++ [1, 2]).toArray⟩) (ready)).2.events ==
  #[row0, row1, Event.warning "Extra compression data in IDAT"]
#guard (go (do processIDATData ⟨z.toArray⟩; processIDATData ⟨#[1, 2]⟩) (ready)).2.events ==
  #[row0, row1, Event.warning "Extra compression data in IDAT"]

end Png.Test.OracleIdat
