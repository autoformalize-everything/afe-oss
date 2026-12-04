import Png.Oracle.Push

/-! Unit tests of `Png.Oracle.Push`: `png_process_data` (`pngpread.c:49-62`) and the modes it
switches between, `png_push_read_sig` (`pngpread.c:147-178`) and `png_push_read_chunk`
(`pngpread.c:180-288`), on a 2 by 2 grey 8-bit image whose zlib stream is made of stored blocks.
The CRCs are checked by `Png.Test.OracleChunk`. -/

namespace Png.Test.OraclePush

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Push

/-- The PNG signature. -/
def sig : List UInt8 := [137, 80, 78, 71, 13, 10, 26, 10]
/-- The IHDR chunk of a 2 by 2 grey 8-bit image, with its CRC. -/
def ihdr22 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]
/-- The IDAT chunk of that image: the zlib stream of the rows `[16, 32]` and `[48, 64]`. -/
def idat : List UInt8 :=
  [0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161,
   159, 112, 134, 228]
/-- The IEND chunk. -/
def iend : List UInt8 := [0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]
/-- A whole PNG file. -/
def base : List UInt8 := sig ++ ihdr22 ++ idat ++ iend

/-- The application calls `png_process_data` once for each piece and stops at the first error: the
events, the error message and the state at the end. -/
def feedPieces (pieces : List (List UInt8)) : Array Event × Option String × PngStruct stored :=
  let r := run (pieces.forM (fun p => processData ⟨p.toArray⟩)) (PngStruct.init stored {})
  (r.2.events, (match r.1 with | .error f => some f.msg | .ok _ => none), r.2)

/-- `bytes` in pieces of `n` bytes (the last may be shorter). -/
def cut (n : Nat) (bytes : List UInt8) : List (List UInt8) :=
  if n = 0 then [bytes] else
    (List.range ((bytes.length + n - 1) / n)).map fun i => (bytes.drop (i * n)).take n

/-- The events of the whole image. -/
def done : Array Event :=
  #[Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
    Event.finish #[] none]

/- Pieces of any size: the same events, and the reader ends in `PNG_READ_DONE_MODE`. -/
#guard (feedPieces [base]).1 == done
#guard (feedPieces (cut 1 base)).1 == done
#guard (feedPieces (cut 3 base)).1 == done
#guard (feedPieces (cut 13 base)).1 == done
#guard (feedPieces [base]).2.2.processMode == ProcessMode.done
#guard (feedPieces (cut 5 base)).2.2.processMode == ProcessMode.done

/- After IEND the rest of the input is thrown away (`pngpread.c:133-137`). -/
#guard (feedPieces [base ++ [1, 2, 3], [4, 5]]).1 == done
#guard (feedPieces [base ++ [1, 2, 3], [4, 5]]).2.2.bufferSize == 0

/- The signature (`pngpread.c:147-178`): the bytes read so far, and the two messages. -/
#guard (feedPieces [sig.take 3, sig.drop 3]).2.2.processMode == ProcessMode.chunk
#guard (feedPieces [sig.take 3]).2.2.sigBytes == 3
#guard (feedPieces [sig.take 3]).2.2.processMode == ProcessMode.sig
#guard (feedPieces [[104, 101, 108, 108, 111]]).2.1 == some "Not a PNG file"
#guard (feedPieces [[137, 80, 78, 71, 10, 26, 10, 0]]).2.1 ==
  some "PNG file corrupted by ASCII conversion"
-- A wrong fifth byte one byte at a time: `num_checked` is 4, so not the first-four-bytes message.
#guard (feedPieces (cut 1 [137, 80, 78, 71, 10, 26, 10, 0])).2.1 ==
  some "PNG file corrupted by ASCII conversion"
-- A wrong fourth byte one byte at a time: `num_to_check - 4` wraps and the test covers the rest.
#guard (feedPieces (cut 1 [137, 80, 78, 88, 13, 10, 26, 10])).2.1 == some "Not a PNG file"
-- A wrong byte inside a piece of four: the first four bytes are what `Not a PNG file` is for.
#guard (feedPieces [[137, 80, 78, 88, 13, 10, 26, 10]]).2.1 == some "Not a PNG file"
#guard (feedPieces [[0, 0, 0, 0, 0, 0, 0, 0]]).2.1 == some "Not a PNG file"

/- The chunk header across calls: `PNG_HAVE_CHUNK_HEADER` (`pngpread.c:194-198`,
`pngpread.c:287`). -/
#guard (feedPieces [sig ++ ihdr22.take 7]).2.2.mode &&& Mode.haveChunkHeader == 0
#guard (feedPieces [sig ++ ihdr22.take 9]).2.2.mode &&& Mode.haveChunkHeader != 0
#guard (feedPieces [sig ++ ihdr22.take 24]).2.2.mode &&& Mode.haveChunkHeader != 0
#guard (feedPieces [sig ++ ihdr22]).2.2.mode &&& Mode.haveChunkHeader == 0
#guard (feedPieces [sig ++ ihdr22]).2.2.mode &&& Mode.haveIhdr != 0

/- IHDR (`pngpread.c:241-243`), IDAT before IHDR (`pngpread.c:212-213`). -/
/-- An IHDR chunk with a length of 12. -/
def shortIhdr : List UInt8 :=
  [0, 0, 0, 12, 73, 72, 68, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 15, 254, 91]
#guard (feedPieces [sig ++ shortIhdr]).2.1 == some "Invalid IHDR length"
#guard (feedPieces [sig ++ idat]).2.1 == some "Missing IHDR before IDAT"
#guard (feedPieces (cut 1 (sig ++ idat))).2.1 == some "Missing IHDR before IDAT"

/- The first IDAT: info callback, IDAT mode, `idat_size` (`pngpread.c:269-279`). -/
#guard (feedPieces [sig ++ ihdr22 ++ idat.take 8]).1 == #[Event.info 2 2 8 0 0]
#guard (feedPieces [sig ++ ihdr22 ++ idat.take 8]).2.2.processMode == ProcessMode.idat
#guard (feedPieces [sig ++ ihdr22 ++ idat.take 8]).2.2.idatSize == 17
#guard (feedPieces [sig ++ ihdr22 ++ idat.take 8]).2.2.availOut == 3

/- Chunks made here, with their CRCs (`crc32`, which `Png.Test.OracleChunk` checks). -/
/-- A 32-bit number, big-endian. -/
def be32 (n : UInt32) : List UInt8 :=
  [(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]
/-- A chunk: length, type, data and CRC. -/
def mkChunk (type : String) (data : List UInt8) : List UInt8 :=
  let body := type.toUTF8.toList ++ data
  be32 data.length.toUInt32 ++ body ++ be32 (Png.Oracle.Chunk.crc32 0 ⟨body.toArray⟩)

/-- The zlib stream of the rows. -/
def z : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]
/-- A tEXt chunk. -/
def text : List UInt8 := mkChunk "tEXt" [107, 0, 118]

/- The stream in three IDATs with an empty one in the middle: an empty IDAT in the middle of a run
is skipped (`pngpread.c:221-224`). -/
/-- The image with its stream in three IDATs, an empty one in the middle. -/
def split : List UInt8 :=
  sig ++ ihdr22 ++ mkChunk "IDAT" (z.take 6) ++ mkChunk "IDAT" [] ++
    mkChunk "IDAT" (z.drop 6) ++ iend
#guard (feedPieces [split]).1 == done
#guard (feedPieces (cut 1 split)).1 == done
#guard (feedPieces (cut 4 split)).1 == done
#guard (feedPieces [split]).2.1 == none

/- Other chunks arrive in pieces: a chunk is handled when its data and CRC are all there
(`pngpread.c:281-285`). -/
/-- The image with a tEXt chunk before the IDAT. -/
def withText : List UInt8 := sig ++ ihdr22 ++ text ++ mkChunk "IDAT" z ++ iend
#guard (feedPieces [withText]).1 == done
#guard (feedPieces (cut 1 withText)).1 == done
#guard (feedPieces (cut 6 withText)).1 == done
#guard (feedPieces [sig ++ ihdr22 ++ text.take 10]).2.2.saveBufferSize == 2

/- A palette image needs its PLTE before the IDAT (`pngpread.c:215-217`). -/
/-- An IHDR chunk of a 2 by 2 palette image. -/
def ihdrPal : List UInt8 := mkChunk "IHDR" [0, 0, 0, 2, 0, 0, 0, 2, 8, 3, 0, 0, 0]
#guard (feedPieces [sig ++ ihdrPal ++ mkChunk "IDAT" z]).2.1 == some "Missing PLTE before IDAT"
#guard (feedPieces (cut 1 (sig ++ ihdrPal ++ mkChunk "IDAT" z))).2.1 ==
  some "Missing PLTE before IDAT"

/- IDAT after another chunk that follows IDAT: `PNG_HAVE_CHUNK_AFTER_IDAT` and `PNG_AFTER_IDAT`
(`pngpread.c:203-205`, `pngpread.c:232-237`), then `Too many IDATs found` (`pngpread.c:228-229`), a
benign error: a warning in the default configuration. The second IDAT calls the info callback again
(`pngpread.c:273`) and its data is more than the zlib stream has room for. -/
/-- The image with a second IDAT after a tEXt chunk. -/
def twice : List UInt8 :=
  sig ++ ihdr22 ++ mkChunk "IDAT" z ++ text ++ mkChunk "IDAT" z ++ iend
/-- The events of `twice` with the input in one piece. -/
def twiceEvents : Array Event :=
  #[Event.info 2 2 8 0 0, Event.row 0 0 (some #[16, 32]), Event.row 1 0 (some #[48, 64]),
    Event.warning "IDAT: Too many IDATs found", Event.info 2 2 8 0 0,
    Event.warning "Extra compression data in IDAT", Event.finish #[] none]
#guard (feedPieces [twice]).1 == twiceEvents
-- In pieces, each `png_process_IDAT_data` call that is left with input has its own warning
-- (`pngpread.c:604-605`), so there are more of them; the rest is the same.
#guard (feedPieces (cut 1 twice)).1.extract 0 5 == twiceEvents.extract 0 5
#guard (feedPieces (cut 1 twice)).1.back? == twiceEvents.back?
#guard ((feedPieces (cut 9 twice)).1.extract 5 100).all fun e =>
  e == Event.warning "Extra compression data in IDAT" || e == Event.finish #[] none

end Png.Test.OraclePush
