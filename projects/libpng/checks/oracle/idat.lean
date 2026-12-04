import Png.Oracle.Idat
import Png.Oracle.Ihdr

/-!
What task `libpng/oracle/idat` provides: reading the IDAT chunks of the progressive reader: `png_push_read_IDAT`
(the chunk loop) and `png_process_IDAT_data` (the inflate loop), with their messages. The traces in the
`#guard`s were measured on libpng 1.6.59: a bad Adler-32 loses the last row when the whole stream arrives in one
call and keeps it, with a different warning, when the stream arrives one byte at a time.

`ready` reaches the state after an IHDR chunk with `handleIHDR`, the work of `libpng/oracle/ihdr` (a dependency
of this task). This file imports that module itself, so `Png.Oracle.Idat` has no need to.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.Rows
open Png.Oracle.Idat

#check (pushReadIDAT : M stored Unit)
#check (processIDATData : ByteArray → M stored Unit)

def ihdr22 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]
def z : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]
def zBad : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 18, 52, 86, 120]
def zExtra : List UInt8 :=
  [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161, 120, 121, 122]
def zMore : List UInt8 :=
  [120, 1, 1, 13, 0, 242, 255, 0, 16, 32, 0, 48, 64, 0, 1, 2, 3, 4, 5, 6, 6, 21, 0, 182]

/- The state the reader is in when the first IDAT data arrives: header read, image started, zstream claimed
for IDAT, the chunk being IDAT. -/
def ready : PngStruct stored :=
  let s := (run (do
      restoreBuffer ⟨ihdr22.toArray⟩
      let n ← readChunkHeader
      let _ ← handleIHDR n
      startReadImage) (PngStruct.init stored {})).2
  { s with chunkName := Name.IDAT }

def feedAll (bytes : List UInt8) : Array Event :=
  (run (processIDATData ⟨bytes.toArray⟩) ready).2.events

/- One call per byte: each `png_process_IDAT_data` call sees one byte of the stream. -/
def feedEach (bytes : List UInt8) : Array Event :=
  (run (bytes.forM (fun b => processIDATData ⟨#[b]⟩)) ready).2.events

def row0 : Event := Event.row 0 0 (some #[16, 32])
def row1 : Event := Event.row 1 0 (some #[48, 64])

#guard feedAll z == #[row0, row1]
#guard feedEach z == #[row0, row1]

/- Bad Adler-32 (`pngpread.c:543-567`): a benign error that returns before the row the failing `inflate` call
produced is processed; one byte at a time the last row is complete before the trailer and the error is
the truncation warning. -/
#guard feedAll zBad == #[row0, Event.warning "IDAT: IDAT: ADLER32 checksum mismatch"]
#guard feedEach zBad == #[row0, row1, Event.warning "Truncated compressed data in IDAT"]

/- Bytes after the end of the zlib stream (`pngpread.c:604-605`), and more data than rows (`576-588`). -/
#guard feedAll zExtra == #[row0, row1, Event.warning "Extra compression data in IDAT"]
#guard feedAll zMore == #[row0, row1, Event.warning "Extra compressed data in IDAT"]

/- The zlib stream has ended: the flag is set. -/
#guard (run (processIDATData ⟨z.toArray⟩) ready).2.flags &&& Flag.zstreamEnded != 0
