import Png.Oracle.Dispatch

/-!
What task `libpng/oracle/dispatch` provides: `png_handle_chunk`, the table of chunks it consults, and the
handlers for the chunks that have no semantic effect on a decode (IEND, the known ancillary chunks, unknown
chunks). The messages are libpng 1.6.59's, measured with a reference application.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.Dispatch

#check @ChunkInfo
#check (chunkInfo : UInt32 → Option ChunkInfo)
#check (handleChunk : UInt32 → M stored HandleResult)
#check (handleIEND : UInt32 → M stored HandleResult)
#check (handleUnknown : UInt32 → M stored HandleResult)
#check (handleSkipped : UInt32 → M stored HandleResult)

/- The table (`pngrutil.c:2995-3092`): `tRNS` at most 256 bytes, before IDAT, after IHDR, once; `tEXt` any
number of times; the APNG chunks have no handler in this build (`pngrutil.c:2980-2982`); a name that is not
in the table is not there. -/
#guard (chunkInfo Name.tRNS).map (fun i => (i.maxLength, i.minLength, i.posBefore, i.posAfter, i.multiple)) ==
  some (256, 0, Mode.haveIdat, Mode.haveIhdr, false)
#guard (chunkInfo 0x74455874).map (·.multiple) == some true
#guard (chunkInfo 0x6163544C).map (·.supported) == some false
#guard (chunkInfo 0x74655374).isNone

def start : PngStruct stored := PngStruct.init stored {}

def ihdr : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]

/- An IHDR chunk, then the chunks given, each read with `readChunkHeader` and given to `handleChunk`. -/
def goFrom (s : PngStruct stored) (n : Nat) (bytes : List UInt8) :
    Except Failure (List HandleResult) × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let mut rs := []
      for _ in [0:n] do
        let len ← readChunkHeader
        rs := rs ++ [← handleChunk len]
      pure rs) s

def go (n : Nat) (bytes : List UInt8) : Except Failure (List HandleResult) × PngStruct stored :=
  goFrom start n bytes

/- The state after the image data: `png_push_read_chunk` has set these (`pngpread.c:226-238`, `287-298`). -/
def afterIdat : PngStruct stored :=
  { start with mode := start.mode ||| Mode.haveIdat ||| Mode.afterIdat }

def text : List UInt8 :=
  [0, 0, 0, 3, 116, 69, 88, 116, 107, 0, 118, 203, 4, 243, 144]
def textBad : List UInt8 :=
  [0, 0, 0, 3, 116, 69, 88, 116, 107, 0, 118, 0, 0, 0, 0]
def abcd : List UInt8 :=
  [0, 0, 0, 0, 65, 66, 67, 68, 219, 23, 32, 165]
def test : List UInt8 :=
  [0, 0, 0, 2, 116, 101, 83, 116, 120, 121, 52, 220, 76, 239]
def gama1 : List UInt8 :=
  [0, 0, 0, 4, 103, 65, 77, 65, 0, 0, 0, 1, 252, 34, 80, 219]
def gamaShort : List UInt8 :=
  [0, 0, 0, 3, 103, 65, 77, 65, 0, 0, 1, 227, 181, 231, 234]
def iend : List UInt8 :=
  [0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]
def iendCrc : List UInt8 :=
  [0, 0, 0, 0, 73, 69, 78, 68, 0, 0, 0, 0]

/- Known ancillary chunks are skipped, with no message, and counted as seen. -/
#guard (go 2 (ihdr ++ text)).1.toOption == some [HandleResult.ok, HandleResult.ok]
#guard (go 2 (ihdr ++ text)).2.events.size == 0

/- An unknown ancillary chunk is discarded (`png_handle_unknown`, `pngrutil.c:2769-2969`, default
configuration: neither a user callback nor a keep setting); an unknown critical one is an error. -/
#guard (go 2 (ihdr ++ test)).1.toOption == some [HandleResult.ok, HandleResult.discarded]
#guard (go 2 (ihdr ++ test)).2.events.size == 0
#guard (go 2 (ihdr ++ abcd)).2.events == #[Event.error "ABCD: unhandled critical chunk"]

/- The checks of `png_handle_chunk` (`pngrutil.c:3115-3226`): a chunk before IHDR, IHDR twice, a
chunk twice, too short, and after IDAT; each one on an ancillary chunk is a benign error (a warning) with the data
skipped, on a critical chunk an error. -/
#guard (go 1 text).2.events == #[Event.error "tEXt: missing IHDR"]
#guard (go 2 (ihdr ++ ihdr)).2.events == #[Event.error "IHDR: out of place"]
#guard (go 3 (ihdr ++ gama1 ++ gama1)).2.events == #[Event.warning "gAMA: duplicate"]
#guard (go 3 (ihdr ++ gama1 ++ gama1)).1.toOption ==
  some [HandleResult.ok, HandleResult.ok, HandleResult.error]
#guard (go 2 (ihdr ++ gamaShort)).2.events == #[Event.warning "gAMA: too short"]

/- A bad CRC: a warning for an ancillary chunk (and it is not counted as seen), an error for a critical one. -/
#guard (go 2 (ihdr ++ textBad)).2.events == #[Event.warning "tEXt: CRC error"]
#guard (go 2 (ihdr ++ textBad)).1.toOption == some [HandleResult.ok, HandleResult.error]

/- IEND needs the image data before it; data in it and a bad CRC are warnings
(`png_handle_IEND`, `pngrutil.c:1091-1105`). -/
#guard (go 2 (ihdr ++ iend)).2.events == #[Event.error "IEND: out of place"]
#guard (goFrom afterIdat 2 (ihdr ++ iend)).2.mode &&& Mode.haveIend != 0
#guard (goFrom afterIdat 2 (ihdr ++ iendCrc)).2.events == #[Event.warning "IEND: CRC error"]
