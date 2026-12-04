import Png.Oracle.Chunk

/-!
What task `libpng/oracle/chunk` provides: reading a chunk's header, computing and checking its CRC, and the
small functions around them (`png_read_chunk_header`, `png_crc_read`, `png_crc_finish`, `png_calculate_crc`,
`png_get_uint_31`, `check_chunk_name`). The messages in the `#guard`s are libpng 1.6.59's, measured with a
reference application that prints its warning and error callbacks.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk

#check (crc32 : UInt32 → ByteArray → UInt32)
#check (getUint32 : ByteArray → Nat → UInt32)
#check (getUint31 : ByteArray → Nat → M stored UInt32)
#check (checkChunkName : UInt32 → Bool)
#check (sigCmp : ByteArray → UInt64 → UInt64 → Int)
#check (resetCrc : M stored Unit)
#check (calculateCrc : ByteArray → M stored Unit)
#check (readChunkHeader : M stored UInt32)
#check (crcRead : UInt32 → M stored ByteArray)
#check (crcError : Bool → M stored Bool)
#check (crcFinishCritical : UInt32 → Bool → M stored Bool)
#check (crcFinish : UInt32 → M stored Bool)

/- zlib's `crc32(crc, buf, len)`, which `png_calculate_crc` calls: it starts from 0 and chains. -/
#guard crc32 0 "123456789".toUTF8 == 0xCBF43926
#guard crc32 0 ByteArray.empty == 0
#guard crc32 (crc32 0 "1234".toUTF8) "56789".toUTF8 == 0xCBF43926

#guard getUint32 ⟨#[0, 0, 1, 2, 0xFF]⟩ 1 == 0x000102FF
#guard getUint32 ⟨#[0x80, 0, 0, 1]⟩ 0 == 0x80000001

/- `check_chunk_name` (`pngrutil.c:152-177`): four letters, the third (reserved bit) upper case. -/
#guard checkChunkName Name.IHDR && checkChunkName Name.tRNS && checkChunkName 0x74455874
#guard !checkChunkName 0x74457374 && !checkChunkName 0x74653174 && !checkChunkName 0

/- `png_sig_cmp` (`png.c:79-97`) is `memcmp` on the signature from `start`. -/
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 0 8 == 0
#guard sigCmp ⟨#[137, 80, 78, 88, 13, 10, 26, 10]⟩ 0 8 != 0
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 0 0 == -1
#guard sigCmp ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩ 8 1 == -1

def start : PngStruct stored := PngStruct.init stored {}

def msg {α : Type} (r : Except Failure α × PngStruct stored) : Option String :=
  match r.1 with
  | .error f => some f.msg
  | .ok _ => none

/- A chunk header: the length and the name are read, and the CRC starts over the name. -/
def hdr (bytes : List UInt8) : Except Failure UInt32 × PngStruct stored :=
  run (do restoreBuffer ⟨bytes.toArray⟩; readChunkHeader) start

#guard (hdr [0, 0, 0, 13, 73, 72, 68, 82]).1.toOption == some 13
#guard (hdr [0, 0, 0, 13, 73, 72, 68, 82]).2.chunkName == Name.IHDR
#guard (hdr [0, 0, 0, 13, 73, 72, 68, 82]).2.crc == 0xA8A1AE0A
#guard (hdr [0, 0, 0, 13, 73, 72, 68, 82]).2.bufferSize == 0

/- The length is read with `png_get_uint_31`, which errors before the "invalid length" test below it
(`pngrutil.c:197` and `210-211`), so that message cannot be produced; the type is checked after the name is
stored, so the message names the new chunk. -/
#guard msg (hdr [0x80, 0, 0, 0, 73, 72, 68, 82]) == some "PNG unsigned integer out of range"
#guard msg (hdr [0, 0, 0, 0, 116, 69, 115, 116]) == some "tEst: bad header (invalid type)"
#guard msg (hdr [0, 0, 0, 0, 116, 101, 49, 116]) == some "te[31]t: bad header (invalid type)"
#guard (hdr [0, 0, 0, 0, 116, 101, 49, 116]).2.chunkName == 0x74653174

/- The data and the CRC: `crcRead` then `crcFinish`. -/
def ihdrOk : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]

def finish (bytes : List UInt8) : Except Failure Bool × PngStruct stored :=
  run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      let _ ← crcRead n
      crcFinish 0) start

#guard (finish ihdrOk).1.toOption == some false
#guard (finish ihdrOk).2.bufferSize == 0
#guard msg (finish (ihdrOk.take 21 ++ [0, 0, 0, 0])) == some "IHDR: CRC error"

/- An ancillary chunk with a bad CRC: a warning, and `crcFinish` says there was an error. -/
def textBad : List UInt8 :=
  [0, 0, 0, 3, 116, 69, 88, 116, 107, 0, 118, 0, 0, 0, 0]

#guard (finish textBad).1.toOption == some true
#guard (finish textBad).2.events == #[Event.warning "tEXt: CRC error"]
