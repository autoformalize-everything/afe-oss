import Png.Oracle.Chunk
import Png.Ffi.Unit.Bytes

/-!
# The unit harness `mutator_diff`, Lean side

`fuzz/unit/mutator_diff.c` tests the PNG mutator (`fuzz/ffi/png_mutator.c`) against the oracle's
own code: after `png_mutate_fix_crcs`, every chunk that lies inside the input has the CRC that
`Png.Oracle.Chunk.crc32` computes for it, and the IDAT chunks `png_mutate_idat` writes have it
too. This module walks a datastream's chunks and computes those CRCs; the C side compares them
with the bytes it holds.

## The chunks

After the 8 bytes of the signature, which are not looked at, a chunk is a 4-byte big-endian
length (`Png.Oracle.Chunk.getUint32`, `pngrutil.c:62-72`), the 4-byte type, the data and the
4-byte CRC over the type and the data (`png-3.md §5.3`, `png-3.md §5.5`).

The standard caps the unsigned length at `2^31 - 1` (`png-3.md §5.3`). In the default build,
libpng's progressive reader calls `png_get_uint_31` (`pngrutil.c:40-48`) for ordinary chunk
headers (`pngpread.c:194-198`, `pngrutil.c:196-197`) and for headers while reading IDAT
(`pngpread.c:406-417`). The harness uses the full unsigned 32-bit length, like the mutator.
A chunk *lies inside* the data when all `12 + length` bytes fit. `chunks` stops at the first
chunk that runs past the end.

## The call

`png_mutator_lean_chunks data` returns four words per complete chunk (`Png.Ffi.Unit.Bytes`).
The first two hold the offset of the length field, low word first, so offsets past 4 GiB fit.
The next two hold the length and the CRC of its type and data from `Png.Oracle.Chunk.crc32 0`.
-/

namespace Png.Ffi.Unit.Mutator

open Png.Oracle.Chunk

/-- The 8 bytes of the signature (`png-3.md §5.2`), before the first chunk. -/
def signatureSize : Nat := 8

/-- The offset, the length and the CRC (`Png.Oracle.Chunk.crc32`, of the type and the data) of each
chunk that lies inside `data`, from the first, up to the first that does not. -/
def chunks (data : ByteArray) : Array (Nat × Nat × UInt32) := Id.run do
  let mut out := #[]
  let mut pos := signatureSize
  -- every chunk takes at least 12 bytes, so this many steps are enough
  for _ in [0:data.size / 12 + 1] do
    if data.size < pos + 12 then
      break
    let len := (getUint32 data pos).toNat
    if data.size - pos - 12 < len then
      break
    out := out.push (pos, len, crc32 0 (data.extract (pos + 4) (pos + 8 + len)))
    pos := pos + 12 + len
  return out

/-- Four words per chunk, with two for the offset and one each for the length and CRC. -/
private def encodeChunks (entries : Array (Nat × Nat × UInt32)) : ByteArray :=
  Bytes.ofNats (entries.foldl (fun acc (pos, len, crc) =>
    acc ++ #[pos, pos >>> 32, len, crc.toNat]) #[])

/-- The words for each complete chunk in `data`. -/
@[export png_mutator_lean_chunks]
def exportChunks (data : ByteArray) : ByteArray :=
  encodeChunks (chunks data)

/-- The IEND chunk: length 0, the type, and the CRC of the four bytes of the type. -/
private def iend : ByteArray := ⟨#[0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]⟩

/-- The PNG signature (`png-3.md §5.2`). -/
private def sig : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

-- A signature and the IEND chunk: one chunk, at offset 8, whose CRC is 0xae426082.
#guard chunks (sig ++ iend) == #[(8, 0, 0xae426082)]
-- An offset past 4 GiB keeps its high word.
#guard Bytes.words (encodeChunks #[(2 ^ 32 + 17, 0, 0xae426082)]) == #[17, 1, 0, 0xae426082]
-- A chunk that runs past the end is not listed, nor is a partial header.
#guard (chunks (sig ++ iend ++ ⟨#[0, 0, 0, 1, 73, 68, 65, 84, 0]⟩)).size == 1
#guard (chunks (sig ++ iend ++ ⟨#[0, 0, 0, 0, 73]⟩)).size == 1
-- A length above 2^31 - 1 is a length like any other here (the standard's maximum is not
-- enforced): this one runs past the end, so the walk stops.
#guard (chunks (sig ++ ⟨#[255, 255, 255, 255, 73, 68, 65, 84, 0, 0, 0, 0]⟩)).size == 0

end Png.Ffi.Unit.Mutator
