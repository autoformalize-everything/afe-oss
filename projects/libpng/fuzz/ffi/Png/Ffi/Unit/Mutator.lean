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

The standard says decoders should treat the length as unsigned and that its value shall not
exceed `2^31 - 1` (`png-3.md §5.3`); libpng's reader enforces that maximum when it reads the
length, with `png_get_uint_31` (`pngrutil.c:40-48`). This harness does not: like the mutator, it
walks every complete chunk, the length being the full unsigned 32-bit field. A chunk *lies
inside* the data when its `12 + length` bytes all do; `chunks` lists the chunks that lie inside,
up to the first one that does not.

## The call

`png_mutator_lean_chunks data` returns, for each chunk that lies inside, three words
(`Png.Ffi.Unit.Bytes`): the offset of its length field, its length, and the CRC of its type and
data as `Png.Oracle.Chunk.crc32 0` computes it.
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

/-- `chunks` as words: the offset, the length and the CRC of each chunk. -/
@[export png_mutator_lean_chunks]
def exportChunks (data : ByteArray) : ByteArray :=
  Bytes.ofNats ((chunks data).foldl (fun acc (pos, len, crc) => acc ++ #[pos, len, crc.toNat]) #[])

/-- The IEND chunk: length 0, the type, and the CRC of the four bytes of the type. -/
private def iend : ByteArray := ⟨#[0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]⟩

/-- The PNG signature (`png-3.md §5.2`). -/
private def sig : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

-- A signature and the IEND chunk: one chunk, at offset 8, whose CRC is 0xae426082.
#guard chunks (sig ++ iend) == #[(8, 0, 0xae426082)]
-- A chunk that runs past the end is not listed, nor is a partial header.
#guard (chunks (sig ++ iend ++ ⟨#[0, 0, 0, 1, 73, 68, 65, 84, 0]⟩)).size == 1
#guard (chunks (sig ++ iend ++ ⟨#[0, 0, 0, 0, 73]⟩)).size == 1
-- A length above 2^31 - 1 is a length like any other here (the standard's maximum is not
-- enforced): this one runs past the end, so the walk stops.
#guard (chunks (sig ++ ⟨#[255, 255, 255, 255, 73, 68, 65, 84, 0, 0, 0, 0]⟩)).size == 0

end Png.Ffi.Unit.Mutator
