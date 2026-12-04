/-!
# PNG decoder: the CRC-32, table-driven

The 32-bit cyclic redundancy check of `png-3.md §5.5` as a decoder runs it, and the CRC a chunk
carries (`png-3.md §5.3`: the CRC field covers the chunk type field and the chunk data field, not
the length field). The functions have the names and types of `Png.Spec.Crc`, and
`libpng/proofs/crc` proves `crc32 = Png.Spec.Crc.crc32`; nothing is proved here.

## What the standard says, and the table

The register starts as all ones, each byte is processed from its least significant bit to its most
significant bit, and the result is complemented (`png-3.md §5.5`). The polynomial, reflected, is
`0xEDB88320`. `png-3.md §D` ("Practical calculation of the CRC often employs a precalculated
table", `png-3.md §5.5`) gives the table-driven form this module follows: `make_crc_table` builds
256 entries by eight shift-and-xor steps from the index `n`, and `update_crc` does, for each byte,
`c = crc_table[(c ^ byte) & 0xff] ^ (c >> 8)`.

## How the loop is written, so that the proof is an induction

* `crcBit` is one shift-register step for one input bit and `crcBits k` is `k` such steps, by
  structural recursion on `k` (`crcBits 0` is the identity, `crcBits (k + 1) c = crcBits k
  (crcBit c)`): the same recurrence as the inner loop of `make_crc_table` in `png-3.md §D`.
  They are private to the table's definition; the proof relates them to the spec's functions of
  the same names.
* `crcTable` has 256 entries, and its entry `n` is `crcBits 8 n`: the bitwise recurrence, built by
  `Array.ofFn`, not written as literals, so the proof reads an entry with `Array.getElem_ofFn`.
  It is a constant, so it is computed once, not once per byte.
* `crcByte c b` is one table lookup: `crcTable[(c ^^^ b) &&& 0xFF] ^^^ (c >>> 8)`. That it equals
  the spec's `crcByte` is the linearity of the CRC: a step of the register is linear
  (`crcBit (x ^^^ y) = crcBit x ^^^ crcBit y`), so the eight steps from `c ^^^ b` are the eight
  steps from its low byte (the table entry) xor the eight steps from the rest of `c` (its bits
  above the low byte), and with the low eight bits zero those steps never meet a 1 shifted out, so
  they are plain shifts: `c >>> 8`.
* `crcUpdate c data` is `data.foldl crcByte c`, as in the spec, so the proof of
  `crcUpdate = Png.Spec.Crc.crcUpdate` is an induction on the list from the equality of the
  byte steps, and `crc32` and `chunkCrc` are the same compositions as the spec's.

The register is a `UInt32`; the table index is the `Nat` of the low byte, always below 256, so
the lookup never falls back on its default.

## libpng

libpng computes the same function with zlib's `crc32` (`png_calculate_crc`); when it computes it
or skips it for an ancillary chunk is not part of the function, so nothing here takes a `Quirks`
argument.
-/

namespace Png.Decoder.Crc

/-- The reflected CRC-32 polynomial of `png-3.md §5.5`, the constant `0xedb88320L` of
`png-3.md §D`. -/
def polynomial : UInt32 := 0xEDB88320

/-- One step of the CRC register for one input bit: shift right by one, and when the bit shifted
out was 1, add (xor) the reflected polynomial (`png-3.md §D`, `make_crc_table`). -/
def crcBit (c : UInt32) : UInt32 :=
  if c &&& 1 = 1 then polynomial ^^^ (c >>> 1) else c >>> 1

/-- `k` steps of the CRC register: `crcBits 0` leaves it alone and `crcBits (k + 1)` takes one
step and then `k` more. -/
def crcBits : Nat → UInt32 → UInt32
  | 0, c => c
  | k + 1, c => crcBits k (crcBit c)

/-- The table of `png-3.md §D`: entry `n` is the register after the eight bit steps from `n`. -/
def crcTable : Array UInt32 :=
  Array.ofFn (n := 256) fun i => crcBits 8 i.val.toUInt32

/-- The CRC register after the byte `b`, from the register `c`: one lookup in `crcTable` at the
low eight bits of `c` with `b` added, xor the register shifted right by eight. -/
def crcByte (c : UInt32) (b : UInt8) : UInt32 :=
  crcTable.getD ((c ^^^ b.toUInt32) &&& 0xFF).toNat 0 ^^^ (c >>> 8)

/-- The CRC register after the bytes `data`, from the register `c`, with no initial or final
conditioning. -/
def crcUpdate (c : UInt32) (data : List UInt8) : UInt32 :=
  data.foldl crcByte c

/-- The CRC-32 of a list of bytes (`png-3.md §5.5`): the register starts as all ones, takes in
each byte, and the result is its ones complement. -/
def crc32 (data : List UInt8) : UInt32 :=
  crcUpdate 0xFFFFFFFF data ^^^ 0xFFFFFFFF

/-- The CRC field of a chunk (`png-3.md §5.3`): the CRC-32 over the chunk type field followed by
the chunk data field, not over the length field. -/
def chunkCrc (type data : List UInt8) : UInt32 :=
  crc32 (type ++ data)

end Png.Decoder.Crc
