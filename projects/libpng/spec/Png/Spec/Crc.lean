/-!
# PNG: the CRC-32

The 32-bit cyclic redundancy check of `png-3.md §5.5`, and the CRC a chunk carries
(`png-3.md §5.3`: the CRC field covers the chunk type field and the chunk data field, not the
length field).

## What the standard says

The polynomial is `x³² + x²⁶ + x²³ + x²² + x¹⁶ + x¹² + x¹¹ + x¹⁰ + x⁸ + x⁷ + x⁵ + x⁴ + x² + x + 1`,
the one of gzip, and it is used *reflected*: the 32-bit register is initialised to all ones, each
byte is processed from its least significant bit to its most significant bit, and after the last
byte the register is complemented (`png-3.md §5.5`). The least significant bit of the register is
the coefficient of `x³¹`. Reflected, the polynomial is the constant `0xEDB88320` (the bit-reversed
low 32 bits of `0x104C11DB7`), which is the constant of the sample code in `png-3.md §D`.

## How the bit loop is written, and why

This module is the specification that the table-driven CRC of the decoder
(`libpng/decoder/crc`) is proved against, and the proofs of `libpng/proofs/crc` unroll the
definition. So it is the bitwise definition, with no table, and it is built from three small
functions, each a single equation or a structural recursion:

* `crcBit` is one step of the shift register for one input bit: shift right by one, and if the
  bit shifted out was 1, xor in the reflected polynomial. It is the body of the inner loop of
  `make_crc_table` in `png-3.md §D`.
* `crcBits k` is `k` such steps, defined by structural recursion on `k` (`crcBits 0` is the
  identity and `crcBits (k + 1) c = crcBits k (crcBit c)`), not by a `for` loop or `Nat.iterate`.
  A proof unrolls it with `simp [crcBits]`, or rewrites with the two equations, and does
  induction on `k` when it needs to.
* `crcByte c b` processes one byte: xor the byte into the low eight bits of the register, which
  is the same as feeding the eight bits of the byte from the least significant to the most
  significant, and then do eight bit steps (`crcBits 8`). That the byte can be xored in first
  is the linearity of the CRC; it is also how `png-3.md §D` does it, and it keeps the byte
  step a function of the register alone, which is what the table is a function of.

`crcUpdate` folds `crcByte` over a list of bytes (structural recursion on the list, so that
`crcUpdate_append` is a one-line induction), and `crc32` is the standard's definition: start from
all ones, update, complement.

The register is a `UInt32`, not a `Nat` or a vector of bits: its width is the point (the shift
drops the low bit, the xor keeps 32 bits), and `UInt32` has decidable equality, so the examples
are closed by `decide`.

## libpng

libpng computes the same function with zlib's `crc32` (`png_calculate_crc`, `png.c:151-200`): that
is the oracle's concern (`libpng/oracle/chunk`), not this module's. libpng's choice of when to
compute it, or to skip it for an ancillary chunk, is not part of the function either.
-/

namespace Png.Spec.Crc

/-- The reflected CRC-32 polynomial of `png-3.md §5.5`: the bit-reversed low 32 bits of the
polynomial, the constant `0xedb88320L` of `png-3.md §D`. -/
def polynomial : UInt32 := 0xEDB88320

/-- One step of the CRC register for one input bit: shift right by one, and when the bit shifted
out was 1, add (xor) the reflected polynomial. -/
def crcBit (c : UInt32) : UInt32 :=
  if c &&& 1 = 1 then polynomial ^^^ (c >>> 1) else c >>> 1

/-- `k` steps of the CRC register: `crcBits 0` leaves it alone and `crcBits (k + 1)` takes one
step and then `k` more. -/
def crcBits : Nat → UInt32 → UInt32
  | 0, c => c
  | k + 1, c => crcBits k (crcBit c)

/-- The CRC register after the byte `b`, from the register `c`: `b` is added (xor) into the low
eight bits, then eight bit steps process its bits from the least significant to the most
significant. -/
def crcByte (c : UInt32) (b : UInt8) : UInt32 :=
  crcBits 8 (c ^^^ b.toUInt32)

/-- The CRC register after the bytes `data`, from the register `c`, with no initial or final
conditioning. -/
def crcUpdate (c : UInt32) (data : List UInt8) : UInt32 :=
  data.foldl crcByte c

/-- The CRC-32 of a list of bytes, as `png-3.md §5.5` defines it: the register starts as all ones,
takes in each byte, and the result is its ones complement. -/
def crc32 (data : List UInt8) : UInt32 :=
  crcUpdate 0xFFFFFFFF data ^^^ 0xFFFFFFFF

/-- The CRC field of a chunk (`png-3.md §5.3`): the CRC-32 over the chunk type field followed by
the chunk data field, not over the length field. -/
def chunkCrc (type data : List UInt8) : UInt32 :=
  crc32 (type ++ data)

/-- The register after no bytes is the register. -/
@[simp] theorem crcUpdate_nil (c : UInt32) : crcUpdate c [] = c := rfl

/-- The register after a byte and the bytes after it. -/
@[simp] theorem crcUpdate_cons (c : UInt32) (b : UInt8) (data : List UInt8) :
    crcUpdate c (b :: data) = crcUpdate (crcByte c b) data := rfl

/-- The register after two runs of bytes is the second run from the register after the first. -/
theorem crcUpdate_append (c : UInt32) (a b : List UInt8) :
    crcUpdate c (a ++ b) = crcUpdate (crcUpdate c a) b :=
  List.foldl_append

/-- The CRC-32 of the empty list is 0. -/
theorem crc32_nil : crc32 [] = 0 := by decide

/-- The CRC of a chunk is the CRC-32 of its type field and data field joined. -/
theorem chunkCrc_eq (type data : List UInt8) : chunkCrc type data = crc32 (type ++ data) := rfl

-- The CRC-32 of the empty list is 0.
example : crc32 [] = 0 := by decide

-- The CRC-32 of `"123456789"` is `0xCBF43926`, the check value of CRC-32.
example : crc32 "123456789".toUTF8.toList = 0xCBF43926 := by decide +kernel

-- The CRC of the type `IEND` with no data is `0xAE426082`, the CRC at the end of every PNG file.
example : chunkCrc "IEND".toUTF8.toList [] = 0xAE426082 := by decide +kernel

end Png.Spec.Crc
