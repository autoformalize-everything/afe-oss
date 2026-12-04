import Png.Spec.Quirks
import Png.Decoder.Crc

/-!
# PNG decoder: the signature, the chunk layout and the chunk names

The framing of a datastream as a decoder reads it: the eight-byte signature (`png-3.md §5.2`), then
chunks, each a four-byte length, a four-byte type, the data and a four-byte CRC (`png-3.md §5.3`),
up to and including the first `IEND` chunk (`png-3.md §11.2.4`). `Chunk`, `signature` and `parse`
have the names and types of `Png.Spec.Chunk`, and `libpng/proofs/chunk` proves `parse` agrees with
`Png.Spec.Chunk.parse` for every `Quirks`; nothing is proved here. The CRC of a chunk is
`Png.Decoder.Crc.chunkCrc` (`png-3.md §5.3`, `png-3.md §5.5`), and it is recorded in `crcOk`, not
judged: what a wrong one means is for the module that reads the chunks in order.

## What `parse` rejects (`none`)

* a signature other than the eight bytes of `png-3.md §5.2`;
* a length, type, data or CRC field that runs past the end of the input;
* a length above `2 ^ 31 - 1` (`png-3.md §5.3`: the length is a PNG four-byte integer, which is
  limited to `0 .. 2 ^ 31 - 1`, `png-3.md §7.1`);
* a type with a byte that is not an ASCII letter, `A` to `Z` or `a` to `z` (`png-3.md §5.4`);
* with `q.rejectReservedBit`, a type whose third letter is lower case (`png-3.md §5.4`: the third
  letter is the reserved bit, set when the letter is lower case; without the quirk the chunk is
  treated as any other unknown chunk, `png-3.md §13.5`);
* an input that ends before an `IEND` chunk, and bytes after the `IEND` chunk unless
  `q.ignoreTrailingData` (`png-3.md §15.3.1`: `IEND` is the last chunk).

`q.skipTypeCheckAfterIdat` exempts one chunk from every type check: the first one after a run of
one or more `IDAT` chunks. Its length is still checked.

## Choices

* A length field is never trusted to size anything. Before the data is copied, `hasAtLeast` walks
  as far along the input as the data and the CRC are long, and stops at the end of the input: a
  chunk that claims `2 ^ 31 - 1` bytes in a 20-byte input is a truncation after 20 steps, and
  nothing is built. Only then does `splitAt` copy the data, once, into a list as long as the
  length.
* The loop is tail recursive, with the chunks found so far in an accumulator in reverse. It takes
  fuel, the length of the input, because the rest of the input after a chunk is not a structural
  part of what was read; every chunk takes at least 12 bytes, so the fuel never runs out before the
  input does.
* The last chunk is `IEND` by its type bytes, whether or not its type was checked.
-/

namespace Png.Decoder.Chunk

open Png.Spec (Quirks)

/-- A chunk of a datastream (`png-3.md §5.3`): its four type bytes, its data, and whether the CRC
stored after the data is the CRC of the type and the data (`png-3.md §5.5`). The length field is the
length of `data`. -/
structure Chunk where
  /-- The four bytes of the chunk type (`png-3.md §5.4`). -/
  type : List UInt8
  /-- The chunk data field: as many bytes as the length field says. -/
  data : List UInt8
  /-- Whether the stored CRC equals `Png.Decoder.Crc.chunkCrc type data`. -/
  crcOk : Bool
  deriving DecidableEq, Repr

/-- The eight bytes that begin every PNG datastream (`png-3.md §5.2`): 137, `PNG`, a carriage
return, a line feed, a substitute character and a line feed. -/
def signature : List UInt8 := [137, 80, 78, 71, 13, 10, 26, 10]

/-- The type of the chunk that ends a datastream: `IEND` (`png-3.md §11.2.4`,
`png-3.md §15.3.1`). -/
def iendType : List UInt8 := [73, 69, 78, 68]

/-- The type of an image data chunk: `IDAT` (`png-3.md §11.2.3`). -/
def idatType : List UInt8 := [73, 68, 65, 84]

/-- The number a PNG four-byte integer spells, most significant byte first (`png-3.md §7.1`). -/
def uint32 (a b c d : UInt8) : Nat :=
  a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat

/-- The largest value of a length field: `2 ^ 31 - 1` (`png-3.md §5.3`, `png-3.md §7.1`). -/
def maxLength : Nat := 2147483647

/-- A byte that is an ASCII letter, `A` to `Z` or `a` to `z` (`png-3.md §5.4`). -/
def isLetter (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- Whether four type bytes are a valid chunk type: all four are letters (`png-3.md §5.4`), and,
under `q.rejectReservedBit`, the third is upper case, the reserved bit being 0 (`png-3.md §5.4`). -/
def typeOk (q : Quirks) (a b c d : UInt8) : Bool :=
  isLetter a && isLetter b && isLetter c && isLetter d && !(q.rejectReservedBit && 97 ≤ c)

/-- Whether the input has at least `n` more bytes, found by walking at most `n` steps along it: the
test that a length field's claim is backed by bytes, before anything is built for it. -/
def hasAtLeast : Nat → List UInt8 → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: t => hasAtLeast n t

/-- The first `n` bytes of the input, in order, and the rest, with the bytes taken so far in `acc`
in reverse. The input has at least `n` bytes when this is called (`hasAtLeast`). -/
def splitAt : Nat → List UInt8 → List UInt8 → List UInt8 × List UInt8
  | 0, l, acc => (acc.reverse, l)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: t, acc => splitAt n t (b :: acc)

/-- The input after the signature: `none` when it does not begin with `sig`. -/
def dropSignature : List UInt8 → List UInt8 → Option (List UInt8)
  | [], l => some l
  | _ :: _, [] => none
  | s :: ss, b :: t => if s == b then dropSignature ss t else none

/-- The chunks of the input, after the signature: the loop of `parse`. `afterIdat` says the chunk
before was an `IDAT` chunk, `acc` has the chunks read so far, last first, and `fuel` is an upper
bound on the number of chunks left (the input's length). -/
def chunks (q : Quirks) : Nat → Bool → List Chunk → List UInt8 → Option (List Chunk)
  | 0, _, _, _ => none
  | fuel + 1, afterIdat, acc, l0 :: l1 :: l2 :: l3 :: t0 :: t1 :: t2 :: t3 :: rest =>
    let length := uint32 l0 l1 l2 l3
    if maxLength < length then none
    else if !(afterIdat && q.skipTypeCheckAfterIdat) && !typeOk q t0 t1 t2 t3 then none
    else if !hasAtLeast (length + 4) rest then none
    else
      match splitAt length rest [] with
      | (data, c0 :: c1 :: c2 :: c3 :: rest') =>
        let type := [t0, t1, t2, t3]
        let stored := (uint32 c0 c1 c2 c3).toUInt32
        let chunk : Chunk := { type, data, crcOk := Png.Decoder.Crc.chunkCrc type data == stored }
        if type == iendType then
          if rest'.isEmpty || q.ignoreTrailingData then some (chunk :: acc).reverse else none
        else chunks q fuel (type == idatType) (chunk :: acc) rest'
      | _ => none
  | _ + 1, _, _, _ => none

/-- The chunks of a datastream, up to and including the first `IEND` (`png-3.md §5.2`-`§5.5`):
`none` when it cannot be framed, as the module doc lists. The CRC is not judged: `crcOk` records
it. -/
def parse (q : Quirks) (bytes : List UInt8) : Option (List Chunk) :=
  match dropSignature signature bytes with
  | none => none
  | some rest => chunks q bytes.length false [] rest

end Png.Decoder.Chunk
