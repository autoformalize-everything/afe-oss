import Png.Spec.Crc
import Png.Spec.Quirks

/-!
# PNG: signature, chunk layout and chunk names

How a datastream is framed into chunks: the eight bytes of the PNG signature (`png-3.md §5.2`),
then chunks, each a four-byte length, a four-byte type, the data and a four-byte CRC
(`png-3.md §5.3`), up to and including the first IEND chunk. `parse` returns the chunks, or `none`
when the datastream cannot be framed.

## What is checked here, and what is not

`parse` is `none` when

* the first eight bytes are not the signature (`png-3.md §5.2`, `png-3.md §15.3.1` item 1);
* a length, type, data or CRC field runs past the end of the input;
* a length is above 2^31 - 1 (`png-3.md §5.3`, `png-3.md §7.1`);
* a byte of a type is not an ASCII letter, `0x41`-`0x5A` or `0x61`-`0x7A` (`png-3.md §5.3`, whose
  naming conventions `png-3.md §5.4` builds on), or, with `Quirks.rejectReservedBit`, the third
  byte, which holds the reserved bit, is a lower-case letter;
* the input ends before an IEND chunk (`png-3.md §5.2`: the datastream ends with IEND);
* bytes follow the IEND chunk (`png-3.md §15.3.1` item 3), unless `Quirks.ignoreTrailingData`.

The CRC is *not* judged: `Chunk.crcOk` records whether the CRC field equals
`Png.Spec.Crc.chunkCrc` of the type and data, and `libpng/spec/sequence` decides what a wrong one
means (libpng's answer depends on the chunk, `Quirks.ignoreAncillaryCrc`). Which types are known,
how many of each there may be and where they stand is also `libpng/spec/sequence`'s: the only
check of a type here is that it is a well-formed name. A type is four bytes by construction.

## Quirks

* `rejectReservedBit`: `check_chunk_name` (`pngrutil.c:152-177`) folds the case of the first,
  second and fourth bytes only, so it rejects a lower-case third letter, and
  `png_read_chunk_header` makes that the error "bad header (invalid type)"
  (`pngrutil.c:213-215`). The standard says such a chunk is unknown, not an error
  (`png-3.md §13.5`, `png-3.md §15.3.3` item 7): with the field off a lower-case third letter
  is accepted.
* `skipTypeCheckAfterIdat`: in the progressive reader, `png_push_read_IDAT` reads the header of the
  chunk after an IDAT chunk itself (`pngpread.c:412-418`), and `png_push_read_chunk` does not read
  it again (`pngpread.c:194-199`), so that header never meets the check every other header gets
  in `png_read_chunk_header` (`pngrutil.c:214-215`). With the field on, the type of the chunk
  right after an IDAT chunk is not checked at all: neither for letters nor for the reserved bit.
  The chunks of a run of IDAT chunks after the first are IDAT, a valid type, so what the field
  changes is the first chunk after the run, as the task says; that holds after a late IDAT chunk
  too (`Quirks.ignoreLateIdat`), which puts the reader back in IDAT mode. The length of that chunk
  is still checked (`png_get_uint_31` at `pngpread.c:414`, `pngrutil.c:45-46`).
* `ignoreTrailingData`: after IEND the progressive reader enters its done mode
  (`pngpread.c:254`), in which it discards whatever input is left (`pngpread.c:133-137`).

The length limit is not a quirk: both readers read every length with `png_get_uint_31`, which is
the error "PNG unsigned integer out of range" above 2^31 - 1 (`pngrutil.c:45-46`; for the header
after IDAT, `pngpread.c:414`). Nor is input that ends early, as far as this module goes: the
progressive reader keeps the bytes and returns to wait for more (`PNG_PUSH_SAVE_BUFFER_IF_LT`,
`pngpread.c:30-32`), so it never reaches the end of the datastream (`png_push_have_end`,
`pngpread.c:255`), and `parse` is `none`.

## Choices

* Bytes are `List UInt8`, a type is the `List UInt8` of its four bytes and a length a `Nat`: the
  spec is about the bytes, and the C value `png_uint_32` is not the point.
* `chunks` is defined by well-founded recursion on the length of the input, the step being
  `readChunk`, which frames one chunk; `readChunk_length_lt` is the measure's decrease. The input
  of a recursive call is a suffix of the input, not a sublist that structural recursion sees, and
  a fuel argument would only have to be proved large enough in every proof about `parse`. Lean
  then gives `chunks.induct` for proofs. A well-founded definition does not reduce under `decide`,
  so the examples are `#guard`s, in `tests/Png/Test/SpecChunk.lean`.
* Whether a chunk follows an IDAT chunk is the `Bool` that `chunks` passes on, the only state that
  framing needs.
-/

namespace Png.Spec.Chunk

open Png.Spec.Crc

/-- The PNG signature, the first eight bytes of every PNG datastream (`png-3.md §5.2`):
`89 50 4E 47 0D 0A 1A 0A`. -/
def signature : List UInt8 := [0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A]

/-- The chunk type IDAT, the image data (`png-3.md §11.2.3`). -/
def IDAT : List UInt8 := [0x49, 0x44, 0x41, 0x54]

/-- The chunk type IEND, the end of the datastream (`png-3.md §11.2.4`). -/
def IEND : List UInt8 := [0x49, 0x45, 0x4E, 0x44]

/-- A chunk of a datastream as framed (`png-3.md §5.3`): its type (four bytes), its data, and
whether the CRC field after the data equals `Png.Spec.Crc.chunkCrc type data`. -/
structure Chunk where
  /-- The chunk type field: four bytes. -/
  type : List UInt8
  /-- The chunk data field, as many bytes as the length field says. -/
  data : List UInt8
  /-- Whether the CRC field equals the CRC of the type and data fields (`png-3.md §5.5`). -/
  crcOk : Bool
  deriving DecidableEq, Repr

/-- The value of a PNG four-byte unsigned integer (`png-3.md §7.1`): the bytes in network byte
order, the most significant first, as `png_get_uint_32` reads them. -/
def getUint32 (bytes : List UInt8) : Nat :=
  bytes.foldl (fun n b => n * 256 + b.toNat) 0

/-- The largest chunk length the standard allows, 2^31 - 1 (`png-3.md §5.3`), libpng's
`PNG_UINT_31_MAX`. -/
def uint31Max : Nat := 2 ^ 31 - 1

/-- A byte of a chunk type the standard allows: an upper-case or lower-case ASCII letter,
`0x41`-`0x5A` or `0x61`-`0x7A` (`png-3.md §5.3`). -/
def isLetter (b : UInt8) : Bool :=
  (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A)

/-- Whether the reserved bit of a chunk type is set: bit 5 of its third byte, a lower-case third
letter (`png-3.md §5.4`). -/
def reservedBit : List UInt8 → Bool
  | _ :: _ :: c :: _ => c &&& 0x20 != 0
  | _ => false

/-- Whether a chunk type passes the name check: each byte is a letter (`png-3.md §5.3`) and, under
`Quirks.rejectReservedBit`, the reserved bit is clear (libpng's `check_chunk_name`,
`pngrutil.c:152-177`). -/
def checkChunkName (q : Quirks) (type : List UInt8) : Bool :=
  type.all isLetter && !(q.rejectReservedBit && reservedBit type)

/-- The first chunk of `bytes` and the bytes after it, or `none` when it cannot be framed: a field
runs past the end, the length is above `uint31Max`, or (when `checkType`) the type fails
`checkChunkName`. -/
def readChunk (q : Quirks) (checkType : Bool) : List UInt8 → Option (Chunk × List UInt8)
  | l₀ :: l₁ :: l₂ :: l₃ :: t₀ :: t₁ :: t₂ :: t₃ :: rest =>
    let length := getUint32 [l₀, l₁, l₂, l₃]
    let type := [t₀, t₁, t₂, t₃]
    if uint31Max < length then none
    else if checkType && !checkChunkName q type then none
    else if rest.length < length + 4 then none
    else
      let data := rest.take length
      let crcOk := getUint32 ((rest.drop length).take 4) == (chunkCrc type data).toNat
      some ({ type, data, crcOk }, rest.drop (length + 4))
  | _ => none

/-- What follows a framed chunk is shorter than the input it was framed from. -/
theorem readChunk_length_lt {q : Quirks} {checkType : Bool} {bytes rest : List UInt8}
    {c : Chunk} (h : readChunk q checkType bytes = some (c, rest)) :
    rest.length < bytes.length := by
  match bytes, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: r, h =>
    simp only [readChunk] at h
    repeat (split at h; · simp at h)
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp only [List.length_drop, List.length_cons]
    omega

/-- The chunks of `bytes`, the datastream after the signature, up to and including the first
IEND chunk, or `none` when it cannot be framed. `afterIdat` says whether the chunk before was IDAT,
for `Quirks.skipTypeCheckAfterIdat`. -/
def chunks (q : Quirks) (afterIdat : Bool) (bytes : List UInt8) : Option (List Chunk) :=
  match hc : readChunk q (!(afterIdat && q.skipTypeCheckAfterIdat)) bytes with
  | none => none
  | some (c, rest) =>
    have : rest.length < bytes.length := readChunk_length_lt hc
    if c.type = IEND then
      if rest.isEmpty || q.ignoreTrailingData then some [c] else none
    else
      (chunks q (decide (c.type = IDAT)) rest).map (c :: ·)
termination_by bytes.length

/-- The chunks of a PNG datastream, from the one after the signature up to and including the first
IEND chunk (`png-3.md §5.1`), or `none` when the datastream cannot be framed: the signature is
wrong, a chunk is cut short or its length or type is invalid, there is no IEND chunk, or bytes
follow it and `q.ignoreTrailingData` is `false`. The CRCs are recorded, not judged. -/
def parse (q : Quirks) (bytes : List UInt8) : Option (List Chunk) :=
  if bytes.take 8 = signature then chunks q false (bytes.drop 8) else none

end Png.Spec.Chunk
