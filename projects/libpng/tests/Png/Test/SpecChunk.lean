import Png.Spec.Chunk

/-!
Unit tests of `Png.Spec.Chunk`: the 74-byte datastream of `checks/spec/chunk.lean` framed into its
three chunks, a bad signature, truncated chunks, a missing IEND, a length above 2^31 - 1, bad
types, a wrong CRC recorded and not judged, and each of the quirks `rejectReservedBit`,
`skipTypeCheckAfterIdat` and `ignoreTrailingData` in both directions.
-/

open Png.Spec Png.Spec.Chunk

/- IHDR (2x2 grey, 8 bits), one IDAT with a stored zlib stream, IEND: 74 bytes. -/
private def minimal : List UInt8 :=
  [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
   0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
   48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

/- A chunk with no data and a zero CRC field (so `crcOk` is `false`). -/
private def empty (type : List UInt8) : List UInt8 := [0, 0, 0, 0] ++ type ++ [0, 0, 0, 0]

/- `minimal` with `extra` between IHDR and IDAT (offset 33). -/
private def beforeIdat (extra : List UInt8) : List UInt8 :=
  minimal.take 33 ++ extra ++ minimal.drop 33

/- `minimal` with `extra` between IDAT and IEND (offset 62). -/
private def afterIdat (extra : List UInt8) : List UInt8 :=
  minimal.take 62 ++ extra ++ minimal.drop 62

/- The type, data length and CRC verdict of each chunk. -/
private def summary (r : Option (List Chunk)) : Option (List (List UInt8 × Nat × Bool)) :=
  r.map (·.map fun c => (c.type, c.data.length, c.crcOk))

private def ihdr : List UInt8 := "IHDR".toUTF8.toList
private def idat : List UInt8 := "IDAT".toUTF8.toList
private def iend : List UInt8 := "IEND".toUTF8.toList

-- The signature and the chunk names.
#guard minimal.length == 74
#guard signature == minimal.take 8
#guard IDAT == idat && IEND == iend
#guard getUint32 [0, 0, 0, 13] == 13 && getUint32 [0x7F, 0xFF, 0xFF, 0xFF] == uint31Max
#guard getUint32 [0xAE, 0x42, 0x60, 0x82] == 0xAE426082

-- The 74-byte datastream: three chunks, every CRC right, the same under both columns.
#guard summary (parse .strict minimal) == some [(ihdr, 13, true), (idat, 17, true), (iend, 0, true)]
#guard (parse .strict minimal).map (·.map (·.data)) ==
  some [minimal.drop 16 |>.take 13, minimal.drop 41 |>.take 17, []]
#guard parse .strict minimal == parse .libpng minimal

-- A bad signature: any of its eight bytes wrong, or too short to hold it.
#guard (List.range 8).all fun i =>
  parse .strict (minimal.set i 0) == none && parse .libpng (minimal.set i 0) == none
#guard parse .strict [] == none
#guard parse .strict signature == none
#guard parse .strict (minimal.take 7) == none

-- A truncated chunk: every proper prefix of the datastream is rejected, under both columns (the
-- input ending in a length, type, data or CRC field, or before an IEND chunk).
#guard (List.range 74).all fun n =>
  parse .strict (minimal.take n) == none && parse .libpng (minimal.take n) == none

-- A missing IEND: the datastream without its IEND chunk, and with IEND replaced by another chunk.
#guard parse .strict (minimal.take 62) == none
#guard parse .libpng (minimal.take 62) == none
#guard parse .strict (minimal.take 62 ++ empty "teSt".toUTF8.toList) == none
#guard parse .libpng (minimal.take 62 ++ empty "teSt".toUTF8.toList) == none

-- A length above 2^31 - 1 is rejected even with enough bytes behind it to look framed; under
-- `libpng` too, and right after IDAT too (`png_get_uint_31`).
#guard parse .strict (beforeIdat ([0x80, 0, 0, 0] ++ "teSt".toUTF8.toList)) == none
#guard parse .libpng (afterIdat ([0x80, 0, 0, 0] ++ "teSt".toUTF8.toList)) == none
#guard parse .libpng (afterIdat ([0xFF, 0xFF, 0xFF, 0xFF] ++ "teSt".toUTF8.toList)) == none

-- A wrong CRC is recorded, not judged: the IEND CRC changed, and the IDAT data changed.
#guard summary (parse .strict (minimal.take 73 ++ [0])) ==
  some [(ihdr, 13, true), (idat, 17, true), (iend, 0, false)]
#guard summary (parse .strict (minimal.set 50 0)) ==
  some [(ihdr, 13, true), (idat, 17, false), (iend, 0, true)]

-- Bytes that are not letters: rejected before IDAT under both columns.
#guard parse .strict (beforeIdat (empty "te1t".toUTF8.toList)) == none
#guard parse .libpng (beforeIdat (empty "te1t".toUTF8.toList)) == none
#guard parse .strict (beforeIdat (empty [0x74, 0x45, 0x5B, 0x74])) == none
#guard parse .strict (beforeIdat (empty [0x40, 0x45, 0x53, 0x74])) == none
#guard parse .strict (beforeIdat (empty [0x74, 0x45, 0x53, 0x7B])) == none
#guard parse .strict (beforeIdat (empty [0x74, 0x45, 0x53, 0xF4])) == none
-- Every letter, in every case, in every position, is accepted.
#guard ((List.range 26).map (·.toUInt8)).all fun i =>
  [0x41 + i, 0x61 + i].all fun b =>
    (parse .strict (beforeIdat (empty [b, b, b, b]))).isSome
#guard ((List.range 256).map (·.toUInt8)).all fun b =>
  isLetter b == ((0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A))

-- `rejectReservedBit`, off: a lower-case third letter (`tEst`) is accepted, the chunk recorded.
#guard summary (parse .strict (beforeIdat (empty "tEst".toUTF8.toList))) ==
  some [(ihdr, 13, true), ("tEst".toUTF8.toList, 0, false), (idat, 17, true), (iend, 0, true)]
#guard (parse { Quirks.libpng with rejectReservedBit := false }
  (beforeIdat (empty "tEst".toUTF8.toList))).isSome
-- `rejectReservedBit`, on: it is rejected, before IDAT, and before IHDR too.
#guard parse { Quirks.strict with rejectReservedBit := true }
  (beforeIdat (empty "tEst".toUTF8.toList)) == none
#guard parse .libpng (beforeIdat (empty "tEst".toUTF8.toList)) == none
#guard parse .libpng (minimal.take 8 ++ empty "tEst".toUTF8.toList ++ minimal.drop 8) == none
-- The check of `checks/spec/chunk.lean`: `tEst` (`0x74 0x45 0x73 0x74`) with a zero CRC.
#guard (parse .strict (beforeIdat [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0])).isSome
#guard parse .libpng (beforeIdat [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0]) == none
-- Upper-case third letters pass under `rejectReservedBit`, whatever the case of the others.
#guard (parse .libpng (beforeIdat (empty "teSt".toUTF8.toList))).isSome
#guard (parse .libpng (beforeIdat (empty "TEST".toUTF8.toList))).isSome
#guard (parse .libpng (beforeIdat (empty "teXT".toUTF8.toList))).isSome

-- `skipTypeCheckAfterIdat`, off: the chunk after IDAT with a digit (`te1t`) is rejected, and so
-- is one with the reserved bit set when `rejectReservedBit` is on.
#guard parse .strict (afterIdat (empty "te1t".toUTF8.toList)) == none
#guard parse { Quirks.libpng with skipTypeCheckAfterIdat := false }
  (afterIdat (empty "te1t".toUTF8.toList)) == none
#guard parse { Quirks.libpng with skipTypeCheckAfterIdat := false }
  (afterIdat (empty "tEst".toUTF8.toList)) == none
-- `skipTypeCheckAfterIdat`, on: both are accepted there, and recorded with their type.
#guard summary (parse { Quirks.strict with skipTypeCheckAfterIdat := true }
    (afterIdat (empty "te1t".toUTF8.toList))) ==
  some [(ihdr, 13, true), (idat, 17, true), ("te1t".toUTF8.toList, 0, false), (iend, 0, true)]
#guard (parse .libpng (afterIdat (empty "te1t".toUTF8.toList))).isSome
#guard (parse .libpng (afterIdat (empty "tEst".toUTF8.toList))).isSome
#guard (parse .libpng (afterIdat (empty [0, 0xFF, 0x20, 0x7F]))).isSome
-- Only the first chunk after the IDAT run: the second one is checked again.
#guard parse .libpng
  (afterIdat (empty "teSt".toUTF8.toList ++ empty "te1t".toUTF8.toList)) == none
#guard (parse .libpng
  (afterIdat (empty "te1t".toUTF8.toList ++ empty "teSt".toUTF8.toList))).isSome
-- After a run of two IDAT chunks (an empty second one), and after a late IDAT chunk.
#guard (parse .libpng (afterIdat (empty idat ++ empty "te1t".toUTF8.toList))).isSome
#guard (parse .libpng (afterIdat (empty "teSt".toUTF8.toList ++ empty idat ++
  empty "te1t".toUTF8.toList))).isSome
#guard parse .strict (afterIdat (empty idat ++ empty "te1t".toUTF8.toList)) == none
-- Not before IDAT: a chunk after IHDR is checked whatever the field says.
#guard parse .libpng (beforeIdat (empty "te1t".toUTF8.toList)) == none

-- `ignoreTrailingData`, off: any byte after IEND is rejected, even a whole valid chunk.
#guard parse .strict (minimal ++ [1, 2, 3]) == none
#guard parse .strict (minimal ++ [0]) == none
#guard parse .strict (minimal ++ minimal.drop 62) == none
#guard parse { Quirks.libpng with ignoreTrailingData := false } (minimal ++ [1, 2, 3]) == none
-- `ignoreTrailingData`, on: the bytes after IEND are dropped unread, even a second IEND, and the
-- chunks are those of the datastream without them.
#guard parse { Quirks.strict with ignoreTrailingData := true } (minimal ++ [1, 2, 3]) ==
  parse .strict minimal
#guard parse .libpng (minimal ++ [1, 2, 3]) == parse .strict minimal
#guard parse .libpng (minimal ++ minimal.drop 62) == parse .strict minimal
#guard parse .libpng (minimal ++ minimal) == parse .strict minimal

-- An IEND chunk with data is still the end: its data is framed by its length.
#guard summary (parse .strict (minimal.take 62 ++ [0, 0, 0, 1] ++ iend ++ [7, 0, 0, 0, 0])) ==
  some [(ihdr, 13, true), (idat, 17, true), (iend, 1, false)]
