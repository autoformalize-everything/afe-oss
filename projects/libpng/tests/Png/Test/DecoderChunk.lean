import Png.Decoder.Chunk
import Png.Spec.Quirks

/-!
Unit tests of `Png.Decoder.Chunk`: the 74-byte datastream of `checks/decoder/chunk.lean`, each
rejection of `parse` and each of its three quirks in both directions, and a length that claims far
more bytes than there are.
-/

open Png.Spec Png.Decoder.Chunk

/-- IHDR (2x2 grey, 8 bits), one IDAT with a stored zlib stream, IEND: 74 bytes. -/
def minimal : List UInt8 :=
    [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
     0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
     48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

/-- The first 33 bytes of `minimal`: the signature and the IHDR chunk. -/
def head : List UInt8 := minimal.take 33

/-- The IDAT chunk and the IEND chunk of `minimal`. -/
def tail : List UInt8 := minimal.drop 33

/-- An empty chunk of the given type, with the CRC field `crc`. -/
def empty (type : List UInt8) (crc : List UInt8 := [0, 0, 0, 0]) : List UInt8 :=
  [0, 0, 0, 0] ++ type ++ crc

/-- The types of the chunks `parse` finds. -/
def types (q : Quirks) (b : List UInt8) : Option (List (List UInt8)) :=
  (parse q b).map (·.map (·.type))

-- The signature and the framing of the check's datastream.
#guard signature == minimal.take 8
#guard signature.length == 8
#guard (parse .strict minimal).map (·.map (fun c => (c.type, c.data.length, c.crcOk))) ==
  some [("IHDR".toUTF8.toList, 13, true), ("IDAT".toUTF8.toList, 17, true),
    ("IEND".toUTF8.toList, 0, true)]
#guard (parse .strict minimal).map (·.map (·.data)) ==
  some [minimal.drop 16 |>.take 13, minimal.drop 41 |>.take 17, []]
#guard parse .strict minimal == parse .libpng minimal
-- A datastream that is only a signature and an IEND chunk.
#guard types .strict (signature ++ [0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]) ==
  some ["IEND".toUTF8.toList]

-- The signature: wrong in one byte, short, empty.
#guard parse .strict (0 :: minimal.tail) == none
#guard parse .strict (minimal.take 7) == none
#guard parse .strict (minimal.take 8) == none
#guard parse .strict [] == none
#guard parse .libpng (137 :: 80 :: 78 :: 71 :: 13 :: 10 :: 26 :: 11 :: minimal.drop 8) == none

-- Truncation: every proper prefix of the datastream is rejected, whatever the quirks.
#guard (List.range 74).all fun n => parse .strict (minimal.take n) == none
#guard (List.range 74).all fun n => parse .libpng (minimal.take n) == none
-- Without an IEND chunk.
#guard parse .strict (minimal.take 62) == none
#guard types .strict (minimal.take 62 ++ empty "IEND".toUTF8.toList [174, 66, 96, 130]) ==
  some ["IHDR".toUTF8.toList, "IDAT".toUTF8.toList, "IEND".toUTF8.toList]

-- A length above 2 ^ 31 - 1 is rejected, 2 ^ 31 - 1 itself is a truncation here; neither builds
-- anything in proportion to the length.
#guard parse .strict (signature ++ [0x80, 0, 0, 0, 73, 72, 68, 82] ++ List.replicate 20 0) == none
#guard parse .libpng (signature ++ [0xFF, 0xFF, 0xFF, 0xFF, 73, 72, 68, 82] ++
  List.replicate 20 0) == none
#guard parse .strict (signature ++ [0x7F, 0xFF, 0xFF, 0xFF, 73, 72, 68, 82] ++
  List.replicate 20 0) == none
#guard parse .libpng (signature ++ [0x7F, 0xFF, 0xFF, 0xFF, 73, 72, 68, 82] ++
  List.replicate 20 0) == none

-- The trailing bytes after IEND: an error unless `ignoreTrailingData`.
#guard parse .strict (minimal ++ [1, 2, 3]) == none
#guard parse .strict (minimal ++ [0]) == none
#guard (parse { Quirks.strict with ignoreTrailingData := true } (minimal ++ [1, 2, 3])).isSome
#guard parse .libpng (minimal ++ [1, 2, 3]) == parse .strict minimal
-- Bytes that follow the first IEND are never read, a second IEND included.
#guard parse .libpng (minimal ++ minimal) == parse .strict minimal
#guard parse .strict (minimal ++ minimal) == none

-- The CRC is recorded, not judged.
#guard (parse .strict (minimal.take 70 ++ [0, 0, 0, 0])).map (·.map (·.crcOk)) ==
  some [true, true, false]
#guard (parse .strict (minimal.take 29 ++ [0, 0, 0, 0] ++ minimal.drop 33)).map (·.map (·.crcOk)) ==
  some [false, true, true]

-- The chunk type: a byte that is not a letter, `@` and `[` and `` ` `` and `{` being just outside.
#guard parse .strict (head ++ empty [0x74, 0x45, 0x73, 0x31] ++ tail) == none
#guard parse .libpng (head ++ empty [0x40, 0x45, 0x73, 0x54] ++ tail) == none
#guard parse .strict (head ++ empty [0x74, 0x5B, 0x73, 0x54] ++ tail) == none
#guard parse .strict (head ++ empty [0x74, 0x45, 0x60, 0x54] ++ tail) == none
#guard parse .strict (head ++ empty [0x74, 0x45, 0x73, 0x7B] ++ tail) == none
#guard parse .strict (head ++ empty [0, 0, 0, 0] ++ tail) == none
#guard parse .strict (head ++ empty [0xC1, 0x45, 0x73, 0x54] ++ tail) == none
#guard (parse .strict (head ++ empty [0x41, 0x5A, 0x61, 0x7A] ++ tail)).isSome
-- A lower-case third letter: unknown under the standard, rejected by `rejectReservedBit`.
#guard (parse .strict (head ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++ tail)).isSome
#guard parse .libpng (head ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++ tail) == none
#guard parse { Quirks.strict with rejectReservedBit := true }
  (head ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++ tail) == none
#guard (parse { Quirks.libpng with rejectReservedBit := false }
  (head ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++ tail)).isSome
-- An upper-case third letter is fine for both.
#guard (parse .libpng (head ++ empty "teSt".toUTF8.toList ++ tail)).isSome
-- The type of the IHDR chunk itself is checked too.
#guard parse .libpng (minimal.take 12 ++ [73, 72, 100, 82] ++ minimal.drop 16) == none

-- `skipTypeCheckAfterIdat`: the first chunk after the IDAT run needs no valid type.
/-- The datastream of `minimal` with a chunk of type `t` between the IDAT and the IEND chunks. -/
def afterIdat (t : List UInt8) : List UInt8 := minimal.take 62 ++ empty t ++ minimal.drop 62
#guard (parse .strict (afterIdat "teSt".toUTF8.toList)).isSome
#guard (parse .libpng (afterIdat "teSt".toUTF8.toList)).isSome
#guard parse .strict (afterIdat [0x74, 0x45, 0x73, 0x31]) == none
#guard types .libpng (afterIdat [0x74, 0x45, 0x73, 0x31]) ==
  some ["IHDR".toUTF8.toList, "IDAT".toUTF8.toList, [0x74, 0x45, 0x73, 0x31],
    "IEND".toUTF8.toList]
#guard (parse { Quirks.strict with skipTypeCheckAfterIdat := true }
  (afterIdat [0, 1, 2, 3])).isSome
#guard parse { Quirks.libpng with skipTypeCheckAfterIdat := false } (afterIdat [0, 1, 2, 3]) == none
-- Only that one chunk is exempt: the next one is checked again.
#guard parse .libpng (minimal.take 62 ++ empty [0, 1, 2, 3] ++ empty [0, 1, 2, 3] ++
  minimal.drop 62) == none
-- The chunk before the IDAT chunk is not exempt, nor is any chunk after another kind of chunk.
#guard parse .libpng (head ++ empty [0, 1, 2, 3] ++ tail) == none
#guard parse .libpng (minimal.take 62 ++ empty "teSt".toUTF8.toList ++ empty [0, 1, 2, 3] ++
  minimal.drop 62) == none
-- A second run of IDAT chunks exempts the chunk after it as well.
#guard (parse .libpng (minimal.take 62 ++ empty "teSt".toUTF8.toList ++ minimal.drop 33)).isSome
#guard (parse .libpng (minimal.take 62 ++ empty "tESt".toUTF8.toList ++ minimal.drop 62)).isSome
-- The IEND chunk right after the IDAT chunks is the same either way, and the exemption does not
-- reach the length: a length above 2 ^ 31 - 1 is rejected there too.
#guard parse .libpng (minimal.take 62 ++ [0x80, 0, 0, 0, 0, 1, 2, 3] ++ List.replicate 20 0) == none
-- A chunk with data and a wrong-sized stored CRC are framed by the length alone.
#guard (parse .libpng (minimal.take 62 ++ [0, 0, 0, 2, 0, 1, 2, 3, 9, 9, 1, 1, 1, 1] ++
  minimal.drop 62)).map (·.map (·.data)) ==
  some [minimal.drop 16 |>.take 13, minimal.drop 41 |>.take 17, [9, 9], []]
