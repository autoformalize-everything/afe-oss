import Png.Decoder.Crc
import Png.Spec.Crc

/-!
Unit tests of `Png.Decoder.Crc`: the check value of CRC-32, the CRCs of two chunks every PNG has,
the table's first and last entries, and agreement with `Png.Spec.Crc` on a few inputs.
-/

open Png.Decoder.Crc

-- The check value of CRC-32 (`png-3.md §5.5`).
#guard crc32 "123456789".toUTF8.toList == 0xCBF43926
#guard crc32 [] == 0
#guard crc32 [0] == 0xD202EF8D
-- The CRC of `IEND` with no data, and of the `IHDR` of a 2x2 8-bit greyscale image.
#guard chunkCrc "IEND".toUTF8.toList [] == 0xAE426082
#guard chunkCrc "IHDR".toUTF8.toList [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0] == 0x57DD52F8
-- The chunk CRC is over the type and the data, whichever way they are split.
#guard chunkCrc "IHD".toUTF8.toList ("R".toUTF8.toList ++ [1]) == chunkCrc "IHDR".toUTF8.toList [1]
#guard crcUpdate 0xFFFFFFFF ([1, 2, 3] ++ [4, 5]) ==
  crcUpdate (crcUpdate 0xFFFFFFFF [1, 2, 3]) [4, 5]
-- The table (`png-3.md §D`): 256 entries, the first is 0, the second the polynomial's
-- bit-reversed shift, the last the well-known `0x2D02EF8D`.
#guard crcTable.size == 256
#guard crcTable[0]! == 0
#guard crcTable[1]! == 0x77073096
#guard crcTable[255]! == 0x2D02EF8D
-- The same function as the bitwise spec on every single byte and on a longer run.
#guard (List.range 256).all fun n =>
  crc32 [n.toUInt8] == Png.Spec.Crc.crc32 [n.toUInt8]
#guard
  let run := (List.range 300).map Nat.toUInt8
  crc32 run == Png.Spec.Crc.crc32 run
