import Png.Spec.Crc

/-!
Unit tests of `Png.Spec.Crc`: the check value of CRC-32, the CRCs of two chunks every PNG has,
and the register split over a concatenation.
-/

open Png.Spec.Crc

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
