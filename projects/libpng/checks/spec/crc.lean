import Png.Spec.Crc

/-! What task `libpng/spec/crc` provides. -/

open Png.Spec.Crc

#check (crc32 : List UInt8 → UInt32)
#check (chunkCrc : List UInt8 → List UInt8 → UInt32)
#guard crc32 [] == 0
#guard crc32 "123456789".toUTF8.toList == 0xCBF43926
#guard chunkCrc "IEND".toUTF8.toList [] == 0xAE426082
#guard chunkCrc "IHDR".toUTF8.toList [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0] == 0x57DD52F8
