import Png.Decoder.Zlib
import Png.Spec.Quirks

/-! What task `libpng/decoder/zlib` provides. -/

open Png.Spec Png.Decoder.Zlib

#check @Status
#check @Inflated
#check (Inflate : Type)
#check (adler32 : List UInt8 → UInt32)
#check (stored : Inflate)
#check (decompress : Quirks → Inflate → Nat → List UInt8 → Option (List UInt8))

/-- `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 0)`: one stored block. -/
def z : List UInt8 :=
    [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]

#guard adler32 "Wikipedia".toUTF8.toList == 0x11E60398
#guard stored z == { out := [0, 16, 32, 0, 48, 64], used := 17, status := .streamEnd }
#guard (stored (    [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 18, 52, 86, 120])).status == .dataError
#guard (stored (z.take 10)) == { out := [0, 16, 32], used := 10, status := .needMore }
#guard (stored (z ++ [0])).used == 17
#guard decompress .strict stored 6 z == some [0, 16, 32, 0, 48, 64]
#guard decompress .strict stored 6 (z ++ [0]) == none
#guard decompress { Quirks.strict with allowTrailingIdatData := true } stored 6 (z ++ [0]) == some [0, 16, 32, 0, 48, 64]
#guard decompress .strict stored 6 (    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]) == none
#guard decompress { Quirks.strict with allowExtraImageData := true } stored 6
    (    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]) == some [0, 16, 32, 0, 48, 64]
#guard decompress .libpng stored 7 z == none
#guard decompress .libpng stored 6 (z.take 10) == none
