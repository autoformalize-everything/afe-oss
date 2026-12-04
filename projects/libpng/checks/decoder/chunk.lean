import Png.Decoder.Chunk
import Png.Spec.Quirks

/-! What task `libpng/decoder/chunk` provides. -/

open Png.Spec Png.Decoder.Chunk

#check @Chunk
#check (signature : List UInt8)
#check (parse : Quirks → List UInt8 → Option (List Chunk))

/-- IHDR (2x2 grey, 8 bits), one IDAT with a stored zlib stream, IEND: 74 bytes. -/
def minimal : List UInt8 :=
    [137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0,
     0, 0, 87, 221, 82, 248, 0, 0, 0, 17, 73, 68, 65, 84, 120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0,
     48, 64, 1, 118, 0, 161, 159, 112, 134, 228, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]

#guard signature == minimal.take 8
#guard (parse .strict minimal).map (·.map (fun c => (c.type, c.data.length, c.crcOk))) ==
  some [("IHDR".toUTF8.toList, 13, true), ("IDAT".toUTF8.toList, 17, true),
    ("IEND".toUTF8.toList, 0, true)]
#guard parse .strict minimal == parse .libpng minimal
#guard parse .strict (0 :: minimal.tail) == none
#guard parse .strict (minimal.take 73) == none
#guard parse .strict (minimal.take 66) == none
#guard parse .strict (minimal ++ [1, 2, 3]) == none
#guard (parse { Quirks.strict with ignoreTrailingData := true } (minimal ++ [1, 2, 3])).isSome
#guard parse .libpng (minimal ++ [1, 2, 3]) == parse .strict minimal
#guard (parse .strict (minimal.take 33 ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++
    minimal.drop 33)).isSome
#guard parse .libpng (minimal.take 33 ++ [0, 0, 0, 0, 0x74, 0x45, 0x73, 0x74, 0, 0, 0, 0] ++
    minimal.drop 33) == none
