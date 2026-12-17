import Png.Spec.Header

/-! Unit tests of `Png.Spec.Header`: the valid combinations, and each way a header is invalid. -/

open Png.Spec Png.Spec.Header

/-- The 13 bytes of an IHDR chunk, from the five one-byte fields after a width and a height. -/
private def ihdr (w h : List UInt8) (d c m f i : UInt8) : List UInt8 := w ++ h ++ [d, c, m, f, i]

/-- The four-byte encoding of dimension 2. -/
private def two : List UInt8 := [0, 0, 0, 2]

-- Table 12 (`png-3.md §11.2.1`): every valid combination is accepted, every other rejected.
#guard (List.range 256).all fun c => (List.range 256).all fun d =>
  (parse (ihdr two two d.toUInt8 c.toUInt8 0 0 0)).isSome ==
    (match c with
     | 0 => d ∈ [1, 2, 4, 8, 16]
     | 2 => d ∈ [8, 16]
     | 3 => d ∈ [1, 2, 4, 8]
     | 4 => d ∈ [8, 16]
     | 6 => d ∈ [8, 16]
     | _ => false)

-- Boundary dimensions (`png-3.md §7.1`, `png-3.md §11.2.1`).
#guard (parse (ihdr [0, 0, 0, 0] two 8 0 0 0 0)).isNone
#guard (parse (ihdr two [0, 0, 0, 0] 8 0 0 0 0)).isNone
#guard (parse (ihdr [0x80, 0, 0, 0] two 8 0 0 0 0)).isNone
#guard (parse (ihdr two [0x80, 0, 0, 0] 8 0 0 0 0)).isNone
#guard (parse (ihdr [0xff, 0xff, 0xff, 0xff] two 8 0 0 0 0)).isNone
#guard (parse (ihdr two [0xff, 0xff, 0xff, 0xff] 8 0 0 0 0)).isNone
#guard (parse (ihdr [0x7f, 0xff, 0xff, 0xff] [0x7f, 0xff, 0xff, 0xff] 8 0 0 0 0)).map
    (fun h => (h.width, h.height)) == some (2 ^ 31 - 1, 2 ^ 31 - 1)
#guard (parse (ihdr [1, 2, 3, 4] [5, 6, 7, 8] 8 0 0 0 0)).map
    (fun h => (h.width, h.height)) == some (0x01020304, 0x05060708)

-- Compression, filter and interlace methods.
#guard (parse (ihdr two two 8 2 0 0 0)).isSome
#guard (parse (ihdr two two 8 2 0 0 1)).isSome
#guard (parse (ihdr two two 8 2 1 0 0)).isNone
#guard (parse (ihdr two two 8 2 0 1 0)).isNone
#guard (parse (ihdr two two 8 2 0 64 0)).isNone
#guard (parse (ihdr two two 8 2 0 0 2)).isNone
#guard (parse (ihdr two two 8 2 0 0 255)).isNone
#guard (parse (ihdr two two 8 2 255 0 0)).isNone

-- The length of the chunk: 12 and 14 bytes, and none.
#guard (parse (ihdr two two 8 0 0 0 0).dropLast).isNone
#guard (parse (ihdr two two 8 0 0 0 0 ++ [0])).isNone
#guard (parse []).isNone

-- IHDR fields and scanline sizes (`png-3.md §11.2.1`, `png-3.md §7.2`).
#guard (parse (ihdr two two 8 0 0 0 0)) ==
  some { width := 2, height := 2, bitDepth := 8, colorType := 0, compressionMethod := 0,
         filterMethod := 0, interlaceMethod := 0 }
#guard [(0, 1), (2, 3), (3, 1), (4, 2), (6, 4)].all fun (c, n) =>
  (parse (ihdr two two 8 c 0 0 0)).map Header.channels == some n
#guard (parse (ihdr two two 16 6 0 0 0)).map Header.bitsPerPixel == some 64
#guard (parse (ihdr two two 1 0 0 0 0)).map Header.bitsPerPixel == some 1
#guard (parse (ihdr two two 4 3 0 0 0)).map Header.bitsPerPixel == some 4
#guard (parse (ihdr two two 2 0 0 0 0)).map (fun h => [0, 1, 3, 4, 5, 8, 9].map h.rowBytes) ==
  some [0, 1, 1, 1, 2, 2, 3]
#guard (parse (ihdr two two 16 2 0 0 0)).map (fun h => h.rowBytes 5) == some 30
#guard (parse (ihdr two two 8 4 0 0 0)).map (fun h => h.rowBytes 7) == some 14
#guard (parse (ihdr two two 1 0 0 0 1)).map (fun h => h.rowBytes 17) == some 3
