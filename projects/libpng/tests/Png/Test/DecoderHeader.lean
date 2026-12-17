import Png.Decoder.Header
import Png.Decoder.Palette
import Png.Spec.Quirks

/-!
Unit tests of `Png.Decoder.Header` and `Png.Decoder.Palette`: every valid colour type and bit depth
pair and the invalid ones, the limits of the dimensions, the lengths of the chunk, and each of the
six quirks of the palette module in both directions.
-/

open Png.Spec Png.Decoder.Header Png.Decoder.Palette

/-- The IHDR data of a `w` by `h` image. -/
def ihdr (w h d c : Nat) (comp filt inter : UInt8 := 0) : List UInt8 :=
  [(w / 2 ^ 24).toUInt8, (w / 2 ^ 16).toUInt8, (w / 2 ^ 8).toUInt8, w.toUInt8,
   (h / 2 ^ 24).toUInt8, (h / 2 ^ 16).toUInt8, (h / 2 ^ 8).toUInt8, h.toUInt8,
   d.toUInt8, c.toUInt8, comp, filt, inter]

-- Table 12 of `png-3.md §11.2.1`: exactly these pairs are valid.
#guard (List.range 7).all fun c => (List.range 20).all fun d =>
  (parse (ihdr 1 1 d c)).isSome == (
    match c with
    | 0 => [1, 2, 4, 8, 16].contains d
    | 2 | 4 | 6 => [8, 16].contains d
    | 3 => [1, 2, 4, 8].contains d
    | _ => false)

-- The dimensions: 0 is invalid, 2 ^ 31 - 1 is the largest, 2 ^ 31 is too much (`png-3.md §7.1`).
#guard (parse (ihdr 0 1 8 0)).isNone
#guard (parse (ihdr 1 0 8 0)).isNone
#guard (parse (ihdr (2 ^ 31 - 1) (2 ^ 31 - 1) 8 0)).map (fun h => (h.width, h.height)) ==
  some (2 ^ 31 - 1, 2 ^ 31 - 1)
#guard (parse (ihdr (2 ^ 31) 1 8 0)).isNone
#guard (parse (ihdr 1 (2 ^ 31) 8 0)).isNone
#guard (parse (ihdr 0x01020304 0x05060708 8 2)).map (fun h => (h.width, h.height)) ==
  some (0x01020304, 0x05060708)

-- The methods.
#guard (parse (ihdr 1 1 8 0 1)).isNone
#guard (parse (ihdr 1 1 8 0 0 1)).isNone
#guard (parse (ihdr 1 1 8 0 0 0 1)).isSome
#guard (parse (ihdr 1 1 8 0 0 0 2)).isNone
#guard (parse (ihdr 1 1 8 0 0 0 255)).isNone

-- The length of the chunk.
#guard (parse []).isNone
#guard (parse ((ihdr 1 1 8 0).take 12)).isNone
#guard (parse (ihdr 1 1 8 0 ++ [0])).isNone

-- Channels, bits per pixel and the bytes of a scanline (`png-3.md §7.2`).
#guard [0, 2, 3, 4, 6].map (fun c => ((parse (ihdr 5 1 8 c)).map (·.channels)).getD 0) ==
  [1, 3, 1, 2, 4]
#guard [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (8, 2), (16, 2), (8, 3), (8, 4), (16, 6)].map
    (fun (d, c) => ((parse (ihdr 5 1 d c)).map (·.bitsPerPixel)).getD 0) ==
  [1, 2, 4, 8, 16, 24, 48, 8, 16, 64]
#guard [(1, 0, 8), (1, 0, 9), (2, 0, 3), (4, 0, 3), (16, 2, 3), (8, 6, 1), (8, 6, 0)].map
    (fun (d, c, w) => ((parse (ihdr 5 1 d c)).map (·.rowBytes w)).getD 99) ==
  [1, 2, 1, 2, 18, 4, 0]

section Palette

/-- A 2x1 indexed image of one bit a pixel. -/
def pal1 : Header :=
  { width := 2, height := 1, bitDepth := 1, colorType := 3, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }
/-- The same, greyscale at 8 bits. -/
def grey8 : Header := { pal1 with bitDepth := 8, colorType := 0 }
/-- The same, truecolour at 8 bits. -/
def rgb8 : Header := { pal1 with bitDepth := 8, colorType := 2 }

/-- The quirks with only `f` turned on. -/
def only (f : Quirks → Quirks) : Quirks := f .strict

/-- The bytes of `n` palette entries, all different. -/
def entries (n : Nat) : List UInt8 := (List.range (3 * n)).map (·.toUInt8)

-- PLTE: colour type 3 (`png-3.md §11.2.2`).
#guard plte .strict { pal1 with bitDepth := 8 } (entries 256) ==
  .keep ((List.range 256).map fun i => ((3 * i).toUInt8, (3 * i + 1).toUInt8, (3 * i + 2).toUInt8))
#guard plte .strict { pal1 with bitDepth := 2 } (entries 4) != .reject
#guard plte .strict { pal1 with bitDepth := 2 } (entries 5) == .reject
#guard plte .libpng { pal1 with bitDepth := 2 } (entries 5) == .keep (match plte .strict
  { pal1 with bitDepth := 2 } (entries 4) with | .keep a => a | _ => [])
#guard plte (only ({ · with truncatePalette := true })) pal1 (entries 3) ==
  plte .libpng pal1 (entries 3)
#guard plte .libpng { pal1 with bitDepth := 8 } (entries 257) == .reject
#guard plte .libpng pal1 (entries 3 ++ [0]) == .reject
#guard plte .strict pal1 [] == .reject
-- PLTE: greyscale, with and without alpha.
#guard plte .strict grey8 (entries 1) == .reject
#guard plte .libpng { grey8 with colorType := 4 } (entries 1) == .drop
#guard plte .libpng grey8 [] == .drop
#guard plte (only ({ · with ignorePlteInGrey := true })) grey8 [] == .drop
-- PLTE: truecolour.
#guard plte .strict rgb8 (entries 256) != .reject
#guard plte .strict rgb8 (entries 257) == .reject
#guard plte .libpng rgb8 (entries 257) == .drop
#guard plte .libpng { rgb8 with colorType := 6 } (entries 1 ++ [0, 0]) == .drop
#guard plte (only ({ · with ignoreInvalidPlteInRgb := true })) rgb8 (entries 2 ++ [0]) == .drop
#guard plte .strict { rgb8 with bitDepth := 16 } (entries 200) == plte .libpng rgb8 (entries 200)
#guard plte .strict rgb8 [] == .reject

-- tRNS, colour types 0 and 2: two bytes a sample, masked below 16 bits (`png-3.md §11.3.1.1`).
#guard trns .strict { grey8 with bitDepth := 1 } [] [0, 3] == .keep [0, 1]
#guard trns .strict { grey8 with bitDepth := 4 } [] [0xAB, 0xCD] == .keep [0, 0x0D]
#guard trns .strict grey8 [] [0xFF, 0xFF] == .keep [0, 0xFF]
#guard trns .strict { grey8 with bitDepth := 16 } [] [0xFF, 0xFF] == .keep [0xFF, 0xFF]
#guard trns .libpng { grey8 with bitDepth := 4 } [] [0xAB, 0xCD] == .keep [0xAB, 0xCD]
#guard trns (only ({ · with keepUnmaskedTrns := true })) grey8 [] [1, 5] == .keep [1, 5]
#guard trns .strict rgb8 [] [1, 2, 3, 4, 5, 6] == .keep [0, 2, 0, 4, 0, 6]
#guard trns .libpng rgb8 [] [1, 2, 3, 4, 5, 6] == .keep [1, 2, 3, 4, 5, 6]
#guard trns .strict { rgb8 with bitDepth := 16 } [] [1, 2, 3, 4, 5, 6] == .keep [1, 2, 3, 4, 5, 6]
#guard trns .strict grey8 [] [0, 5, 0] == .reject
#guard trns .libpng grey8 [] [] == .drop
#guard trns (only ({ · with ignoreInvalidTrns := true })) rgb8 [] [0, 1] == .drop
#guard trns .strict rgb8 [] [0, 1] == .reject
-- tRNS, colour type 3: 1 to the palette's length.
#guard trns .strict pal1 [(1, 2, 3)] [0] == .keep [0]
#guard trns .strict pal1 [(1, 2, 3)] [0, 0] == .reject
#guard trns .strict pal1 [(1, 2, 3)] [] == .reject
#guard trns .strict pal1 [] [0] == .reject
#guard trns .libpng pal1 [] [0] == .drop
-- tRNS, colour types 4 and 6.
#guard trns .strict { grey8 with colorType := 4 } [] [0, 5] == .reject
#guard trns .libpng { grey8 with colorType := 4 } [] [0, 5] == .drop

-- bKGD: the length, then the range of the samples (`png-3.md §11.3.4.1`).
#guard bkgd .strict pal1 [3] && !bkgd .strict pal1 [] && !bkgd .strict pal1 [0, 0]
#guard bkgd .strict grey8 [0, 5] && !bkgd .strict grey8 [5] && !bkgd .libpng grey8 [0, 5, 0]
#guard bkgd .strict { grey8 with colorType := 4 } [0, 5]
#guard !bkgd .libpng { grey8 with colorType := 4 } [0]
#guard bkgd .strict rgb8 [0, 1, 0, 2, 0, 3] && !bkgd .strict rgb8 [0, 1, 0, 2, 0]
#guard bkgd .strict { rgb8 with colorType := 6 } [0, 1, 0, 2, 0, 3]
#guard bkgd .libpng rgb8 [0, 1, 0, 2, 0, 3]
#guard bkgd .strict rgb8 [0, 1, 0, 2, 1, 3] && !bkgd .libpng rgb8 [0, 1, 0, 2, 1, 3]
#guard !bkgd (only ({ · with ignoreUnmaskedBkgd := true })) rgb8 [0, 1, 1, 2, 0, 3]
#guard bkgd .libpng { rgb8 with bitDepth := 16 } [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]
#guard bkgd .strict { grey8 with bitDepth := 4 } [0, 16]
#guard !bkgd .libpng { grey8 with bitDepth := 4 } [0, 16]
#guard bkgd .libpng { grey8 with bitDepth := 4 } [0, 15]
#guard !bkgd .libpng { grey8 with bitDepth := 4 } [1, 0]
#guard bkgd .libpng pal1 [255]

end Palette
