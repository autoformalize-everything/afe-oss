import Png.Decoder.Header
import Png.Decoder.Palette
import Png.Spec.Quirks

/-! What task `libpng/decoder/header` provides. -/

open Png.Decoder.Header

#check @Header
#check (parse : List UInt8 → Option Header)
#check (Header.channels : Header → Nat)
#check (Header.bitsPerPixel : Header → Nat)
#check (Header.rowBytes : Header → Nat → Nat)

#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0]).map
    (fun h => (h.width, h.height, h.bitDepth, h.colorType)) == some (2, 2, 8, 0)
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 4, 2, 0, 0, 0]).isNone
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 16, 3, 0, 0, 0]).isNone
#guard (parse [0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0]).isNone
#guard (parse [0x80, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 0]).isNone
#guard (parse [0x7f, 0xff, 0xff, 0xff, 0, 0, 0, 1, 8, 0, 0, 0, 0]).isSome
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 1, 0, 0]).isNone
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 1, 0]).isNone
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 2]).isNone
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0]).isNone
#guard (parse [0, 0, 0, 2, 0, 0, 0, 2, 8, 6, 0, 0, 1]).map
    (fun h => (h.channels, h.bitsPerPixel, h.rowBytes 3, h.interlaceMethod)) == some (4, 32, 12, 1)
#guard (parse [0, 0, 0, 3, 0, 0, 0, 1, 2, 3, 0, 0, 0]).map (fun h => h.rowBytes 3) == some 1

open Png.Spec Png.Decoder.Header Png.Decoder.Palette

#check (Rgb : Type)
#check @Disposition
#check (plte : Quirks → Header → List UInt8 → Disposition (List Rgb))
#check (trns : Quirks → Header → List Rgb → List UInt8 → Disposition (List UInt8))
#check (bkgd : Quirks → Header → List UInt8 → Bool)
example : Rgb = (UInt8 × UInt8 × UInt8) := rfl

/-- Colour type 3, one bit per pixel. -/
def pal1 : Header :=
  { width := 2, height := 1, bitDepth := 1, colorType := 3, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }
def grey8 : Header := { pal1 with bitDepth := 8, colorType := 0 }
def rgb8 : Header := { pal1 with bitDepth := 8, colorType := 2 }

#guard plte .strict pal1 [255, 0, 0, 0, 255, 0] == .keep [(255, 0, 0), (0, 255, 0)]
#guard plte .strict pal1 [255, 0, 0, 0, 255, 0, 0, 0, 255] == .reject
#guard plte .libpng pal1 [255, 0, 0, 0, 255, 0, 0, 0, 255] == .keep [(255, 0, 0), (0, 255, 0)]
#guard plte .libpng pal1 [] == .reject
#guard plte .libpng pal1 [1, 2, 3, 4] == .reject
#guard plte .strict grey8 [1, 2, 3] == .reject
#guard plte .libpng grey8 [1, 2, 3] == .drop
#guard plte .strict rgb8 [1, 2, 3, 4] == .reject
#guard plte .libpng rgb8 [1, 2, 3, 4] == .drop
#guard plte .libpng rgb8 [1, 2, 3] == .keep [(1, 2, 3)]
#guard plte .libpng rgb8 [] == .reject

#guard trns .strict grey8 [] [0, 5] == .keep [0, 5]
#guard trns .strict grey8 [] [1, 5] == .keep [0, 5]
#guard trns .libpng grey8 [] [1, 5] == .keep [1, 5]
#guard trns .strict { grey8 with bitDepth := 16 } [] [1, 5] == .keep [1, 5]
#guard trns .strict grey8 [] [7] == .reject
#guard trns .libpng grey8 [] [7] == .drop
#guard trns .strict rgb8 [] [0, 1, 0, 2, 0, 3] == .keep [0, 1, 0, 2, 0, 3]
#guard trns .libpng { rgb8 with colorType := 6 } [] [0, 1, 0, 2, 0, 3] == .drop
#guard trns .strict pal1 [(1, 2, 3), (4, 5, 6)] [128] == .keep [128]
#guard trns .strict pal1 [(1, 2, 3), (4, 5, 6)] [128, 7, 9] == .reject
#guard trns .libpng pal1 [(1, 2, 3), (4, 5, 6)] [128, 7, 9] == .drop
#guard trns .libpng pal1 [(1, 2, 3), (4, 5, 6)] [] == .drop

#guard bkgd .strict rgb8 [1, 5, 0, 0, 0, 0]
#guard !bkgd .libpng rgb8 [1, 5, 0, 0, 0, 0]
#guard bkgd .libpng rgb8 [0, 5, 0, 0, 0, 0]
#guard !bkgd .libpng rgb8 [0, 5]
#guard !bkgd .libpng { grey8 with bitDepth := 4 } [0, 16]
#guard bkgd .strict { grey8 with bitDepth := 4 } [0, 16]
