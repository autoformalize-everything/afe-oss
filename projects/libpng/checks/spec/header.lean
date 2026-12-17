import Png.Spec.Header

/-! What task `libpng/spec/header` provides. -/

open Png.Spec Png.Spec.Header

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
