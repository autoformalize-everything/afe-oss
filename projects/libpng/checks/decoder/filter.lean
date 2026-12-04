import Png.Decoder.Filter

/-! What task `libpng/decoder/filter` provides. -/

open Png.Decoder.Filter

#check (bytesPerPixel : Nat → Nat)
#check (paeth : Nat → Nat → Nat → Nat)
#check (unfilterRow : Nat → UInt8 → List UInt8 → List UInt8 → Option (List UInt8))
#check (unfilter : Nat → Nat → Nat → List UInt8 → Option (List (List UInt8)))

#guard bytesPerPixel 1 == 1 && bytesPerPixel 8 == 1 && bytesPerPixel 24 == 3 && bytesPerPixel 64 == 8
#guard paeth 5 5 5 == 5
#guard paeth 10 20 10 == 20
#guard paeth 20 10 10 == 20
#guard paeth 0 10 0 == 10
#guard unfilterRow 1 0 [0, 0, 0] [7, 8, 9] == some [7, 8, 9]
#guard unfilterRow 1 1 [0, 0, 0] [1, 1, 1] == some [1, 2, 3]
#guard unfilterRow 1 2 [1, 2, 3] [10, 20, 30] == some [11, 22, 33]
#guard unfilterRow 1 3 [10, 20] [2, 2] == some [7, 15]
#guard unfilterRow 1 4 [10, 20] [1, 1] == some [11, 21]
#guard unfilterRow 3 4 [1, 2, 3, 4, 5, 6] [1, 1, 1, 1, 1, 1] == some [2, 3, 4, 5, 6, 7]
#guard unfilterRow 1 1 [0, 0] [200, 100] == some [200, 44]
#guard unfilterRow 1 5 [0, 0] [1, 2] == none
#guard unfilter 1 2 2 [0, 16, 32, 0, 48, 64] == some [[16, 32], [48, 64]]
#guard unfilter 1 2 2 [1, 1, 1, 2, 1, 1] == some [[1, 2], [2, 3]]
#guard unfilter 1 2 2 [0, 16, 32, 0, 48] == none
#guard unfilter 1 2 2 [0, 16, 32, 5, 48, 64] == none
#guard unfilter 1 2 0 [] == some []
