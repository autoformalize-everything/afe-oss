import Png.Decoder.Filter
import Png.Spec.Filter

/-! Unit tests of `Png.Decoder.Filter`: each filter type, the Paeth ties, the errors, and a
deterministic cross-check against `Png.Spec.Filter` on small generated inputs. -/

open Png.Decoder.Filter
#guard bytesPerPixel 1 == 1 && bytesPerPixel 4 == 1 && bytesPerPixel 8 == 1
#guard bytesPerPixel 16 == 2 && bytesPerPixel 24 == 3 && bytesPerPixel 32 == 4
#guard bytesPerPixel 48 == 6 && bytesPerPixel 64 == 8

-- Paeth: the nearest of a, b, c to a + b - c; ties a, then b, then c (`png-3.md §9.4`)
#guard paeth 5 5 5 == 5
#guard paeth 10 20 10 == 20
#guard paeth 20 10 10 == 20
#guard paeth 0 10 0 == 10
#guard paeth 0 3 1 == 3
#guard paeth 0 3 2 == 0
#guard paeth 3 0 1 == 3
#guard paeth 0 0 5 == 0
#guard paeth 255 255 0 == 255
#guard paeth 0 0 255 == 0
#guard paeth 255 0 255 == 0

-- each filter type, one byte per pixel
#guard unfilterRow 1 0 [0, 0, 0] [7, 8, 9] == some [7, 8, 9]
#guard unfilterRow 1 0 [9, 9, 9] [7, 8, 9] == some [7, 8, 9]
#guard unfilterRow 1 1 [0, 0, 0] [1, 1, 1] == some [1, 2, 3]
#guard unfilterRow 1 1 [9, 9, 9] [1, 1, 1] == some [1, 2, 3]
#guard unfilterRow 1 2 [1, 2, 3] [10, 20, 30] == some [11, 22, 33]
#guard unfilterRow 1 3 [10, 20] [2, 2] == some [7, 15]
#guard unfilterRow 1 3 [0, 0, 0] [1, 1, 1] == some [1, 1, 1]
#guard unfilterRow 1 4 [10, 20] [1, 1] == some [11, 21]
#guard unfilterRow 1 4 [0, 0, 0] [5, 5, 5] == some [5, 10, 15]

-- several bytes per pixel: `a` and `c` are one pixel back, the first pixel has zeros to the left
#guard unfilterRow 3 1 [0, 0, 0, 0, 0, 0] [1, 2, 3, 1, 1, 1] == some [1, 2, 3, 2, 3, 4]
#guard unfilterRow 3 3 [10, 20, 30, 40, 50, 60] [0, 0, 0, 0, 0, 0] == some [5, 10, 15, 22, 30, 37]
#guard unfilterRow 3 4 [1, 2, 3, 4, 5, 6] [1, 1, 1, 1, 1, 1] == some [2, 3, 4, 5, 6, 7]
#guard unfilterRow 2 1 [0, 0, 0, 0] [1, 2, 3, 4] == some [1, 2, 4, 6]

-- arithmetic modulo 256
#guard unfilterRow 1 1 [0, 0] [200, 100] == some [200, 44]
#guard unfilterRow 1 2 [200, 200] [100, 56] == some [44, 0]
#guard unfilterRow 1 3 [255, 255] [255, 255] == some [126, 189]

-- the empty row, and filter types above 4 (`png-3.md §13.1`; `pngpread.c:627`)
#guard unfilterRow 1 0 [] [] == some []
#guard unfilterRow 1 4 [] [] == some []
#guard unfilterRow 1 5 [0, 0] [1, 2] == none
#guard unfilterRow 1 5 [] [] == none
#guard unfilterRow 4 255 [0, 0, 0, 0] [1, 2, 3, 4] == none

-- whole images
#guard unfilter 1 2 2 [0, 16, 32, 0, 48, 64] == some [[16, 32], [48, 64]]
#guard unfilter 1 2 2 [1, 1, 1, 2, 1, 1] == some [[1, 2], [2, 3]]
#guard unfilter 1 2 3 [1, 1, 1, 2, 1, 1, 3, 2, 2] == some [[1, 2], [2, 3], [3, 5]]
#guard unfilter 2 4 2 [1, 1, 1, 1, 1, 2, 1, 1, 1, 1] == some [[1, 1, 2, 2], [2, 2, 3, 3]]
#guard unfilter 1 0 2 [0, 0] == some [[], []]
#guard unfilter 1 2 0 [] == some []

-- a data length that is not `rows * (1 + rowBytes)`, and a bad filter type in any row
#guard unfilter 1 2 2 [0, 16, 32, 0, 48] == none
#guard unfilter 1 2 2 [0, 16, 32, 0, 48, 64, 0] == none
#guard unfilter 1 2 2 [] == none
#guard unfilter 1 2 0 [0] == none
#guard unfilter 1 0 2 [0] == none
#guard unfilter 1 2 2 [0, 16, 32, 5, 48, 64] == none
#guard unfilter 1 2 2 [6, 16, 32, 0, 48, 64] == none

-- longer rows, in the accumulator and window loops
#guard unfilterRow 1 1 (List.replicate 1000 0) (List.replicate 1000 1) ==
  some ((List.range 1000).map fun i => UInt8.ofNat (i + 1))

/- Cross-check with the spec: a linear congruential stream of bytes, rows of 0 to 9 bytes with
`bpp` 1 to 4, every filter type 0 to 5, and whole images. -/
private def stream (seed n : Nat) : List UInt8 :=
  ((List.range n).foldl (fun (s, acc) _ =>
    let s' := (s * 1103515245 + 12345) % 2147483648
    (s', UInt8.ofNat (s' / 65536) :: acc)) (seed, [])).2

#guard (List.range 200).all fun i =>
  let bpp := i % 4 + 1
  let n := i % 10
  let ft := UInt8.ofNat (i % 6)
  let prior := stream (i + 1000) n
  let row := stream i n
  unfilterRow bpp ft prior row == Png.Spec.Filter.unfilterRow bpp ft prior row

#guard (List.range 200).all fun i =>
  let bpp := i % 4 + 1
  let rowBytes := i % 7
  let rows := i % 5
  let data := (stream i (rows * (1 + rowBytes))).map fun x => x % 6
  unfilter bpp rowBytes rows data == Png.Spec.Filter.unfilter bpp rowBytes rows data

#guard (List.range 200).all fun i =>
  paeth (i % 256) (i * 7 % 256) (i * 13 % 256) ==
    Png.Spec.Filter.paeth (i % 256) (i * 7 % 256) (i * 13 % 256)
