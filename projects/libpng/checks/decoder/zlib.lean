import Png.Decoder.Zlib
import Png.Spec.Quirks

/-!
What task `libpng/decoder/zlib` provides: the decoder's copy of `Png.Spec.Zlib` (`libpng/spec/zlib`
says what each definition means), under the same names. The examples follow `checks/spec/zlib.lean`'s
(the same datastreams, and the same values where both have one), with each quirk also switched on alone
from `Quirks.strict`.
-/

open Png.Spec Png.Decoder.Zlib

#check @Status
#check @Inflated
#check (Inflate : Type 1)
#check (Inflate.run : Inflate → List UInt8 → Nat → Inflated)
#check (Inflate.feed : Inflate → List (List UInt8 × Nat) → List Inflated)
#check (adler32 : List UInt8 → UInt32)
#check (stored : Inflate)
#check @After
#check (readImage : Inflate → List Nat → Nat → List (List UInt8) → Option (List UInt8 × After))
#check (decompress : Quirks → Inflate → List Nat → Nat → List (List UInt8) → Option (List UInt8))

/-- `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 0)`: one stored block. -/
def z : List UInt8 :=
    [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]
/-- The 2x2 grey image's rows and data. -/
def rows : List Nat := [3, 3]
/-- Its data. -/
def img : List UInt8 := [0, 16, 32, 0, 48, 64]

#guard adler32 "Wikipedia".toUTF8.toList == 0x11E60398
#guard stored.run z 100 == { out := img, used := 17, status := .streamEnd }
#guard stored.run z 3 == { out := [0, 16, 32], used := 10, status := .needMore }
#guard (stored.run (z.take 13 ++ [18, 52, 86, 120]) 100).status == .dataError
#guard (stored.run (z ++ [0]) 100).used == 17
#guard (stored.run [120, 1, 3, 0] 100).status == .dataError
#guard stored.feed [(z.take 10, 3), (z.drop 10, 100)] ==
  [{ out := [0, 16, 32], used := 10, status := .needMore },
   { out := [0, 48, 64], used := 7, status := .streamEnd }]

#guard decompress .strict stored rows 3 [z] == some img
#guard decompress .strict stored rows 3 [z.take 7, [], z.drop 7] == some img
#guard readImage stored rows 3 [z] == some (img, .streamEnd)
/- Unused bytes at the end of the final IDAT chunk (`png-3.md §11.2.3`): ignored by every `Quirks`,
also when the stream ends where the final IDAT begins. -/
#guard readImage stored rows 3 [z ++ [0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [0]] == some (img, .unused)
#guard decompress .strict stored rows 3 [z ++ [0]] == some img
#guard decompress .strict stored rows 3 [z, [0]] == some img
/- In an IDAT that another follows: `allowTrailingIdatData`. -/
#guard readImage stored rows 3 [z ++ [0], [0]] == some (img, .trailing)
#guard readImage stored rows 3 [z ++ [0], []] == some (img, .trailing)
#guard decompress .strict stored rows 3 [z ++ [0], [0]] == none
#guard decompress { Quirks.strict with allowTrailingIdatData := true } stored rows 3
    [z ++ [0], [0]] == some img
/-- Two bytes of output more than the image. -/
def zMore : List UInt8 :=
    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]
#guard readImage stored rows 3 [zMore] == some (img, .extra)
#guard decompress .strict stored rows 3 [zMore] == none
#guard decompress { Quirks.strict with allowExtraImageData := true } stored rows 3 [zMore] == some img
#guard readImage stored rows 3 [z.take 13, [1, 2, 3, 4]] == some (img, .error)
#guard decompress { Quirks.strict with ignoreZlibErrorAfterImage := true } stored rows 3
    [z.take 13, [1, 2, 3, 4]] == some img
#guard decompress .libpng stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
#guard readImage stored rows 3 [z.take 13] == some (img, .needMore)
#guard decompress .libpng stored rows 3 [z.take 13] == none
#guard decompress .libpng stored [3, 3, 3] 3 [z] == none

/-- `checks/spec/zlib.lean`'s toy inflate, over the decoder's types. -/
def eagerLoop : List UInt8 → Nat → Nat → List UInt8 → Inflated × Option UInt8
  | [], _, used, out => ({ out, used, status := .needMore }, none)
  | x :: rest, room, used, out =>
    if x = 0xFF then ({ out, used := used + 1, status := .streamEnd }, none)
    else if x = 0xFE then ({ out, used := used + 1, status := .dataError }, none)
    else if room = 0 then ({ out, used := used + 1, status := .needMore }, some x)
    else if x = 0xFD then ({ out, used := used + 1, status := .dataError }, none)
    else eagerLoop rest (room - 1) (used + 1) (out ++ [x])

/-- See `checks/spec/zlib.lean`. -/
def eager : Inflate where
  State := Option UInt8
  init := none
  step := fun held inp room =>
    match held with
    | none => eagerLoop inp room 0 []
    | some b =>
      if room = 0 then ({ out := [], used := 0, status := .needMore }, some b)
      else if b = 0xFD then ({ out := [], used := 0, status := .dataError }, none)
      else
        let r := eagerLoop inp (room - 1) 0 []
        ({ r.1 with out := b :: r.1.out }, r.2)

#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7]] == none
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7], [9]] == some [0, 1, 0, 2]
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [0xFE]] == none
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [9, 0xFE]] == some [0, 1, 5]
#guard readImage eager [2, 2] 2 [[0, 1, 0, 2, 0xFD, 9]] == some ([0, 1, 0, 2], .error)
#guard decompress .strict eager [2, 2] 2 [[0, 1], [0, 2, 0xFF]] == some [0, 1, 0, 2]
