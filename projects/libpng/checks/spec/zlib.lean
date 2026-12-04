import Png.Spec.Zlib

/-!
What task `libpng/spec/zlib` provides: the abstract inflate the spec is stated over (zlib's
`inflate(strm, Z_SYNC_FLUSH)`: one call with this input and this much room for output, behind a state),
a reference for zlib streams of stored blocks, libpng's reading of the IDAT data (`readImage`) and
`decompress`: what the IDAT data stands for under the standard and under each `Quirks`. On streams of
stored blocks the `stored` numbers are what zlib 1.2.13 returns for the same calls (`checks/oracle/zlib.lean`);
a compressed block (`[120, 1, 3, 0]`) is `dataError` there by design. The datastreams of the `stored`
examples of `decompress` were run through libpng 1.6.59's progressive reader, whole input in one
`png_process_data` call (`docs/PLAN.md`, section 3), and `Quirks.libpng` gives its outcome on each.
`Quirks.strict` ignores the unused bytes at the end of the final IDAT chunk, as `png-3.md §11.2.3` says a
decoder should (`.unused`); unused bytes anywhere else after the stream's end (`.trailing`) are
`allowTrailingIdatData`'s.
-/

open Png.Spec Png.Spec.Zlib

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

/-- `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 0)`: one stored block, the 2x2 grey image's data. -/
def z : List UInt8 :=
    [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]

#guard adler32 "Wikipedia".toUTF8.toList == 0x11E60398

/- One call on a new stream, and two. -/
#guard stored.run z 100 == { out := [0, 16, 32, 0, 48, 64], used := 17, status := .streamEnd }
#guard stored.run z 6 == { out := [0, 16, 32, 0, 48, 64], used := 17, status := .streamEnd }
#guard stored.run z 3 == { out := [0, 16, 32], used := 10, status := .needMore }
#guard stored.run (z.take 15) 100 ==
  { out := [0, 16, 32, 0, 48, 64], used := 15, status := .needMore }
#guard (stored.run (z.take 13 ++ [18, 52, 86, 120]) 100).status == .dataError
#guard (stored.run (z ++ [9]) 100).used == 17
#guard (stored.run [120, 0, 1, 0, 0, 255, 255] 100).status == .dataError
#guard (stored.run [120, 1, 1, 6, 0, 0, 0] 100).status == .dataError
#guard (stored.run [120, 1, 3, 0] 100).status == .dataError
#guard stored.feed [(z.take 10, 3), (z.drop 10, 100)] ==
  [{ out := [0, 16, 32], used := 10, status := .needMore },
   { out := [0, 48, 64], used := 7, status := .streamEnd }]

/-- The 2x2 grey image: two scanlines of three bytes (filter byte, two samples). -/
def rows : List Nat := [3, 3]
/-- Its data. -/
def img : List UInt8 := [0, 16, 32, 0, 48, 64]

/- The standard: one zlib stream that ends with exactly the image data; split into IDATs at will
(`png-3.md §10.2`). -/
#guard decompress .strict stored rows 3 [z] == some img
#guard decompress .strict stored rows 3 [z.take 7, [], z.drop 7] == some img
#guard decompress .libpng stored rows 3 [z] == some img
#guard readImage stored rows 3 [z] == some (img, .streamEnd)
#guard readImage stored rows 3 [z, []] == some (img, .streamEnd)
#guard decompress .strict stored [3, 3, 3] 3 [z] == none

/- Unused bytes at the end of the final IDAT chunk (`png-3.md §11.2.3`: "A decoder should ignore these
trailing bytes"): `.unused`, and `Quirks.strict` ignores them. The stream may also end where the final
IDAT begins, so that this IDAT holds only unused bytes. -/
#guard readImage stored rows 3 [z ++ [0]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 13, z.drop 13 ++ [0, 0, 0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [], [0]] == some (img, .unused)
#guard [[z ++ [0]], [z ++ [0, 0, 0]], [z.take 13, z.drop 13 ++ [0, 0, 0]], [z, [0]], [z, [], [0]]].all
  (fun d => decompress .strict stored rows 3 d == some img)
#guard decompress .libpng stored rows 3 [z ++ [0]] == some img

/- Unused bytes in an IDAT that another IDAT follows (`allowTrailingIdatData`; `png-3.md §11.2.3` speaks
of the final IDAT chunk only): `.trailing`, here with the stream's end before the last IDAT begins. The
final IDAT being empty does not make the bytes before it the final chunk's. -/
#guard readImage stored rows 3 [z ++ [0], [0]] == some (img, .trailing)
#guard readImage stored rows 3 [z ++ [0], []] == some (img, .trailing)
#guard readImage stored rows 3 [z, [0], [0]] == some (img, .trailing)
#guard readImage stored rows 3 [z, [0], []] == some (img, .trailing)
#guard decompress .libpng stored rows 3 [z ++ [0], [0]] == some img
#guard decompress .strict stored rows 3 [z ++ [0], [0]] == none
#guard decompress { Quirks.libpng with allowTrailingIdatData := false } stored rows 3
    [z ++ [0], [0]] == none
#guard decompress { Quirks.strict with allowTrailingIdatData := true } stored rows 3
    [z ++ [0], [0]] == some img

/- Two bytes of output more than the image (`allowExtraImageData`). -/
def zMore : List UInt8 :=
    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]
#guard readImage stored rows 3 [zMore] == some (img, .extra)
#guard decompress .libpng stored rows 3 [zMore] == some img
#guard decompress { Quirks.libpng with allowExtraImageData := false } stored rows 3 [zMore] == none

/- A wrong Adler-32 alone in a second IDAT: libpng warns "Truncated compressed data in IDAT" and keeps
the image (`ignoreZlibErrorAfterImage`). -/
#guard readImage stored rows 3 [z.take 13, [1, 2, 3, 4]] == some (img, .error)
#guard decompress .libpng stored rows 3 [z.take 13, [1, 2, 3, 4]] == some img
#guard decompress .strict stored rows 3 [z.take 13, [1, 2, 3, 4]] == none
#guard decompress { Quirks.libpng with ignoreZlibErrorAfterImage := false } stored rows 3
    [z.take 13, [1, 2, 3, 4]] == none
/- The same with the image's block not final and a block of type 3 in the second IDAT. -/
#guard decompress .libpng stored rows 3 [[120, 1, 0, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64], [7]] ==
  some img
/- The wrong Adler-32 in the IDAT that completes the image: the call that writes the last row also
meets the error, and libpng drops that row ("IDAT: ADLER32 checksum mismatch"): no `Quirks` keeps it. -/
#guard readImage stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
#guard decompress .libpng stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
/- No Adler-32 at all: libpng's "Not enough compressed data". -/
#guard readImage stored rows 3 [z.take 13] == some (img, .needMore)
#guard decompress .libpng stored rows 3 [z.take 13] == none
/- A non-final stored block of seven bytes, then nothing, a block of type 3, or a final block with a
wrong Adler-32: libpng keeps the image each time. -/
def z7 : List UInt8 := [120, 1, 0, 7, 0, 248, 255, 0, 16, 32, 0, 48, 64, 153]
#guard readImage stored rows 3 [z7] == some (img, .extra)
#guard readImage stored rows 3 [z7 ++ [7]] == some (img, .error)
#guard readImage stored rows 3 [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]] == some (img, .error)
#guard [[z7], [z7 ++ [7]], [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]]].all
  (fun d => decompress .libpng stored rows 3 d == some img)

/-- The loop of `eager`'s calls: each byte is one byte of output, but 0xFF ends the stream and 0xFE is
an error; a byte read when there is no room is held (`some`). -/
def eagerLoop : List UInt8 → Nat → Nat → List UInt8 → Inflated × Option UInt8
  | [], _, used, out => ({ out, used, status := .needMore }, none)
  | x :: rest, room, used, out =>
    if x = 0xFF then ({ out, used := used + 1, status := .streamEnd }, none)
    else if x = 0xFE then ({ out, used := used + 1, status := .dataError }, none)
    else if room = 0 then ({ out, used := used + 1, status := .needMore }, some x)
    else if x = 0xFD then ({ out, used := used + 1, status := .dataError }, none)
    else eagerLoop rest (room - 1) (used + 1) (out ++ [x])

/-- A toy inflate with zlib's way of reading ahead: a byte read when there is no room for it is held,
read but not written, until a later call has room (as zlib holds a decoded literal or back-reference);
0xFD is an error found only when it is written (as zlib finds a back-reference to before the start of
the output only when it copies it). It shows the calls `readImage` makes. -/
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

/- A byte held when the call that completes the image runs out of input: libpng makes no further call
("Not enough compressed data"); with more input, the held byte is extra data. -/
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7]] == none
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7], [9]] == some [0, 1, 0, 2]
/- A byte held at a row boundary when an IDAT ends is written by the first call on the next IDAT, which
then meets the error: the last row is lost. -/
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [0xFE]] == none
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [9, 0xFE]] == some [0, 1, 5]
/- An error found only when written: held at the end of the input, it is never met. -/
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 0xFD]] == none
#guard readImage eager [2, 2] 2 [[0, 1, 0, 2, 0xFD, 9]] == some ([0, 1, 0, 2], .error)
#guard decompress .strict eager [2, 2] 2 [[0, 1], [0, 2, 0xFF]] == some [0, 1, 0, 2]
