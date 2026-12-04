import Png.Spec.Zlib

/-!
Unit tests of `Png.Spec.Zlib`: the Adler-32, the stored-blocks inflate call by call (the numbers are
zlib 1.2.13's, as `checks/oracle/zlib.lean` has them), and `readImage` and `decompress` on every
corner of the module doc, with a toy inflate that holds a byte when it has no room.
-/

namespace Png.Test.SpecZlib

open Png.Spec Png.Spec.Zlib

-- The check values of RFC 1950: the empty string, a byte, and the example of Wikipedia.
#guard adler32 [] == 1
#guard adler32 [0] == 0x00010001
#guard adler32 "Wikipedia".toUTF8.toList == 0x11E60398
-- The sums wrap modulo 65521: 300 bytes of 255.
#guard adler32 (List.replicate 300 255) == 0xB90F2AE4

/-- `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 0)`: one stored block, the 2x2 grey image's
data. -/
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

/- Unused bytes at the end of the final IDAT chunk (`png-3.md §11.2.3`: "A decoder should ignore
these trailing bytes"): `.unused`, and `Quirks.strict` ignores them. The stream may also end where
the final IDAT begins, so that this IDAT holds only unused bytes. -/
#guard readImage stored rows 3 [z ++ [0]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 13, z.drop 13 ++ [0, 0, 0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [], [0]] == some (img, .unused)
#guard [[z ++ [0]], [z ++ [0, 0, 0]], [z.take 13, z.drop 13 ++ [0, 0, 0]], [z, [0]],
    [z, [], [0]]].all (fun d => decompress .strict stored rows 3 d == some img)
#guard decompress .libpng stored rows 3 [z ++ [0]] == some img

/- Unused bytes in an IDAT that another IDAT follows (`allowTrailingIdatData`; `png-3.md §11.2.3`
speaks of the final IDAT chunk only): `.trailing`, here with the stream's end before the last IDAT
begins. The final IDAT being empty does not make the bytes before it the final chunk's. -/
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

/-- A final stored block of the image's six bytes and two more: two bytes of output more than the
image (`allowExtraImageData`). -/
def zMore : List UInt8 :=
    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]
#guard readImage stored rows 3 [zMore] == some (img, .extra)
#guard decompress .libpng stored rows 3 [zMore] == some img
#guard decompress { Quirks.libpng with allowExtraImageData := false } stored rows 3 [zMore] == none

/- A wrong Adler-32 alone in a second IDAT: libpng warns "Truncated compressed data in IDAT" and
keeps the image (`ignoreZlibErrorAfterImage`). -/
#guard readImage stored rows 3 [z.take 13, [1, 2, 3, 4]] == some (img, .error)
#guard decompress .libpng stored rows 3 [z.take 13, [1, 2, 3, 4]] == some img
#guard decompress .strict stored rows 3 [z.take 13, [1, 2, 3, 4]] == none
#guard decompress { Quirks.libpng with ignoreZlibErrorAfterImage := false } stored rows 3
    [z.take 13, [1, 2, 3, 4]] == none
/- The same with the image's block not final and a block of type 3 in the second IDAT. -/
#guard decompress .libpng stored rows 3 [[120, 1, 0, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64], [7]] ==
  some img
/- The wrong Adler-32 in the IDAT that completes the image: the call that writes the last row also
meets the error, and libpng drops that row ("IDAT: ADLER32 checksum mismatch"): no `Quirks` keeps
it. -/
#guard readImage stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
#guard decompress .libpng stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
/- No Adler-32 at all: libpng's "Not enough compressed data". -/
#guard readImage stored rows 3 [z.take 13] == some (img, .needMore)
#guard decompress .libpng stored rows 3 [z.take 13] == none
/- A non-final stored block of seven bytes, then nothing, a block of type 3, or a final block with a
wrong Adler-32: libpng keeps the image each time. -/
/-- A zlib header and a non-final stored block of the image's six bytes and one more. -/
def z7 : List UInt8 := [120, 1, 0, 7, 0, 248, 255, 0, 16, 32, 0, 48, 64, 153]
#guard readImage stored rows 3 [z7] == some (img, .extra)
#guard readImage stored rows 3 [z7 ++ [7]] == some (img, .error)
#guard readImage stored rows 3 [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]] == some (img, .error)
#guard [[z7], [z7 ++ [7]], [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]]].all
  (fun d => decompress .libpng stored rows 3 d == some img)

/-- The loop of `eager`'s calls: each byte is one byte of output, but 0xFF ends the stream and 0xFE
is an error; a byte read when there is no room is held (`some`). -/
def eagerLoop : List UInt8 → Nat → Nat → List UInt8 → Inflated × Option UInt8
  | [], _, used, out => ({ out, used, status := .needMore }, none)
  | x :: rest, room, used, out =>
    if x = 0xFF then ({ out, used := used + 1, status := .streamEnd }, none)
    else if x = 0xFE then ({ out, used := used + 1, status := .dataError }, none)
    else if room = 0 then ({ out, used := used + 1, status := .needMore }, some x)
    else if x = 0xFD then ({ out, used := used + 1, status := .dataError }, none)
    else eagerLoop rest (room - 1) (used + 1) (out ++ [x])

/-- A toy inflate with zlib's way of reading ahead: a byte read when there is no room for it is
held, read but not written, until a later call has room (as zlib holds a decoded literal or
back-reference); 0xFD is an error found only when it is written (as zlib finds a back-reference to
before the start of the output only when it copies it). It shows the calls `readImage` makes. -/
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

/- A byte held when the call that completes the image runs out of input: libpng makes no further
call ("Not enough compressed data"); with more input, the held byte is extra data. -/
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7]] == none
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7], [9]] == some [0, 1, 0, 2]
/- A byte held at a row boundary when an IDAT ends is written by the first call on the next IDAT,
which then meets the error: the last row is lost. -/
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [0xFE]] == none
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [9, 0xFE]] == some [0, 1, 5]
/- An error found only when written: held at the end of the input, it is never met. -/
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 0xFD]] == none
#guard readImage eager [2, 2] 2 [[0, 1, 0, 2, 0xFD, 9]] == some ([0, 1, 0, 2], .error)
#guard decompress .strict eager [2, 2] 2 [[0, 1], [0, 2, 0xFF]] == some [0, 1, 0, 2]

/- The header checks of `png-3.md §10.1`: a method other than 8, a window above 32 KiB, a preset
dictionary (its four identifier bytes are read first, as zlib does), wrong check bits. -/
#guard (stored.run [0x77, 0x01, 1, 0, 0, 255, 255] 100).status == .dataError
#guard stored.run [0x88, 0x1c, 1, 0, 0, 255, 255] 100 ==
  { out := [], used := 2, status := .dataError }
#guard stored.run [0x78, 0x20, 0, 0, 0, 0, 0] 100 == { out := [], used := 6, status := .dataError }
#guard (stored.run [0x78, 0x9c, 1, 0, 0, 255, 255, 0, 0, 0, 1] 100).status == .streamEnd
#guard (stored.run [0x28, 0x15, 1, 0, 0, 255, 255, 0, 0, 0, 1] 100).status == .streamEnd
#guard stored.run [0x78, 0x00, 1, 0, 0, 255, 255] 100 ==
  { out := [], used := 2, status := .dataError }
#guard stored.run [0x78, 0x01, 1, 6, 0, 0, 0] 100 == { out := [], used := 7, status := .dataError }
/- Block headers: a final block of no bytes, a non-final block of no bytes before a final one of
two, the reserved block type 3, and the unused bits of the block header byte, which are ignored. -/
#guard stored.run [120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1] 100 ==
  { out := [], used := 11, status := .streamEnd }
#guard stored.run [120, 1, 0, 0, 0, 255, 255, 1, 2, 0, 253, 255, 7, 8, 0, 24, 0, 16] 100 ==
  { out := [7, 8], used := 18, status := .streamEnd }
#guard stored.run [120, 1, 7, 0, 0, 255, 255] 100 == { out := [], used := 3, status := .dataError }
#guard stored.run [120, 1, 0xF8, 0, 0, 255, 255] 100 ==
  { out := [], used := 7, status := .needMore }
#guard (stored.run [120, 1, 0xF9, 0, 0, 255, 255, 0, 0, 0, 1] 100).status == .streamEnd
/- Compressed blocks are `dataError`: `stored` decodes no DEFLATE (fixed Huffman codes, then
dynamic ones). -/
#guard stored.run [120, 1, 3, 0] 100 == { out := [], used := 3, status := .dataError }
#guard stored.run [120, 1, 5, 0xE3, 0x02, 0, 0, 0, 0, 1] 100 ==
  { out := [], used := 3, status := .dataError }
-- Call by call: a byte per call, with room for one.
#guard (stored.feed (z.map fun b => ([b], 1))).map (·.out) ==
  [[], [], [], [], [], [], [], [0], [16], [32], [0], [48], [64], [], [], [], []]
#guard (stored.feed (z.map fun b => ([b], 1))).map (·.used) == List.replicate 17 1
#guard (stored.feed (z.map fun b => ([b], 1))).map (·.status) ==
  List.replicate 16 .needMore ++ [.streamEnd]
/- The stream's end and the error after it: `streamEnd` and `dataError` again, consuming nothing. -/
#guard stored.feed [(z, 100), ([9, 9], 100), ([], 0)] ==
  [{ out := [0, 16, 32, 0, 48, 64], used := 17, status := .streamEnd },
   { out := [], used := 0, status := .streamEnd }, { out := [], used := 0, status := .streamEnd }]
#guard stored.feed [(z.take 13 ++ [1, 2, 3, 4], 100), ([0], 100)] ==
  [{ out := [0, 16, 32, 0, 48, 64], used := 17, status := .dataError },
   { out := [], used := 0, status := .dataError }]
/- A call with no input, or with no room before the stored bytes, consumes what needs no room. -/
#guard stored.run [] 100 == { out := [], used := 0, status := .needMore }
#guard stored.run z 0 == { out := [], used := 7, status := .needMore }
#guard stored.feed [(z.take 14, 6), (z.drop 14, 0)] ==
  [{ out := [0, 16, 32, 0, 48, 64], used := 14, status := .needMore },
   { out := [], used := 3, status := .streamEnd }]
#guard stored.feed [(z.take 8, 0), (z.drop 7, 100)] ==
  [{ out := [], used := 7, status := .needMore },
   { out := [0, 16, 32, 0, 48, 64], used := 10, status := .streamEnd }]
-- `Inflate.feed` of no calls, and of one call.
#guard stored.feed [] == []
#guard stored.feed [(z, 6)] == [stored.run z 6]

/- `readImage` with nothing to read: no rows is already after the last one; with rows it is none. -/
#guard readImage stored [] 3 [] == some ([], .needMore)
#guard readImage stored rows 3 [] == none
#guard readImage stored rows 3 [[]] == none
#guard readImage stored [] 3 [[120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1]] == some ([], .streamEnd)
#guard readImage stored [] 3 [[120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1, 7]] == some ([], .unused)
/- The IDAT data in pieces: one byte per IDAT, and one split anywhere (`png-3.md §10.2`: the
boundaries are arbitrary, even in the Adler-32). -/
#guard readImage stored rows 3 (z.map fun b => [b]) == some (img, .streamEnd)
#guard decompress .strict stored rows 3 (z.map fun b => [b]) == some img
#guard (List.range 18).all fun n => readImage stored rows 3 [z.take n, z.drop n] ==
  some (img, .streamEnd)
#guard (List.range 18).all fun n => decompress .strict stored rows 3 [z.take n, z.drop n] ==
  some img
/- A stream cut short: before the image's data is complete, none; after it, the IDAT data ran out
(`.needMore`), which no `Quirks` accepts. -/
#guard (List.range 13).all fun n => readImage stored rows 3 [z.take n] == none
#guard (List.range 4).all fun n =>
  readImage stored rows 3 [z.take (13 + n)] == some (img, .needMore)
#guard (List.range 17).all fun n => decompress .libpng stored rows 3 [z.take n] == none
/- Rows of different sizes, as in an Adam7 image, and the room of the call after the last row
(`full`) a row of the image. -/
/-- A stored stream of nine bytes: the data of three rows of 3, 2 and 4 bytes. -/
def zRows : List UInt8 := [120, 1, 1, 9, 0, 246, 255, 0, 1, 2, 0, 3, 0, 4, 5, 6, 0, 74, 0, 22]
#guard readImage stored [3, 2, 4] 5 [zRows] == some ([0, 1, 2, 0, 3, 0, 4, 5, 6], .streamEnd)
#guard readImage stored [3, 2, 4] 5 [zRows ++ [0]] == some ([0, 1, 2, 0, 3, 0, 4, 5, 6], .unused)
#guard readImage stored [3, 2, 4] 5 [zRows.take 15] == none
#guard readImage stored [3, 2, 4] 5 [zRows.take 17] == some ([0, 1, 2, 0, 3, 0, 4, 5, 6], .needMore)
#guard readImage stored [3, 2, 4, 1] 5 [zRows] == none
#guard readImage stored [3, 2] 5 [zRows] == some ([0, 1, 2, 0, 3], .extra)
#guard decompress .strict stored [3, 2, 4] 5 [zRows] == some [0, 1, 2, 0, 3, 0, 4, 5, 6]
#guard decompress .libpng stored [3, 2] 5 [zRows] == some [0, 1, 2, 0, 3]
#guard decompress .strict stored [3, 2] 5 [zRows] == none
/- The wrong Adler-32 alone in an IDAT is `.error` with the last row written first, for each
split of its bytes before the last, and the call that reads the trailer's first byte fails. -/
#guard (List.range 4).all fun n =>
  readImage stored rows 3 [z.take 13, [1, 2, 3, 4].take n, [1, 2, 3, 4].drop n] ==
    some (img, .error)
-- Not a stream's header but an IDAT of no bytes between: the empty payload is skipped.
#guard readImage stored rows 3 [z.take 13, [], [1, 2, 3, 4]] == some (img, .error)
/- Unused bytes after the end of the stream: `.trailing` when some lie in an IDAT that another
follows, with the last payload empty or not, and `.unused` when they lie in the last one only. -/
#guard readImage stored rows 3 [z ++ [1, 2], [3]] == some (img, .trailing)
#guard readImage stored rows 3 [z, [1, 2], [3]] == some (img, .trailing)
#guard readImage stored rows 3 [z, [1, 2], [], []] == some (img, .trailing)
#guard readImage stored rows 3 [z, [], [1, 2]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 5, z.drop 5, [], [1, 2]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 5, z.drop 5 ++ [1, 2]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 5, z.drop 5, [], []] == some (img, .streamEnd)
/- `decompress` takes the stream in one call, so what it leaves must all be in the last payload; a
trailing byte in an earlier one is `allowTrailingIdatData`'s alone. -/
#guard decompress .strict stored rows 3 [z, [1, 2]] == some img
#guard decompress .strict stored rows 3 [z, [], [1, 2]] == some img
#guard decompress .strict stored rows 3 [z ++ [1], [2]] == none
#guard decompress { Quirks.strict with allowTrailingIdatData := true } stored rows 3
    [z ++ [1], [2]] == some img
#guard decompress { Quirks.libpng with allowTrailingIdatData := false } stored rows 3
    [z ++ [1], [2]] == none
/- More than the image's data, or less, in the standard's one call: not the image. -/
#guard decompress .strict stored rows 3 [zMore] == none
#guard decompress .strict stored [3, 3, 1] 3 [zMore] == none
#guard decompress .strict stored rows 3 [z7] == none

end Png.Test.SpecZlib
