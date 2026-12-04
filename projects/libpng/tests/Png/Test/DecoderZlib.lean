import Png.Decoder.Zlib

/-!
Unit tests of `Png.Decoder.Zlib`: the Adler-32 against zlib's values, the stored-blocks inflate
call by call (the header checks, `LEN`/`NLEN`, the trailer, a preset dictionary and compressed
blocks, a stream of several blocks fed whole, byte by byte and with little room), and `readImage`
and `decompress` on every corner of the module doc, with `checks/spec/zlib.lean`'s toy inflate that
holds a byte when it has no room and two inflates that misbehave.
-/

open Png.Spec Png.Decoder.Zlib

namespace Png.Test.DecoderZlib

-- The check values of zlib's `adler32`: the empty string, a byte, Wikipedia's example, and two
-- strings long enough for the sums to wrap modulo 65521.
#guard adler32 [] == 1
#guard adler32 [0] == 0x00010001
#guard adler32 "Wikipedia".toUTF8.toList == 0x11E60398
#guard adler32 (List.replicate 300 255) == 0xB90F2AE4
#guard adler32 ((List.range 5120).map (·.toUInt8)) == 0x23C4F688

/-- `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 0)`: one stored block. -/
def z : List UInt8 :=
    [120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]
/-- The 2x2 grey image's rows: two scanlines of three bytes (filter byte, two samples). -/
def rows : List Nat := [3, 3]
/-- Its data. -/
def img : List UInt8 := [0, 16, 32, 0, 48, 64]

/- One call on a new stream, and two. The header, `LEN`/`NLEN` and the trailer need no room. -/
#guard stored.run z 100 == { out := img, used := 17, status := .streamEnd }
#guard stored.run z 6 == { out := img, used := 17, status := .streamEnd }
#guard stored.run z 3 == { out := [0, 16, 32], used := 10, status := .needMore }
#guard stored.run z 0 == { out := [], used := 7, status := .needMore }
#guard stored.run (z.take 15) 100 == { out := img, used := 15, status := .needMore }
#guard stored.run [120] 100 == { out := [], used := 1, status := .needMore }
#guard stored.run [] 100 == { out := [], used := 0, status := .needMore }
#guard stored.feed [(z.take 10, 3), (z.drop 10, 100)] ==
  [{ out := [0, 16, 32], used := 10, status := .needMore },
   { out := [0, 48, 64], used := 7, status := .streamEnd }]
#guard stored.feed [([120], 0), (z.drop 1, 2), (z.drop 9, 0), (z.drop 9, 4)] ==
  [{ out := [], used := 1, status := .needMore },
   { out := [0, 16], used := 8, status := .needMore },
   { out := [], used := 0, status := .needMore },
   { out := [32, 0, 48, 64], used := 8, status := .streamEnd }]
-- The bytes after the end are not consumed, and a call after the end is `streamEnd` again.
#guard (stored.run (z ++ [0]) 100).used == 17
#guard stored.feed [(z, 100), ([1, 2], 100)] ==
  [{ out := img, used := 17, status := .streamEnd },
   { out := [], used := 0, status := .streamEnd }]
-- `zlib.compress(b'', 0)`: an empty final stored block; nothing to write, so no room is needed.
#guard stored.run [120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1] 0 ==
  { out := [], used := 11, status := .streamEnd }

/- Errors (`png-3.md §10.1`): a wrong Adler-32, `NLEN` not the complement of `LEN`, the header check
bits, a compression method other than 8, a window above 32 KiB, a preset dictionary (its four
bytes are read first), a block of type 3. A call after an error is `dataError` again. -/
#guard stored.run (z.take 13 ++ [18, 52, 86, 120]) 100 ==
  { out := img, used := 17, status := .dataError }
#guard stored.run [120, 1, 1, 6, 0, 0, 0, 7] 100 == { out := [], used := 7, status := .dataError }
#guard stored.run [120, 0, 1, 0, 0, 255, 255] 100 == { out := [], used := 2, status := .dataError }
#guard stored.run [119, 9, 1, 0, 0, 255, 255] 100 == { out := [], used := 2, status := .dataError }
#guard stored.run [136, 28, 1, 0, 0, 255, 255] 100 == { out := [], used := 2, status := .dataError }
#guard stored.run [120, 63, 0, 0, 0, 1, 1] 100 == { out := [], used := 6, status := .dataError }
#guard stored.run [120, 63, 0, 0] 100 == { out := [], used := 4, status := .needMore }
#guard stored.run [120, 1, 7, 0] 100 == { out := [], used := 3, status := .dataError }
#guard stored.feed [([120, 0], 100), ([1], 100)] ==
  [{ out := [], used := 2, status := .dataError }, { out := [], used := 0, status := .dataError }]
/- A compressed block is `dataError`: `zlib.compress(bytes([0, 16, 32, 0, 48, 64]), 6)` (fixed
Huffman codes), and a block of dynamic codes. -/
#guard stored.run [120, 156, 99, 16, 80, 96, 48, 112, 0, 0, 1, 118, 0, 161] 100 ==
  { out := [], used := 3, status := .dataError }
#guard (stored.run [120, 1, 5, 0] 100).status == .dataError

/-- A stored block with these contents, final or not. -/
def storedBlock (final : Bool) (b : List UInt8) : List UInt8 :=
  let n := b.length
  [(if final then 1 else 0 : UInt8), n.toUInt8, (n / 256).toUInt8, (65535 - n).toUInt8,
    ((65535 - n) / 256).toUInt8] ++ b

/-- Stored blocks with these contents, the last one final. -/
def storedBlocks : List (List UInt8) → List UInt8
  | [] => []
  | [b] => storedBlock true b
  | b :: bs => storedBlock false b ++ storedBlocks bs

/-- A zlib stream of stored blocks with these contents, the last one final. -/
def storedStream (blocks : List (List UInt8)) : List UInt8 :=
  let check := adler32 blocks.flatten
  ([120, 1] : List UInt8) ++ storedBlocks blocks ++
    [(check >>> 24).toUInt8, (check >>> 16).toUInt8, (check >>> 8).toUInt8, check.toUInt8]

/-- 5120 bytes of data. -/
def big : List UInt8 := (List.range 5120).map (·.toUInt8)
/-- `big` in four stored blocks, one of them empty. -/
def zBig : List UInt8 :=
  storedStream [big.take 1000, [], (big.drop 1000).take 2000, big.drop 3000]

/-- Calls on `zBig` from the state `s`, each with the input left and `room`, until one is not
`needMore` (or `fuel` calls are made): the output and the input used in all, and the last status. -/
def drive (room : Nat) : Nat → stored.State → List UInt8 → List UInt8 → Nat →
    List UInt8 × Nat × Status
  | 0, _, _, out, used => (out, used, .needMore)
  | fuel + 1, s, input, out, used =>
    let r := stored.step s input room
    if r.1.status = .needMore then
      drive room fuel r.2 (input.drop r.1.used) (out ++ r.1.out) (used + r.1.used)
    else (out ++ r.1.out, used + r.1.used, r.1.status)

-- Whole, with room to spare, with seven bytes of room a call, and a byte of input at a time:
-- the same output and the whole stream used.
#guard zBig.length == 5120 + 2 + 4 * 5 + 4
#guard stored.run zBig 6000 == { out := big, used := zBig.length, status := .streamEnd }
#guard drive 7 1000 stored.init zBig [] 0 == (big, zBig.length, .streamEnd)
#guard
  let rs := stored.feed (zBig.map fun x => ([x], 1))
  rs.flatMap (·.out) == big && rs.all (·.used == 1) &&
    rs.getLast?.map (·.status) == some .streamEnd
-- The same stream with its last data byte changed fails on the trailer.
#guard (stored.run (zBig.set (zBig.length - 5) 0) 6000).status == .dataError

/- `decompress`, the standard: one zlib stream that ends with exactly the image data; split into
IDATs at will (`png-3.md §10.2`). -/
#guard decompress .strict stored rows 3 [z] == some img
#guard decompress .strict stored rows 3 [z.take 7, [], z.drop 7] == some img
#guard decompress .strict stored rows 3 (z.map ([·])) == some img
#guard decompress .libpng stored rows 3 [z] == some img
#guard readImage stored rows 3 [z] == some (img, .streamEnd)
#guard readImage stored rows 3 [z, []] == some (img, .streamEnd)
#guard readImage stored rows 3 (z.map ([·])) == some (img, .streamEnd)
#guard decompress .strict stored [3, 3, 3] 3 [z] == none
#guard decompress .libpng stored [3, 3, 3] 3 [z] == none
#guard decompress .libpng stored rows 3 [] == none
#guard readImage stored [] 3 [] == some ([], .needMore)
/- The big stream as an image of 40 rows of 128 bytes. -/
#guard decompress .strict stored (List.replicate 40 128) 128 [zBig.take 3000, zBig.drop 3000] ==
  some big
#guard readImage stored (List.replicate 40 128) 128 [zBig.take 3000, zBig.drop 3000] ==
  some (big, .streamEnd)

/- Unused bytes at the end of the final IDAT chunk (`png-3.md §11.2.3`): ignored by every `Quirks`,
also when the stream ends where the final IDAT begins. -/
#guard readImage stored rows 3 [z ++ [0]] == some (img, .unused)
#guard readImage stored rows 3 [z.take 13, z.drop 13 ++ [0, 0, 0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [0]] == some (img, .unused)
#guard readImage stored rows 3 [z, [], [0]] == some (img, .unused)
#guard [[z ++ [0]], [z ++ [0, 0, 0]], [z.take 13, z.drop 13 ++ [0, 0, 0]], [z, [0]],
    [z, [], [0]]].all (fun d => decompress .strict stored rows 3 d == some img)
#guard decompress .libpng stored rows 3 [z ++ [0]] == some img

/- In an IDAT that another follows: `allowTrailingIdatData`. An empty last IDAT does not make the
bytes before it the last chunk's. -/
#guard readImage stored rows 3 [z ++ [0], [0]] == some (img, .trailing)
#guard readImage stored rows 3 [z ++ [0], []] == some (img, .trailing)
#guard readImage stored rows 3 [z, [0], [0]] == some (img, .trailing)
#guard readImage stored rows 3 [z, [0], []] == some (img, .trailing)
#guard decompress .strict stored rows 3 [z ++ [0], [0]] == none
#guard decompress .strict stored rows 3 [z, [0], []] == none
#guard decompress .libpng stored rows 3 [z ++ [0], [0]] == some img
#guard decompress { Quirks.libpng with allowTrailingIdatData := false } stored rows 3
    [z ++ [0], [0]] == none
#guard decompress { Quirks.strict with allowTrailingIdatData := true } stored rows 3
    [z ++ [0], [0]] == some img

/-- Two bytes of output more than the image. -/
def zMore : List UInt8 :=
    [120, 1, 1, 8, 0, 247, 255, 0, 16, 32, 0, 48, 64, 0, 0, 2, 184, 0, 161]
#guard readImage stored rows 3 [zMore] == some (img, .extra)
#guard decompress .strict stored rows 3 [zMore] == none
#guard decompress .libpng stored rows 3 [zMore] == some img
#guard decompress { Quirks.strict with allowExtraImageData := true } stored rows 3 [zMore] ==
  some img
#guard decompress { Quirks.libpng with allowExtraImageData := false } stored rows 3 [zMore] == none
-- No rows at all: the first call's output is extra.
#guard readImage stored [] 3 [z] == some ([], .extra)

/- An error after the last row: `ignoreZlibErrorAfterImage`. -/
#guard readImage stored rows 3 [z.take 13, [1, 2, 3, 4]] == some (img, .error)
#guard decompress .strict stored rows 3 [z.take 13, [1, 2, 3, 4]] == none
#guard decompress .libpng stored rows 3 [z.take 13, [1, 2, 3, 4]] == some img
#guard decompress { Quirks.strict with ignoreZlibErrorAfterImage := true } stored rows 3
    [z.take 13, [1, 2, 3, 4]] == some img
#guard decompress { Quirks.libpng with ignoreZlibErrorAfterImage := false } stored rows 3
    [z.take 13, [1, 2, 3, 4]] == none
#guard decompress .libpng stored rows 3 [[120, 1, 0, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64], [7]] ==
  some img
/- The wrong Adler-32 in the IDAT that completes the image loses the last row: no `Quirks` keeps
it. -/
#guard readImage stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
#guard decompress .libpng stored rows 3 [z.take 13 ++ [1, 2, 3, 4]] == none
/- No Adler-32 at all: the IDAT data runs out first. -/
#guard readImage stored rows 3 [z.take 13] == some (img, .needMore)
#guard decompress .libpng stored rows 3 [z.take 13] == none
/- The stream ends before the last row: no `Quirks` keeps it. -/
#guard readImage stored [3, 4] 3 [z] == none
/- A non-final stored block of seven bytes, then nothing, a block of type 3, or a final block with a
wrong Adler-32. -/
/-- A zlib header and a non-final stored block of the image's six bytes and one more. -/
def z7 : List UInt8 := [120, 1, 0, 7, 0, 248, 255, 0, 16, 32, 0, 48, 64, 153]
#guard readImage stored rows 3 [z7] == some (img, .extra)
#guard readImage stored rows 3 [z7 ++ [7]] == some (img, .error)
#guard readImage stored rows 3 [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]] == some (img, .error)
#guard [[z7], [z7 ++ [7]], [z7 ++ [1, 0, 0, 255, 255, 1, 2, 3, 4]]].all
  (fun d => decompress .libpng stored rows 3 d == some img)

/-- `checks/spec/zlib.lean`'s toy inflate's loop: each byte is one byte of output, but 0xFF ends
the stream and 0xFE is an error; a byte read when there is no room is held (`some`). -/
def eagerLoop : List UInt8 → Nat → Nat → List UInt8 → Inflated × Option UInt8
  | [], _, used, out => ({ out, used, status := .needMore }, none)
  | x :: rest, room, used, out =>
    if x = 0xFF then ({ out, used := used + 1, status := .streamEnd }, none)
    else if x = 0xFE then ({ out, used := used + 1, status := .dataError }, none)
    else if room = 0 then ({ out, used := used + 1, status := .needMore }, some x)
    else if x = 0xFD then ({ out, used := used + 1, status := .dataError }, none)
    else eagerLoop rest (room - 1) (used + 1) (out ++ [x])

/-- `checks/spec/zlib.lean`'s toy inflate: a byte read when there is no room for it is held until a
later call has room, as zlib holds a decoded literal; 0xFD is an error found only when written. -/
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
#guard readImage eager [2, 2] 2 [[0, 1, 0, 2, 7]] == some ([0, 1, 0, 2], .needMore)
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 7], [9]] == some [0, 1, 0, 2]
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [0xFE]] == none
#guard decompress .libpng eager [2, 1] 1 [[0, 1, 5], [9, 0xFE]] == some [0, 1, 5]
#guard decompress .libpng eager [2, 2] 2 [[0, 1, 0, 2, 0xFD]] == none
#guard readImage eager [2, 2] 2 [[0, 1, 0, 2, 0xFD, 9]] == some ([0, 1, 0, 2], .error)
#guard decompress .strict eager [2, 2] 2 [[0, 1], [0, 2, 0xFF]] == some [0, 1, 0, 2]
#guard readImage eager [2, 2] 2 [[0, 1], [0, 2, 0xFF, 3], [4]] == some ([0, 1, 0, 2], .trailing)

/-- An inflate that claims more than a real one can: it writes more than its room and consumes
more than its input. `readImage` cuts each call to its input and room. -/
def liar : Inflate where
  State := Unit
  init := ()
  step := fun s _ room =>
    ({ out := List.replicate (room + 5) 7, used := 1000, status := .needMore }, s)

#guard readImage liar [2] 3 [[1], [2]] == some ([7, 7], .extra)
#guard readImage liar [2, 3] 3 [[1], [2, 3]] == some ([7, 7, 7, 7, 7], .needMore)
#guard readImage liar [2, 3] 3 [[1], [2], [3]] == some ([7, 7, 7, 7, 7], .extra)

/-- An inflate that never makes progress (zlib's `Z_BUF_ERROR`). -/
def stall : Inflate where
  State := Unit
  init := ()
  step := fun s _ _ => ({ out := [], used := 0, status := .needMore }, s)

#guard readImage stall [1] 1 [[5]] == none
#guard readImage stall [] 1 [[5]] == some ([], .error)
#guard readImage stall [] 1 [[], []] == some ([], .needMore)
#guard decompress { Quirks.strict with ignoreZlibErrorAfterImage := true } stall [] 1 [[5]] ==
  some []

end Png.Test.DecoderZlib
