import Bzip2.Oracle.Decompress
import Bzip2.Oracle.Stream.Decompress

/-!
# Resumable decompressor tests

Tests for `Bzip2.Oracle.Stream.Decompress`. Every check is a `#guard`, so building this module
runs them. There are three kinds.

* Golden calls. Each list below was made by running the same calls on the vendored libbz2
  (`upstream/`, built out of tree) with a counting allocator, as `Decompress.run` describes, and
  the model has to answer each call as libbz2 did. A call is written
  `STATUS consumed output allocs`: the status without its `BZ_`, the input bytes consumed, the
  output reported in hex (of more than 8 bytes, the first 8 and `+` how many more; `-` for none)
  and the allocations live after the call. The lists show what the stream VM and the fuzzer
  depend on: how a call splits its input and its room, where an error stops it, what the two
  modes report of a corrupt block, and what a failed allocation leaves.
* Bit flips: the status, the input consumed and the output size of one call with room for
  everything, on every single-bit flip of `ab9` and `hello`, in both modes, as libbz2 gave them
  (`flipDigest`).
* Chunkings: seeded pseudo-random lists of calls (input windows of 0 to 40 bytes, output windows
  of 0 to 200) on a few small streams, in both modes. Every run keeps to the invariants of
  `runOk`, and every run that reaches `BZ_STREAM_END` reports the output of `decompressStream`
  and consumes as many bytes as it says the stream has.

`hello`, `ab9`, `empty` and `runs` are made by `bzip2`. `twoBlocks`, `cutRun` and `randomised`
are written by hand, with the block's BWT, Huffman tables and CRCs worked out by a scratch
encoder, because `bzip2` does not write blocks like these: libbz2 decodes them as listed.
-/

open Bzip2.Oracle.Stream
open Bzip2.Oracle (decompressStream)

namespace Bzip2.Test.StreamDecompress

/-- A request's input or room that is more than any stream here needs. -/
def big : Nat := 1000000

/-- A hex digit's value. -/
def hexDigit (ch : Char) : UInt8 :=
  (if ch.isDigit then ch.toNat - 48 else ch.toNat - 87).toUInt8

/-- Bytes from contiguous hex digits. -/
def fromHex (s : String) : ByteArray := Id.run do
  let chars := s.toList.toArray
  let mut bytes := ByteArray.empty
  for i in [0:s.length / 2] do
    bytes := bytes.push (hexDigit chars[2 * i]! * 16 + hexDigit chars[2 * i + 1]!)
  return bytes

/-- `printf 'hello, world\n' | bzip2 -9`: one block. -/
def hello : ByteArray :=
  fromHex ("425a683931415926535954a49784000002d180001040040644908020003100302068620049d4b21f" ++
    "3f17724538509054a49784")

/-- `printf ab | bzip2 -9`: one block of two bytes, and 4 bits of padding. -/
def ab9 : ByteArray :=
  fromHex "425a6839314159265359e993fdcd000000010030002000210082b177245385090e993fdcd0"

/-- `bzip2 -9 < /dev/null`: no block. -/
def empty : ByteArray :=
  fromHex "425a683917724538509000000000"

/-- `bzip2 -1` of 300 times `a`, then `bcd`: one block, with a run of 300 bytes in it. -/
def runs : ByteArray :=
  fromHex ("425a6831314159265359c967c109000002910080203c000008200030c0064c6a72411dc5f1772453" ++
    "85090c967c1090")

/-- Two blocks (`abcabc`, then `xyzzy`), written by hand. -/
def twoBlocks : ByteArray :=
  fromHex ("425a6831314159265359864544330000000100380020002180606106218a0ac9329aca95081c4000" ++
    "00000400038100010c03026d382ee48a70a120bc5717de")

/-- One block whose last four bytes are `AAAA`, with no byte to say how long the run is, written by
  hand. -/
def cutRun : ByteArray :=
  fromHex ("425a6831314159265359454f53920000020480200000602000218060680705dc914e14241153d4e4" ++
    "80")

/-- One randomised block of 1400 bytes, `abcdefg` repeated, written by hand. -/
def randomised : ByteArray :=
  fromHex ("425a6831314159265359081eda1080000001003f80200041000400380008009000080098000800a0" ++
    "000800a8000800b0000800b8000800c0bb9229c2848040f6d080")

/-- `ab9` followed by bytes that are not part of the stream. -/
def ab9Junk : ByteArray := ab9 ++ "junk".toUTF8

/-- `b` with byte `i` xor-ed with `x`. -/
def flip (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := b.set! i (b.get! i ^^^ x)

/-- A lower-case hex digit. -/
def digit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

/-- A byte in two hex digits. -/
def hexByte (b : UInt8) : String := ("".push (digit (b.toNat / 16))).push (digit (b.toNat % 16))

/-- The output of a call as the golden lists show it: `-` for none, else the hex of the first 8
bytes and `+` the number of the others. -/
def showOut (b : ByteArray) : String :=
  if b.size == 0 then "-"
  else if b.size ≤ 8 then (b.foldl (fun s x => s ++ hexByte x) "")
  else ((b.extract 0 8).foldl (fun s x => s ++ hexByte x) "") ++ "+" ++ toString (b.size - 8)

/-- A call as `STATUS consumed output allocs`. -/
def showStep (s : Step) : String :=
  s!"{(s.status.name.drop 3).toString} {s.consumed} {showOut s.produced} {s.allocs}"

/-- The calls of `Decompress.run small input reqs failAt`, `Init` and `End` included, shown. -/
def calls (small : Bool) (input : ByteArray) (failAt : Option Nat) (reqs : List (Nat × Nat)) :
    List String :=
  (Decompress.run small input reqs failAt).map showStep

-- Golden calls.

-- a stream in uneven chunks, output in windows of 3
#guard calls false hello none
    (List.replicate 12 (7, 3) ++ [(big, big)]) ==
  ["OK 0 - 1", "OK 7 - 2", "OK 7 - 2", "OK 7 - 2", "OK 7 - 2", "OK 7 - 2", "OK 6 68656c 2",
   "OK 0 6c6f2c 2", "OK 0 20776f 2", "OK 0 726c64 2", "OK 7 0a 2", "STREAM_END 3 - 2",
   "SEQUENCE_ERROR 0 - 2", "SEQUENCE_ERROR 0 - 2", "OK 0 - 0"]

-- the same in small mode, with calls that bring no input
#guard calls true hello none
    (List.replicate 8 (9, 2) ++ List.replicate 2 (0, 3) ++ List.replicate 4 (big, 2)) ==
  ["OK 0 - 1", "OK 9 - 3", "OK 9 - 3", "OK 9 - 3", "OK 9 - 3", "OK 5 6865 3", "OK 0 6c6c 3",
   "OK 0 6f2c 3", "OK 0 2077 3", "OK 0 6f726c 3", "OK 0 640a 3", "STREAM_END 10 - 3",
   "SEQUENCE_ERROR 0 - 3", "SEQUENCE_ERROR 0 - 3", "SEQUENCE_ERROR 0 - 3", "OK 0 - 0"]

-- no room to write: the call still parses up to the end of the block
#guard calls false ab9 none
    ([(0, 0)] ++ [(1, 0)] ++ List.replicate 2 (40, 0) ++ List.replicate 3 (40, 1)) ==
  ["OK 0 - 1", "OK 0 - 1", "OK 1 - 1", "OK 26 - 2", "OK 0 - 2", "OK 0 61 2", "STREAM_END 10 62 2",
   "SEQUENCE_ERROR 0 - 2", "OK 0 - 0"]

-- the same in small mode
#guard calls true ab9 none
    ([(0, 0)] ++ [(1, 0)] ++ List.replicate 2 (40, 0) ++ List.replicate 3 (40, 1)) ==
  ["OK 0 - 1", "OK 0 - 1", "OK 1 - 1", "OK 26 - 3", "OK 0 - 3", "OK 0 61 3", "STREAM_END 10 62 3",
   "SEQUENCE_ERROR 0 - 3", "OK 0 - 0"]

-- two blocks: one call ends the first block and parses the second
#guard calls false twoBlocks none
    (List.replicate 2 (20, 3) ++ List.replicate 5 (big, 3)) ==
  ["OK 0 - 1", "OK 20 - 2", "OK 9 616263 2", "OK 24 616263 2", "OK 0 78797a 2",
   "STREAM_END 10 7a79 2", "SEQUENCE_ERROR 0 - 2", "SEQUENCE_ERROR 0 - 2", "OK 0 - 0"]

-- two blocks in small mode
#guard calls true twoBlocks none
    ([(30, 3)] ++ List.replicate 5 (big, 3)) ==
  ["OK 0 - 1", "OK 29 616263 3", "OK 24 616263 3", "OK 0 78797a 3", "STREAM_END 10 7a79 3",
   "SEQUENCE_ERROR 0 - 3", "SEQUENCE_ERROR 0 - 3", "OK 0 - 0"]

-- the first allocation fails: `Init` does
#guard calls false ab9 (some 0)
    (List.replicate 2 (5, 5)) ==
  ["MEM_ERROR 0 - 0", "PARAM_ERROR 0 - 0", "PARAM_ERROR 0 - 0", "PARAM_ERROR 0 - 0"]

-- the second fails: the block array, at the level byte
#guard calls false ab9 (some 1)
    (List.replicate 4 (5, 5)) ==
  ["OK 0 - 1", "MEM_ERROR 4 - 1", "MEM_ERROR 0 - 1", "MEM_ERROR 0 - 1", "MEM_ERROR 0 - 1",
   "OK 0 - 0"]

-- small mode allocates two arrays, whichever fails
#guard calls true ab9 (some 1)
    (List.replicate 4 (5, 5)) ==
  ["OK 0 - 1", "MEM_ERROR 4 - 2", "MEM_ERROR 0 - 2", "MEM_ERROR 0 - 2", "MEM_ERROR 0 - 2",
   "OK 0 - 0"]

-- the third allocation: the second array of small mode
#guard calls true ab9 (some 2)
    (List.replicate 4 (5, 5)) ==
  ["OK 0 - 1", "MEM_ERROR 4 - 2", "MEM_ERROR 0 - 2", "MEM_ERROR 0 - 2", "MEM_ERROR 0 - 2",
   "OK 0 - 0"]

-- a wrong header byte
#guard calls false (ab9.set! 2 0x78) none
    (List.replicate 3 (2, 5)) ==
  ["OK 0 - 1", "OK 2 - 1", "DATA_ERROR_MAGIC 1 - 1", "DATA_ERROR_MAGIC 0 - 1", "OK 0 - 0"]

-- a wrong level byte
#guard calls true (ab9.set! 3 0x30) none
    (List.replicate 3 (3, 5)) ==
  ["OK 0 - 1", "OK 3 - 1", "DATA_ERROR_MAGIC 1 - 1", "DATA_ERROR_MAGIC 0 - 1", "OK 0 - 0"]

-- a wrong block CRC: the block is written out first
#guard calls false (flip ab9 11 0x40) none
    (List.replicate 4 (big, 1)) ==
  ["OK 0 - 1", "OK 27 61 2", "DATA_ERROR 0 62 2", "DATA_ERROR 0 - 2", "DATA_ERROR 0 - 2",
   "OK 0 - 0"]

-- a wrong combined CRC
#guard calls false (flip ab9 34 0x04) none
    ([(20, 5)] ++ List.replicate 2 (big, 5)) ==
  ["OK 0 - 1", "OK 20 - 2", "DATA_ERROR 17 6162 2", "DATA_ERROR 0 - 2", "OK 0 - 0"]

-- bytes after the stream are not consumed
#guard calls false ab9Junk none
    ([(big, big)] ++ List.replicate 2 (4, big)) ==
  ["OK 0 - 1", "STREAM_END 37 6162 2", "SEQUENCE_ERROR 0 - 2", "SEQUENCE_ERROR 0 - 2", "OK 0 - 0"]

-- a run cut off by the end of the block: fast mode reports nothing
#guard calls false cutRun none
    (List.replicate 2 (big, big)) ==
  ["OK 0 - 1", "DATA_ERROR 31 - 2", "DATA_ERROR 0 - 2", "OK 0 - 0"]

-- small mode writes the run, then finds the corrupt block
#guard calls true cutRun none
    (List.replicate 2 (big, 50) ++ List.replicate 2 (big, 100)) ==
  ["OK 0 - 1", "OK 31 7879414141414141+42 3", "OK 0 4141414141414141+42 3",
   "DATA_ERROR 0 4141414141414141+18 3", "DATA_ERROR 0 - 3", "OK 0 - 0"]

-- a randomised block of 1400 bytes: the bytes 617 and 1337 are changed
#guard calls false randomised none
    ([(big, 614)] ++ [(big, 8)] ++ [(big, 712)] ++ [(big, 8)] ++ [(big, 100)]) ==
  ["OK 0 - 1", "OK 56 6162636465666761+606 2", "OK 0 6667616363646566 2",
   "OK 0 6761626364656667+704 2", "OK 0 6566676062636465 2",
   "STREAM_END 10 6667616263646566+50 2", "OK 0 - 0"]

-- the same in small mode
#guard calls true randomised none
    ([(big, 614)] ++ [(big, 8)] ++ [(big, 712)] ++ [(big, 8)] ++ [(big, 100)]) ==
  ["OK 0 - 1", "OK 56 6162636465666761+606 3", "OK 0 6667616363646566 3",
   "OK 0 6761626364656667+704 3", "OK 0 6566676062636465 3",
   "STREAM_END 10 6667616263646566+50 3", "OK 0 - 0"]

-- runs of 304 bytes in windows of 100
#guard calls false runs none
    (List.replicate 4 (big, 100)) ==
  ["OK 0 - 1", "OK 37 6161616161616161+92 2", "OK 0 6161616161616161+92 2",
   "OK 0 6161616161616161+92 2", "STREAM_END 10 626364 2", "OK 0 - 0"]

-- the same in small mode
#guard calls true runs none
    (List.replicate 4 (big, 100)) ==
  ["OK 0 - 1", "OK 37 6161616161616161+92 3", "OK 0 6161616161616161+92 3",
   "OK 0 6161616161616161+92 3", "STREAM_END 10 626364 3", "OK 0 - 0"]

-- After an error the state is halted: a further `step` repeats the status and does nothing.
#guard
  match Decompress.init false {} with
  | (_, some s, a) =>
    let (first, s, a) := Decompress.step s (flip ab9 2 0x10) 10 a
    let (again, _, _) := Decompress.step s (ByteArray.mk #[1, 2, 3]) 10 a
    first.status == .dataErrorMagic && again.status == .dataErrorMagic &&
      again.consumed == 0 && again.produced.size == 0
  | _ => false

-- `stepAt` reads a window of a buffer as `step` reads a copy of it, and the window may run past
-- the end of the buffer.
#guard
  match Decompress.init false {} with
  | (_, some s, a) =>
    let buf := "xx".toUTF8 ++ hello ++ "yy".toUTF8
    [(20, 100), (51, big), (1000, big), (0, big)].all fun (n, room) =>
      showStep (Decompress.stepAt s buf 2 n room a).1 ==
        showStep (Decompress.step s (hello.extract 0 n) room a).1
  | _ => false

-- Bit flips.

/-- `input` with bit `k` of byte `i` flipped. -/
def flipBit (input : ByteArray) (i k : Nat) : ByteArray :=
  flip input i (1 <<< k).toUInt8

/-- A status as one letter: `o` for `BZ_OK`, `e` for `BZ_STREAM_END`, `d` for `BZ_DATA_ERROR`,
`m` for `BZ_DATA_ERROR_MAGIC`, `x` for any other. -/
def letter : Status → String
  | .ok => "o"
  | .streamEnd => "e"
  | .dataError => "d"
  | .dataErrorMagic => "m"
  | _ => "x"

/-- What one call with room for everything makes of `input`: the status letter, the input
consumed and the size of the output, as `d17/2`. -/
def verdict (small : Bool) (input : ByteArray) : String :=
  match (Decompress.run small input [(big, big)]).drop 1 with
  | s :: _ => s!"{letter s.status}{s.consumed}/{s.produced.size}"
  | [] => ""

/-- The verdicts on every single-bit flip of `input`, in the order of byte, then bit (the low
bit first), separated by spaces. -/
def flipDigest (small : Bool) (input : ByteArray) : String :=
  " ".intercalate <| (List.range (8 * input.size)).map fun p =>
    verdict small (flipBit input (p / 8) (p % 8))

#guard flipDigest false ab9 ==
  "m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m3/0 m3/0 " ++
  "m3/0 m3/0 m3/0 m3/0 m3/0 m3/0 e37/2 m4/0 m4/0 e37/2 m4/0 m4/0 m4/0 m4/0 d5/0 d5/0 d5/0 d5/0 " ++
  "d5/0 d5/0 d5/0 d5/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d7/0 d7/0 d7/0 d7/0 d7/0 d7/0 " ++
  "d7/0 d7/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 " ++
  "d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 " ++
  "d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 " ++
  "d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/0 d27/0 d27/0 d18/0 d18/0 " ++
  "d18/0 d18/0 e37/2 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d20/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/2 d27/0 d27/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d27/0 o37/0 o37/0 o37/0 o37/0 d26/1 d26/1 o37/0 d27/0 o37/0 o37/0 " ++
  "o37/0 o37/0 o37/0 o37/0 o37/0 o37/0 d27/0 d27/0 d27/0 d27/0 d27/0 d22/0 d27/0 o37/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d25/0 d29/0 d29/0 d29/0 d30/0 d24/0 d30/0 d25/0 " ++
  "e37/2 e37/2 e37/2 d28/102 d30/0 d30/0 d30/0 d29/0 d26/0 d27/2 d27/1 d28/102 d28/102 d28/102 " ++
  "e37/2 d26/0 d28/2 d28/2 d28/2 d28/2 d28/16 d28/607 d27/1 d27/2 d29/2 d29/2 d29/2 d29/2 " ++
  "d28/2 d28/2 d28/2 d28/2 d30/2 d30/2 d30/2 d30/2 d29/2 d29/2 d29/2 d29/2 d31/2 d31/2 d31/2 " ++
  "d31/2 d30/2 d30/2 d30/2 d30/2 d32/2 d32/2 d32/2 d32/2 d31/2 d31/2 d31/2 d31/2 d33/2 d33/2 " ++
  "d33/2 d33/2 d32/2 d32/2 d32/2 d32/2 d37/2 d37/2 d37/2 d37/2 d33/2 d33/2 d33/2 d33/2 d37/2 " ++
  "d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 " ++
  "d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 e37/2 e37/2 e37/2 e37/2 d37/2 d37/2 d37/2 " ++
  "d37/2"

#guard flipDigest true ab9 ==
  "m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m3/0 m3/0 " ++
  "m3/0 m3/0 m3/0 m3/0 m3/0 m3/0 e37/2 m4/0 m4/0 e37/2 m4/0 m4/0 m4/0 m4/0 d5/0 d5/0 d5/0 d5/0 " ++
  "d5/0 d5/0 d5/0 d5/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d7/0 d7/0 d7/0 d7/0 d7/0 d7/0 " ++
  "d7/0 d7/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 " ++
  "d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 " ++
  "d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 " ++
  "d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/2 d27/0 d27/0 d27/0 d18/0 d18/0 " ++
  "d18/0 d18/0 e37/2 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d20/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/2 d27/0 d27/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d27/0 o37/0 o37/0 o37/0 o37/0 d26/1 d26/1 o37/0 d27/0 o37/0 o37/0 " ++
  "o37/0 o37/0 o37/0 o37/0 o37/0 o37/0 d27/0 d27/0 d27/0 d27/0 d27/0 d22/0 d27/0 o37/0 d27/0 " ++
  "d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d27/0 d25/0 d29/0 d29/0 d29/0 d30/0 d24/0 d30/0 d25/0 " ++
  "e37/2 e37/2 e37/2 d28/102 d30/0 d30/0 d30/0 d29/0 d26/0 d27/2 d27/1 d28/102 d28/102 d28/102 " ++
  "e37/2 d26/0 d28/2 d28/2 d28/2 d28/2 d28/16 d28/607 d27/1 d27/2 d29/2 d29/2 d29/2 d29/2 " ++
  "d28/2 d28/2 d28/2 d28/2 d30/2 d30/2 d30/2 d30/2 d29/2 d29/2 d29/2 d29/2 d31/2 d31/2 d31/2 " ++
  "d31/2 d30/2 d30/2 d30/2 d30/2 d32/2 d32/2 d32/2 d32/2 d31/2 d31/2 d31/2 d31/2 d33/2 d33/2 " ++
  "d33/2 d33/2 d32/2 d32/2 d32/2 d32/2 d37/2 d37/2 d37/2 d37/2 d33/2 d33/2 d33/2 d33/2 d37/2 " ++
  "d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 " ++
  "d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 d37/2 e37/2 e37/2 e37/2 e37/2 d37/2 d37/2 d37/2 " ++
  "d37/2"

#guard flipDigest false hello ==
  "m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m3/0 m3/0 " ++
  "m3/0 m3/0 m3/0 m3/0 m3/0 m3/0 e51/13 m4/0 m4/0 e51/13 m4/0 m4/0 m4/0 m4/0 d5/0 d5/0 d5/0 " ++
  "d5/0 d5/0 d5/0 d5/0 d5/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d7/0 d7/0 d7/0 d7/0 d7/0 " ++
  "d7/0 d7/0 d7/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 " ++
  "d9/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/0 d41/0 d41/0 d18/0 d18/0 d18/0 d18/0 e51/13 d41/0 d41/0 d41/0 d41/0 d41/0 d41/0 " ++
  "d41/0 d41/0 d41/13 d41/13 d41/0 d41/0 d41/0 d41/0 d41/0 d41/0 d26/0 d38/0 d38/0 d38/0 d26/0 " ++
  "d38/0 d26/0 d41/13 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 d26/0 d39/0 d39/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d38/0 d39/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 " ++
  "d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 " ++
  "d32/0 d32/0 d32/0 d32/0 d36/0 d28/0 d36/0 d39/0 d40/0 d32/0 d32/0 d32/0 d32/0 d32/0 d32/0 " ++
  "d32/0 d31/0 e51/13 e51/13 d30/0 d41/0 d30/0 d38/0 d31/0 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 " ++
  "e51/13 e51/13 d38/0 d38/0 d38/0 d38/0 e51/13 e51/13 d38/0 d38/0 d40/0 d40/0 d40/0 d39/0 " ++
  "d39/0 d33/0 d40/0 d38/0 d41/0 d41/0 d42/0 d35/0 d42/0 d39/0 d39/0 d40/0 d36/0 d38/125 " ++
  "d43/23 d40/0 d41/0 d40/0 d40/0 d41/0 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 " ++
  "d42/116 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/13 " ++
  "d41/13 d38/0 d41/14 d41/13 d41/13 d40/11 d41/13 d41/13 d41/14 d40/11 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d40/10 d41/14 d41/13 o51/0 o51/0 o51/0 o51/0 d41/13 d41/13 " ++
  "d41/12 d41/11 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d43/13 d43/13 d43/13 " ++
  "d43/13 d43/13 d43/13 d43/13 d43/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 " ++
  "d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d46/13 d46/13 d46/13 d46/13 d46/13 " ++
  "d46/13 d46/13 d46/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13"

#guard flipDigest true hello ==
  "m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m1/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m2/0 m3/0 m3/0 " ++
  "m3/0 m3/0 m3/0 m3/0 m3/0 m3/0 e51/13 m4/0 m4/0 e51/13 m4/0 m4/0 m4/0 m4/0 d5/0 d5/0 d5/0 " ++
  "d5/0 d5/0 d5/0 d5/0 d5/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d6/0 d7/0 d7/0 d7/0 d7/0 d7/0 " ++
  "d7/0 d7/0 d7/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d8/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 d9/0 " ++
  "d9/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d10/0 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/0 d41/0 d41/0 d18/0 d18/0 d18/0 d18/0 e51/13 d41/0 d41/0 d41/0 d41/0 d41/0 d41/0 " ++
  "d41/0 d41/0 d41/13 d41/13 d41/0 d41/0 d41/0 d41/0 d41/0 d41/0 d26/0 d38/0 d38/0 d38/0 d26/0 " ++
  "d38/0 d26/0 d41/13 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 d26/0 d39/0 d39/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d38/0 d39/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 " ++
  "d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 " ++
  "d39/0 d39/0 d39/0 d41/0 d39/0 d39/0 d41/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d39/0 d41/0 " ++
  "d32/0 d32/0 d32/0 d32/0 d36/0 d28/0 d36/0 d39/0 d40/0 d32/0 d32/0 d32/0 d32/0 d32/0 d32/0 " ++
  "d32/0 d31/0 e51/13 e51/13 d30/0 d41/0 d30/0 d38/0 d31/0 d38/0 d38/0 d38/0 d38/0 d38/0 d38/0 " ++
  "e51/13 e51/13 d38/0 d38/0 d38/0 d38/0 e51/13 e51/13 d38/0 d38/0 d40/0 d40/0 d40/0 d39/0 " ++
  "d39/0 d33/0 d40/0 d38/0 d41/0 d41/0 d42/0 d35/0 d42/0 d39/0 d39/0 d40/0 d36/0 d38/125 " ++
  "d43/23 d40/0 d41/0 d40/0 d40/0 d41/0 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 " ++
  "d42/116 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/14 d41/13 d41/13 d41/13 " ++
  "d41/13 d38/0 d41/14 d41/13 d41/13 d40/11 d41/13 d41/13 d41/14 d40/11 d41/13 d41/13 d41/13 " ++
  "d41/13 d41/13 d41/13 d41/13 d40/10 d41/14 d41/13 o51/0 o51/0 o51/0 o51/0 d41/13 d41/13 " ++
  "d41/12 d41/11 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d42/13 d43/13 d43/13 d43/13 " ++
  "d43/13 d43/13 d43/13 d43/13 d43/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 d44/13 " ++
  "d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d45/13 d46/13 d46/13 d46/13 d46/13 d46/13 " ++
  "d46/13 d46/13 d46/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d47/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 d51/13 " ++
  "d51/13 d51/13 d51/13 d51/13"

-- Chunkings.

/-- The next state of a linear congruential generator (Knuth's MMIX constants). -/
def lcg (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- The input windows a request asks for, picked by the top bits of a random number. -/
def inWindows : Array Nat := #[0, 1, 1, 2, 3, 5, 8, 40]

/-- The output windows a request asks for. -/
def outWindows : Array Nat := #[0, 1, 2, 3, 5, 8, 13, 200]

/-- `n` pseudo-random requests `(availIn, availOut)` from the generator state `x`. -/
def chunking (x : UInt64) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 =>
    let x := lcg x
    let y := lcg x
    (inWindows[(x >>> 61).toNat]!, outWindows[(y >>> 61).toNat]!) :: chunking y n

/-- What `decompressStream` makes of a stream it accepts: its output and its length. -/
def expected (input : ByteArray) : ByteArray × Nat :=
  match decompressStream input with
  | .ok r => r
  | .error _ => (ByteArray.empty, 0)

/-- Whether a call is `BZ_SEQUENCE_ERROR` and does nothing. -/
def refused (s : Step) : Bool :=
  s.status == .sequenceError && s.consumed == 0 && s.produced.size == 0

/-- Whether some call of the run returned `BZ_STREAM_END`. -/
def reachesEnd (steps : List Step) : Bool := steps.any (·.status == .streamEnd)

/-- The checks on one run of `input`, which is a valid stream, through `reqs`:
* `Init` and `End` are `BZ_OK`, and `End` leaves nothing allocated;
* no call consumes more than its request offers;
* what is reported so far is the start of `decompressStream`'s output;
* if a call returns `BZ_STREAM_END`, what was reported is all of that output, the input
  consumed is `decompressStream`'s count, and every later call is refused. -/
def runOk (input : ByteArray) (small : Bool) (reqs : List (Nat × Nat)) : Bool :=
  let steps := Decompress.run small input reqs
  let (out, used) := expected input
  let cs := (steps.drop 1).dropLast
  let reported := output steps
  (steps.head?.map (·.status)) == some .ok &&
  (steps.getLast?.map fun s => (s.status, s.allocs)) == some (.ok, 0) &&
  (reqs.zip cs).all (fun (r, s) => s.consumed ≤ r.1) &&
  reported.size ≤ out.size && out.extract 0 reported.size == reported &&
  (!reachesEnd steps ||
    (reported == out && Bzip2.Oracle.Stream.used steps == used &&
      ((cs.dropWhile fun s => s.status != .streamEnd).drop 1).all refused))

/-- The requests of the run in mode `small` with seed `seed`: `n` pseudo-random requests, then
`tail`. -/
def requests (seed n : Nat) (tail : List (Nat × Nat)) : List (Nat × Nat) :=
  chunking (lcg (lcg seed.toUInt64)) n ++ tail

/-- Whether every run of `input` over `seeds` chunkings of `n` requests followed by `tail`,
in both modes, passes `runOk`. -/
def allRunsOk (input : ByteArray) (n : Nat) (tail : List (Nat × Nat)) (seeds : Nat) : Bool :=
  [false, true].all fun small =>
    (List.range seeds).all fun seed => runOk input small (requests seed n tail)

/-- How many of those runs reach `BZ_STREAM_END`. -/
def endings (input : ByteArray) (n : Nat) (tail : List (Nat × Nat)) (seeds : Nat) : Nat :=
  let runs := [false, true].flatMap fun small => (List.range seeds).map fun seed =>
    Decompress.run small input (requests seed n tail)
  (runs.filter reachesEnd).length

-- The streams `decompressStream` accepts, and the output and length it gives.
#guard [empty, ab9, hello, runs, twoBlocks, randomised, ab9Junk].all fun z =>
  (decompressStream z).toOption.isSome
#guard (expected ab9Junk).2 == ab9.size
#guard (expected randomised).1.size == 1400

-- Seeded chunkings of 70 requests: some runs reach the end, and all that do are right.
#guard [empty, ab9, hello, runs, twoBlocks, randomised, ab9Junk].all fun z =>
  allRunsOk z 70 [] 10
-- Chunkings of 20 requests, then two with all the room: every run reaches the end.
#guard [empty, ab9, hello, runs, twoBlocks, randomised, ab9Junk].all fun z =>
  allRunsOk z 20 [(big, big), (big, big)] 10 &&
    endings z 20 [(big, big), (big, big)] 10 == 20

end Bzip2.Test.StreamDecompress
