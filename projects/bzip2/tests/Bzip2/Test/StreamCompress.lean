import Bzip2.Oracle.Compress
import Bzip2.Oracle.Decompress
import Bzip2.Oracle.Stream.Compress

/-!
# Resumable compressor tests: libbz2's answers

Calls on the resumable compressor (`Bzip2.Oracle.Stream.Compress`) and the answers the vendored
libbz2 gives to the same calls, with a counting allocator (`Compress.run`, the driver of
`checks/oracle/stream/compress.lean`, makes the calls: Init, one `BZ2_bzCompress` per request,
End; one `Step` each). The expected values were produced by running these calls against libbz2
(`bzlib.c:148-484`) built from `upstream/`. They cover what the check's examples do not:

* The bit buffer: a closing releases the bytes before the last `bsW`, so the fourth byte of the
  stream header, and the last code of a block with the bits before it, come out with the next
  closing (`compress.c:58-78`, `compress.c:602-667`).
* A `BZ_FINISH` that can make no progress is `BZ_SEQUENCE_ERROR` and changes the mode and closes
  the block all the same (`bzlib.c:434-437`, `bzlib.c:456-457`).
* `BZ_FLUSH` with little room for output, and in flushing mode every other action
  (`bzlib.c:442-450`).
* An allocation failing at each place in Init (`bzlib.c:168-187`).
* The work factor: it decides when the main sort gives up for the fallback sort, which changes
  the BWT pointer of a block that repeats a pattern (`blocksort.c:1063-1080`). The pointers
  are libbz2's, for 10000- and 15000-byte blocks made of a pattern from `sample` repeated
  (`origPtr` is the 24 bits after the block's CRC and randomisation bit, `compress.c:648-650`).
* The input stage fills a block to `nblockMAX` and no further (`bzlib.c:296-307`): a block of
  `100000 - 19` bytes, which the interpreter can fill but not compress in a few seconds. The
  streams that cross a block boundary are left to the compiled differential fuzzer, whose seeds
  `full-block-run` and `full-block-finish` (`fuzz/vm/make_seeds.py`) fill a block.
-/

open Bzip2.Oracle Bzip2.Oracle.Stream

namespace Bzip2.Test.StreamCompress

/-- The input of most of the calls below, 30 bytes. -/
def text : ByteArray := "banana bandana, banana cabana!".toUTF8

-- an empty stream flushed at once: the header's first three bytes are released, the fourth stays in
-- the bit buffer until the end
#guard (Compress.run 3 0 ByteArray.empty
    [(.flush, 0, 100), (.flush, 0, 100), (.finish, 0, 100)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 0, [66, 90, 104], 4),
   ("BZ_RUN_OK", 0, [], 4),
   ("BZ_STREAM_END", 0, [51, 23, 114, 69, 56, 80, 144, 0, 0, 0, 0], 4),
   ("BZ_OK", 0, [], 0)]

-- two blocks closed by BZ_FLUSH: the bytes the first closing holds back come out with the second
-- block
#guard (Compress.run 1 0 "abababcdcd".toUTF8
    [(.run, 5, 100), (.flush, 0, 100), (.run, 5, 100), (.flush, 0, 100),
     (.finish, 0, 100)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 5, [], 4),
   ("BZ_RUN_OK", 0, [66, 90, 104, 49, 49, 65, 89, 38, 83, 89, 86, 56, 221, 128, 0, 0, 1, 1, 0, 48,
     0, 32, 0, 33, 0, 130], 4),
   ("BZ_RUN_OK", 5, [], 4),
   ("BZ_RUN_OK", 0, [39, 49, 65, 89, 38, 83, 89, 146, 36, 91, 140, 0, 0, 0, 1, 0, 28, 0, 32, 0, 33,
     38, 65, 152, 134], 4),
   ("BZ_STREAM_END", 0, [56, 187, 146, 41, 194, 132, 129, 242, 175, 4, 96], 4),
   ("BZ_OK", 0, [], 0)]

-- BZ_FINISH with no room for output makes no progress: a sequence error, but the block is closed
-- and the mode is finishing
#guard (Compress.run 9 0 text
    [(.run, 30, 0), (.finish, 0, 0), (.finish, 0, 2), (.finish, 0, 100)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 30, [], 4),
   ("BZ_SEQUENCE_ERROR", 0, [], 4),
   ("BZ_FINISH_OK", 0, [66, 90], 4),
   ("BZ_STREAM_END", 0, [104, 57, 49, 65, 89, 38, 83, 89, 2, 19, 215, 44, 0, 0, 9, 17, 0, 96, 4, 60,
     1, 32, 0, 33, 34, 6, 132, 48, 34, 172, 32, 115, 58, 53, 146, 45, 180, 188, 93, 201, 20, 225,
     66, 64, 8, 79, 92, 176], 4),
   ("BZ_OK", 0, [], 0)]

-- BZ_FLUSH a few bytes of output at a time: BZ_FLUSH_OK until the block is out, then BZ_RUN_OK
#guard (Compress.run 2 0 (text.extract 0 20)
    [(.run, 20, 0), (.flush, 0, 5), (.flush, 0, 5), (.flush, 0, 100),
     (.finish, 0, 100)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 20, [], 4),
   ("BZ_FLUSH_OK", 0, [66, 90, 104, 50, 49], 4),
   ("BZ_FLUSH_OK", 0, [65, 89, 38, 83, 89], 4),
   ("BZ_RUN_OK", 0, [144, 94, 213, 33, 0, 0, 6, 17, 0, 64, 4, 52, 1, 32, 0, 33, 132, 218, 131, 0,
     149, 9, 3, 52, 213], 4),
   ("BZ_STREAM_END", 0, [175, 23, 114, 69, 56, 80, 144, 144, 94, 213, 33], 4),
   ("BZ_OK", 0, [], 0)]

-- BZ_FLUSH offered the input, with room for three bytes
#guard (Compress.run 4 0 (text.extract 0 20)
    [(.flush, 20, 3), (.flush, 0, 100), (.finish, 0, 100)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_FLUSH_OK", 20, [66, 90, 104], 4),
   ("BZ_RUN_OK", 0, [52, 49, 65, 89, 38, 83, 89, 144, 94, 213, 33, 0, 0, 6, 17, 0, 64, 4, 52, 1, 32,
     0, 33, 132, 218, 131, 0, 149, 9, 3, 52, 213], 4),
   ("BZ_STREAM_END", 0, [175, 23, 114, 69, 56, 80, 144, 144, 94, 213, 33], 4),
   ("BZ_OK", 0, [], 0)]

-- in flushing mode only BZ_FLUSH is allowed
#guard (Compress.run 5 30 text
    [(.run, 10, 100), (.flush, 0, 2), (.run, 1000000, 1000000), (.finish, 1000000, 1000000),
     (.finish, 0, 1000000)]).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 10, [], 4),
   ("BZ_FLUSH_OK", 0, [66, 90], 4),
   ("BZ_SEQUENCE_ERROR", 0, [], 4),
   ("BZ_SEQUENCE_ERROR", 0, [], 4),
   ("BZ_SEQUENCE_ERROR", 0, [], 4),
   ("BZ_OK", 0, [], 0)]

-- allocation number 0 fails
#guard (Compress.run 1 0 text
    [(.run, 5, 5)] (some 0)).map Step.view ==
  [("BZ_MEM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0)]

-- allocation number 1 fails
#guard (Compress.run 1 0 text
    [(.run, 5, 5)] (some 1)).map Step.view ==
  [("BZ_MEM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0)]

-- allocation number 3 fails
#guard (Compress.run 1 0 text
    [(.run, 5, 5)] (some 3)).map Step.view ==
  [("BZ_MEM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0),
   ("BZ_PARAM_ERROR", 0, [], 0)]

-- allocation number 4 would fail, but Init makes only four
#guard (Compress.run 1 0 text
    [(.run, 5, 5)] (some 4)).map Step.view ==
  [("BZ_OK", 0, [], 4),
   ("BZ_RUN_OK", 5, [], 4),
   ("BZ_OK", 0, [], 0)]

/-! ### The work factor -/

/-- `len` bytes from a linear congruential generator: the values `base` to `base + alpha - 1`. -/
def sample (seed len alpha base : Nat) : ByteArray := Id.run do
  let mut s := seed
  let mut b := ByteArray.empty
  for _ in [0:len] do
    s := (s * 1103515245 + 12345) % 2147483648
    b := b.push (base + (s / 65536) % alpha).toUInt8
  return b

/-- The first `n` bytes of `pattern` repeated. -/
def repeated (pattern : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do
    b := b.push pattern[i % pattern.size]!
  return b

/-- A block of 10000 bytes that repeats a pattern of 1000 bytes ten times. -/
def blockA : ByteArray := repeated (sample 1 1000 3 97) 10000

/-- A block of 10000 bytes that repeats a pattern of 500 bytes twenty times. -/
def blockB : ByteArray := repeated (sample 1 500 3 97) 10000

/-- The BWT pointer `origPtr` of the first block of a stream: the 24 bits that follow the stream
header (4 bytes), the block magic (6), the block CRC (4) and the randomisation bit
(`compress.c:622-650`). -/
def origPtr (stream : ByteArray) : Nat :=
  let word := (stream[14]!.toNat <<< 24) ||| (stream[15]!.toNat <<< 16) |||
    (stream[16]!.toNat <<< 8) ||| stream[17]!.toNat
  (word >>> 7) &&& 0xffffff

/-- The stream the calls of `run` write for `block` offered in one `BZ_FINISH` call, at the work
factor `workFactor` and block size 1. -/
def finishOnce (workFactor : Nat) (block : ByteArray) : ByteArray :=
  output (Compress.run 1 workFactor block [(.finish, block.size, 100000)])

/-- `blockA` at the work factor 1. -/
def streamA1 : ByteArray := finishOnce 1 blockA

/-- `blockA` at the work factor 30. -/
def streamA30 : ByteArray := finishOnce 30 blockA

-- The pointer of a block that repeats a pattern depends on the work factor: libbz2's main sort
-- gives up for the fallback sort after `nblock * ((wfact - 1) / 3)` units of work
-- (`blocksort.c:1063-1066`), 1 and 30 are far apart.
#guard origPtr streamA1 == 8139
#guard origPtr streamA30 == 8130

-- The work factor changes nothing else: the streams have one size, and the one at 1 decompresses.
#guard streamA1.size == streamA30.size
#guard match decompressStream streamA1 with
  | .ok (out, used) => out == blockA && used == streamA1.size
  | .error _ => false

-- At the default factor 30 the stream is `compress`'s (`Bzip2.Oracle.compress`).
#guard match compress 1 blockA with
  | .ok z => z == streamA30
  | .error _ => false

-- 30 is the budget `9 * nblock` and 31 is `10 * nblock`: for `blockB` they give one pointer and
-- another.
#guard origPtr (finishOnce 30 blockB) == 8039
#guard origPtr (finishOnce 31 blockB) == 8020

-- The budget per byte of the block, `(wfact - 1) / 3` with `wfact` held to 1..100
-- (`blocksort.c:1063-1066`).
#guard [0, 1, 3, 4, 27, 28, 30, 31, 100, 101, 250].map
    Bzip2.Oracle.Compress.MainSort.budgetPerByte == [0, 0, 0, 1, 8, 9, 9, 10, 33, 33, 33]

/-- `Compress.Block.writeBlock` writes the blocks as `Compress.Stream.writeBlock` does when the
work factor is 30, and returns the length of the last code written. -/
def blocksAgree (input : ByteArray) : Bool :=
  (Bzip2.Oracle.Compress.Blocks.split 1 input).all fun block =>
    ((Compress.Block.writeBlock 30 {} block).1.finish ==
      (Bzip2.Oracle.Compress.Stream.writeBlock {} block).finish)

#guard blocksAgree text
#guard blocksAgree (sample 3 400 5 40)
#guard blocksAgree (repeated (ByteArray.mk #[1, 2, 3]) 90)

-- The last `bsW` of a block writes the code of the end of block: the bits that stay behind.
#guard (Bzip2.Oracle.Compress.Blocks.split 1 text).all fun block =>
  let (w, last) := Compress.Block.writeBlock 30 {} block
  0 < last && last ≤ 17 && (Compress.Block.writeBlock 30 {} block).1.bitLen == w.bitLen

/-! ### Init and End -/

#guard (Compress.init 1 0 {}).1 == .ok
#guard ((Compress.init 1 0 {}).2.1.map (·.workFactor)) == some 30
#guard ((Compress.init 1 77 {}).2.1.map (·.workFactor)) == some 77
#guard ((Compress.init 7 0 {}).2.1.map (·.level)) == some 7
#guard (Compress.init 9 250 {}).1 == .ok
#guard (Compress.init 1 0 {}).2.2 == { live := 4 }
#guard (Compress.init 1 0 { live := 2 }).2.2 == { live := 6 }
#guard (Compress.init 10 0 { live := 2 }).2.2 == { live := 2 }
#guard (Compress.init 1 0 { live := 2, failIn := some 3 }).2.2 == { live := 2 }
#guard (Compress.init 1 0 { failIn := some 4 }).2.2 == { live := 4, failIn := some 0 }
#guard (Compress.init 1 0 { failIn := some 0 }).1 == .memError
#guard match Compress.init 1 0 {} with
  | (_, some s, a) => Compress.close s a == {}
  | _ => false

/-! ### The input stage -/

/-- `n` bytes no two in a row equal: each goes to the block as it is, but the last read, which is
the pending run. -/
def distinct (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do
    b := b.push (i % 251).toUInt8
  return b

-- The block is full at `nblockMAX = 100000 * level - 19` bytes, tested before a byte is read:
-- 99982 bytes are read, the last of them is the pending run.
#guard match ({ level := 1, workFactor := 30 } : Compress.State).copyInput (distinct 100000) 0 with
  | (used, s) => used == 99982 && s.rl.block.size == 99981 && s.rl.ch == some (99981 % 251).toUInt8

-- Flushing and finishing take no more than `avail_in_expect` allows, and count it down.
#guard match ({ level := 1, workFactor := 30, mode := .finishing, availInExpect := 10 } :
    Compress.State).copyInput (distinct 100) 3 with
  | (used, s) => used == 10 && s.availInExpect == 0 && s.rl.block.size == 9

-- Running takes all that is offered.
#guard match ({ level := 1, workFactor := 30 } : Compress.State).copyInput (distinct 100) 3 with
  | (used, s) => used == 97 && s.availInExpect == 0 && s.rl.block.size == 96

end Bzip2.Test.StreamCompress
