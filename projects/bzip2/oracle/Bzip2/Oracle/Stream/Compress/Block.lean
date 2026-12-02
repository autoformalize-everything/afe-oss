import Bzip2.Oracle.BitIO
import Bzip2.Oracle.Crc
import Bzip2.Oracle.Compress.Blocks
import Bzip2.Oracle.Compress.ExactBwt
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Oracle.Compress.Mtf
import Bzip2.Oracle.Compress.Stream

/-!
# Oracle: closing a block in the resumable compressor

`BZ2_compressBlock` (`compress.c:602-667`) as the streaming API sees it. The one-shot writer
(`Bzip2.Oracle.Compress.Stream`) writes the whole stream into one bit sequence. The library does
the same, but hands the bytes to the caller block by block, and a closing does not release all
the bits it wrote:

* `bsW` (`compress.c:73-78`) first moves every whole byte of the bit buffer to `zbits`
  (`bsNEEDW`, `compress.c:58-67`), then adds its bits. So when a block is closed, the whole bytes
  before the *last* `bsW` call of the closing are in `zbits`, and the bits of that call stay in
  the buffer, with the bits below one byte that were there before it: fewer than 32 bits in all,
  for `bsBuff` has 32. They are released by the next `bsW` of a later closing, or, after the last
  block, by `bsFinishWrite` (`compress.c:46-54`, called at `compress.c:665`), which pads the last
  byte with zero bits.
* The last `bsW` call of a closing that wrote a block is the code of its final symbol, the end
  of block (the loop over the groups of symbols, `compress.c:548-593`, writes them in order, in
  the fast track and in the slow version alike); `writeBlock` returns the number of bits of that
  call.
* A closing of an empty block (`nblock = 0`) writes no block (`compress.c:604`,
  `compress.c:630`) and leaves the combined CRC alone (`compress.c:607-608`). It writes bits
  only for the stream header, at the first closing (`blockNo = 1`, `compress.c:622-628`; every
  closing counts in `blockNo`, `bzlib.c:125`, empty or not), and for the trailer at the last
  (`compress.c:657-666`). A closing that writes nothing releases nothing: the bit buffer keeps
  what an earlier closing left, for the next `bsW`.

Reuse: the parts of the one-shot writer (`Stream.writeMap`, `Stream.writeSelectors`,
`Stream.writeLengths`, `Stream.writeSymbols`) and `ExactBwt.bwt`, `Mtf.generateMtf` and
`Huffman.choose` are those of `compress`; only the glue of `Stream.writeBlock` is repeated here,
because it fixes the work factor of the block sort at 30 (`blocksort.c:1063-1066`), and a stream
has its own (`s->workFactor`, `bzlib.c:196`).

Choices: the bit buffer is a `BitIO.BitWriter` whose `buf` holds the whole bytes not yet released
(at most 3) and whose `acc` holds the bits of the partial byte; `bsBuff` and `bsLive` of the
library are its bits as one number and their count.
-/

namespace Bzip2.Oracle.Stream.Compress.Block

open Bzip2.Oracle.BitIO
open Bzip2.Oracle.Compress
open Bzip2.Oracle.Compress.Stream (writeBytes writeLengths writeMap writeSelectors writeSymbols
  writeUInt32)

/-- `writeBlock workFactor w block` writes one nonempty block after the bits of `w`
(`compress.c:630-653`) as `Compress.Stream.writeBlock` does, with the block sort at the work
factor `workFactor` (`s->workFactor`). It also returns the number of bits of the last `bsW`
call, the code of the end of block (`compress.c:548-593`). -/
def writeBlock (workFactor : Nat) (w : BitWriter) (block : Blocks.Block) : BitWriter × Nat :=
  Id.run do
    let mut w := writeBytes w #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59]
    w := writeUInt32 w block.crc
    w := w.writeBit false
    let (last, origPtr) := ExactBwt.bwt block.data workFactor
    w := w.writeBits 24 origPtr.toUInt32
    let mtf := Mtf.generateMtf last block.inUse
    let tables := Huffman.choose mtf.syms (mtf.nInUse + 2)
    w := writeMap w block.inUse
    w := writeSelectors w tables
    w := writeLengths w tables
    w := writeSymbols w mtf.syms tables
    let table := tables.selector[(mtf.syms.size - 1) / Huffman.groupSize]!
    return (w, tables.len[table]![mtf.syms[mtf.syms.size - 1]!.toNat]!)

/-- What closing a block leaves: the bytes it released, the bit buffer after it and the
combined CRC. -/
structure Closed where
  /-- The bytes written to `zbits` (`numZ` of them), which `copy_output_until_stop` hands out. -/
  zbits : ByteArray
  /-- The bit buffer after the closing: the whole bytes and the bits not released yet. -/
  bits : BitWriter
  /-- `s->combinedCRC` after the closing (`compress.c:607-608`). -/
  combinedCRC : UInt32

/-- `BZ2_compressBlock s isLast` (`compress.c:602-667`) for the block `rl` (the post-RLE1 bytes,
`s->nblock` of them, with their CRC and symbol map, and the run still pending, which is not part
of the block), the stream's block size `level` and `workFactor`, the number `blockNo` of this
closing, the combined CRC before it and the bit buffer before it. -/
def closeBlock (level workFactor blockNo : Nat) (combinedCRC : UInt32) (bits : BitWriter)
    (rl : Blocks.State) (isLast : Bool) : Closed := Id.run do
  let nonEmpty := 0 < rl.block.size
  let block := rl.toBlock
  let combined := if nonEmpty then Crc.combine combinedCRC block.crc else combinedCRC
  let mut w := bits
  let mut lastBits := 0
  if blockNo == 1 then
    w := writeBytes w #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]
    lastBits := 8
  if nonEmpty then
    (w, lastBits) := writeBlock workFactor w block
  if isLast then
    w := writeBytes w #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]
    return { zbits := (writeUInt32 w combined).finish, bits := {}, combinedCRC := combined }
  if lastBits == 0 then
    return { zbits := .empty, bits := w, combinedCRC := combined }
  let released := (w.bitLen - lastBits) / 8
  return { zbits := w.buf.extract 0 released
           bits := { w with buf := w.buf.extract released w.buf.size }
           combinedCRC := combined }

end Bzip2.Oracle.Stream.Compress.Block
