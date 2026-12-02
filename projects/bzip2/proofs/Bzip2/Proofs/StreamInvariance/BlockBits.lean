import Bzip2.Proofs.StreamInvariance.Sort
import Bzip2.Proofs.Compress.StreamBits
import Bzip2.Proofs.Rle.SplitFacts
import Bzip2.Oracle.Stream.Compress.Block
import Bzip2.Oracle.Decompress

/-!
# Stream invariance: blocks and streams of any work factor, written and read back (STUB)

STUB: statements only, owned by the fork that proves them. The definitions here are final.

`Bzip2.Proofs.Compress.Block` and `Bzip2.Proofs.Compress.StreamBits` prove, for the work factor
30 that `Stream.writeBlock` uses, that the bits written for a good block are `blockBits` and that
the specification reads the stream of the bits of good blocks back. The resumable compressor has a
work factor of its own, and its `Block.writeBlock` has the same body; here the same is proved for
every work factor, with the pointer of the exact transform for that work factor
(`Bzip2.Proofs.StreamInvariance.Sort`). Everything is that of the modules above with `workFactor`
given to `ExactBwt.bwt`: `lastColumnW`, `origPtrW`, `mtfOfW`, `tablesOfW`, `blockBodyW`,
`blockBitsW`, `streamBitsW`, `GoodW`.
-/

namespace Bzip2.Proofs.StreamInvariance.BlockBits

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Compress.Map
  Bzip2.Proofs.Compress.Selectors Bzip2.Proofs.Compress.Lengths Bzip2.Proofs.Compress.Symbols
  Bzip2.Proofs.Huffman.Tables Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Compress.Parse

/-- What the block lemmas ask of a block, for the work factor `wf`: what `Blocks.split`
establishes of each block, and that the exact transform's pointer for `wf` points at the block. -/
structure GoodW (wf level : Nat) (b : Blocks.Block) : Prop where
  /-- The block size is a level of the library. -/
  levelOk : 1 ≤ level ∧ level ≤ 9
  /-- `inUse` marks exactly the bytes of the block. -/
  inUse : ∀ x : UInt8, b.inUse[x.toNat]! = true ↔ x ∈ b.data.data.toList
  /-- The block is not empty. -/
  pos : 0 < b.data.size
  /-- The block fits in the block size. -/
  size : b.data.size ≤ 100000 * level
  /-- The block's CRC is that of the bytes it decodes to. -/
  crc : b.crc.toBitVec =
    Bzip2.Spec.Crc.blockCrc ((Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).map UInt8.toBitVec)
  /-- The block does not end right after four equal bytes. -/
  notTruncated : ¬ Bzip2.Spec.Rle1.Truncated b.data.data.toList
  /-- The pointer of the exact transform for `wf` points at the block. -/
  ptr : Sort.PointsAtBlockW wf b.data

/-- The last column of the block for the work factor `wf`. -/
def lastColumnW (wf : Nat) (b : Blocks.Block) : ByteArray := (ExactBwt.bwt b.data wf).1

/-- The pointer `origPtr` of the block for the work factor `wf`. -/
def origPtrW (wf : Nat) (b : Blocks.Block) : Nat := (ExactBwt.bwt b.data wf).2

/-- The symbols of the block for the work factor `wf`. -/
def mtfOfW (wf : Nat) (b : Blocks.Block) : Mtf.MtfResult :=
  Mtf.generateMtf (lastColumnW wf b) b.inUse

/-- The coding tables and selectors of the block for the work factor `wf`. -/
def tablesOfW (wf : Nat) (b : Blocks.Block) : Huffman.Tables :=
  Huffman.choose (mtfOfW wf b).syms ((mtfOfW wf b).nInUse + 2)

/-- The bits that follow the block magic, for the work factor `wf`. -/
def blockBodyW (wf : Nat) (b : Blocks.Block) : List Bool :=
  written 32 b.crc.toNat ++ ([false] ++ (written 24 (origPtrW wf b) ++ (mapBits b.inUse ++
    (selBits (tablesOfW wf b).nGroups (tablesOfW wf b).selector.toList ++
    (tablesBits ((tablesOfW wf b).len.toList.map Array.toList) ++
    symBits ((tablesOfW wf b).len.toList.map Array.toList) (tablesOfW wf b).selector.toList
      ((mtfOfW wf b).syms.toList.map UInt16.toNat))))))

/-- The bits of a block, for the work factor `wf`. -/
def blockBitsW (wf : Nat) (b : Blocks.Block) : List Bool :=
  Bzip2.Proofs.Compress.Block.blockMagic ++ blockBodyW wf b

/-- The bits of a stream made of the blocks `bs`, before the padding of its last byte, for the
work factor `wf`. -/
def streamBitsW (wf level : Nat) (bs : List Blocks.Block) : List Bool :=
  headerBits level ++ bs.flatMap (blockBitsW wf) ++ trailerMagic ++
    written 32 (combinedCrc bs).toNat

/-- For the work factor 30 the bits of a block are those of `Bzip2.Proofs.Compress.Block`. -/
theorem blockBitsW_30 (b : Blocks.Block) :
    blockBitsW 30 b = Bzip2.Proofs.Compress.Block.blockBits b := by
  sorry

/-- For the work factor 30 the bits of a stream are those of `StreamBits.streamBits`. -/
theorem streamBitsW_30 (level : Nat) (bs : List Blocks.Block) :
    streamBitsW 30 level bs = streamBits level bs := by
  sorry

/-- A block that has what the run-length stage makes of every block (`Rle.SplitFacts.BlockOk`),
is not cut off after four equal bytes, and has the level's block size, is good for every work
factor. -/
theorem goodW_of_blockOk (wf level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (b : Blocks.Block)
    (hok : Bzip2.Proofs.Rle.SplitFacts.BlockOk (Blocks.nblockMax level) b)
    (htr : ¬ Bzip2.Spec.Rle1.Truncated b.data.data.toList) : GoodW wf level b := by
  sorry

/-- `Block.writeBlock`, the resumable compressor's, appends the bits of the block to a
well-formed writer. -/
theorem writes_writeBlockW (wf level : Nat) (b : Blocks.Block) (hb : GoodW wf level b) :
    Writes (fun w => (Bzip2.Oracle.Stream.Compress.Block.writeBlock wf w b).1)
      (blockBitsW wf b) := by
  sorry

/-- The specification's `readStream` reads the bits of a stream of good blocks and fewer than 8
bits of padding: it returns the level and the decodings of the blocks in turn, and leaves no
bits. -/
theorem reads_readStreamW (wf level : Nat) (hl : 1 ≤ level ∧ level ≤ 9)
    (bs : List Blocks.Block) (hbs : ∀ b ∈ bs, GoodW wf level b) (pad : Nat) (hpad : pad < 8) :
    Reads (Bzip2.Spec.Format.readStream .upstream)
      (streamBitsW wf level bs ++ List.replicate pad false)
      (level, (bs.map fun b => Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  sorry

/-- A byte string whose bits are the stream of good blocks and fewer than 8 bits of padding
decompresses (`decompressStream`) to the blocks' bytes, in turn, and is all of one stream. -/
theorem decompressStream_stream (wf level : Nat) (hl : 1 ≤ level ∧ level ≤ 9)
    (bs : List Blocks.Block) (hbs : ∀ b ∈ bs, GoodW wf level b) (z : ByteArray) (pad : Nat)
    (hpad : pad < 8)
    (hz : Bzip2.Spec.Format.bits z.data.toList =
      streamBitsW wf level bs ++ List.replicate pad false) :
    decompressStream z =
      .ok (ByteArray.mk
        ((bs.map fun b => Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).flatten.toArray),
        z.size) := by
  sorry

end Bzip2.Proofs.StreamInvariance.BlockBits
