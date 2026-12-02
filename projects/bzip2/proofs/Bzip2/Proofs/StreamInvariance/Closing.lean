import Bzip2.Proofs.StreamInvariance.BlockBits

/-!
# Stream invariance: what closing a block appends to the stream (STUB)

STUB: statement only, owned by the fork that proves it.

`Block.closeBlock` (`compress.c:602-667`) is the resumable compressor's closing of a block: it
writes the stream header if it is the first closing, the block if it holds bytes, and, if it is
the last, the trailer, and it hands out the whole bytes it can, keeping back the bits of the last
write (`bsW`). Whatever it hands out and keeps, together they are the bits written: so the bytes
released by all the closings, then those the last one releases with its padding, are the stream.
-/

namespace Bzip2.Proofs.StreamInvariance.Closing

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Huffman.Tables
  Bzip2.Proofs.StreamInvariance.BlockBits

/-- The bits one closing appends to the stream: the header at the first, the block if it has
bytes, and the trailer at the last. -/
def appended (wf level blockNo : Nat) (combined' : UInt32) (rl : Blocks.State) (isLast : Bool) :
    List Bool :=
  (if blockNo = 1 then headerBits level else []) ++
    (if 0 < rl.block.size then blockBitsW wf rl.toBlock else []) ++
    (if isLast then trailerMagic ++ written 32 combined'.toNat else [])

/-- Closing the block `rl` as number `blockNo` of a stream of level `level` with the bit buffer
`bits` (well formed): the combined CRC takes the block's if it has bytes, and the bytes released
and the bits kept are the bits of `bits` followed by `appended`; the last closing keeps nothing
and releases the padded last byte too. -/
theorem closeBlock_spec (level wf blockNo : Nat) (hl : 1 ≤ level ∧ level ≤ 9)
    (combined : UInt32) (bits : BitWriter) (hbits : WF bits) (rl : Blocks.State) (isLast : Bool)
    (hgood : 0 < rl.block.size → GoodW wf level rl.toBlock) :
    let c := Bzip2.Oracle.Stream.Compress.Block.closeBlock level wf blockNo combined bits rl isLast
    c.combinedCRC = (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined) ∧
    (isLast = false → WF c.bits ∧
      Bzip2.Spec.Format.bits c.zbits.data.toList ++ view c.bits =
        view bits ++ appended wf level blockNo c.combinedCRC rl false) ∧
    (isLast = true → c.bits = {} ∧ ∃ pad, pad < 8 ∧
      Bzip2.Spec.Format.bits c.zbits.data.toList =
        view bits ++ appended wf level blockNo c.combinedCRC rl true ++
          List.replicate pad false) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Closing
