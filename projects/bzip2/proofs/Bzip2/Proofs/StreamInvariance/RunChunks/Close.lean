import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.Compress
import Bzip2.Proofs.StreamInvariance.RunChunks.Eager
import Bzip2.Proofs.StreamInvariance.RunChunks.Writer

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: a closing writes what the one-shot writer writes

`Block.closeBlock` is `BZ2_compressBlock` (`compress.c:602-667`) in the resumable compressor. It
writes, after the bits the bit buffer keeps, the stream header at the first closing
(`compress.c:622-628`), the block if it is not empty (`compress.c:630-653`), and the trailer at the
last (`compress.c:657-666`), as the one-shot writer `Compress.Stream.compress` does
(`Stream.writeBlock`, with the work factor 30 of a stream whose work factor was 0,
`bzlib.c:164`). A closing that is not the last hands out some whole bytes and keeps the rest in
the bit buffer (`closeBlock_eq`). So when the bytes handed out so far, before the bit buffer, are
the one-shot writer after the blocks closed before (`W`), they are after the closing too, with
the block (`closeBlock_mid`); and the last closing hands out the rest of the one-shot stream
(`closeBlock_last`).

The block lemmas need the blocks to be `Compress.Block.Good`; every block of `Blocks.split` is
(`good_of_mem_split`, as in `Compress.valid`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Close

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.StreamInvariance.RunChunks.Writer
open Bzip2.Oracle.Compress.Blocks (Block)
open Bzip2.Proofs.Compress.StreamBits (combinedCrc streamWriter)

/-- The writer after the stream header `BZh` and the block size digit (`compress.c:624-627`). -/
def hdr (level : Nat) : BitWriter :=
  Compress.Stream.writeBytes BitWriter.empty #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8]

/-- The one-shot writer after the header and the blocks `bs` (`compress.c:622-653`). -/
def W (level : Nat) (bs : List Block) : BitWriter :=
  bs.foldl (fun w b => Compress.Stream.writeBlock w b) (hdr level)

/-- One more block. -/
theorem W_append (level : Nat) (bs : List Block) (b : Block) :
    W level (bs ++ [b]) = Compress.Stream.writeBlock (W level bs) b := by
  simp [W, List.foldl_append]

/-- One more block in the combined CRC (`compress.c:607-608`). -/
theorem combinedCrc_append (bs : List Block) (b : Block) :
    combinedCrc (bs ++ [b]) = Crc.combine (combinedCrc bs) b.crc := by
  simp [combinedCrc, List.foldl_append]

/-- A block of the split is `Good`: what `Blocks.split` establishes of its blocks and the
pointer of the exact transform (as in `Compress.valid`). -/
theorem good_of_mem_split (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (b : Block) (hb : b ∈ Compress.Blocks.split level input) : Compress.Block.Good level b := by
  have hpos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  have hmax := Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split level hl.1 input false b hb
  exact Bzip2.Proofs.Compress.good_of_mem_split level hl input b hb
    (Compress.Exact.pointsAtBlock_of_sorts b.data hpos
      (Compress.Exact.sortsRotations_order Compress.Fallback.Sort.fallbackSortSorts
        (Compress.MainSort.Sort.mainSortSorts_of_parts Compress.MainSort.Quick.quickSort_spec
          Compress.MainSort.Step2.step2_spec) b.data hpos (by omega)))

/-- With the work factor 30, the streaming block writer is the one-shot one. -/
theorem writeBlock_30 (w : BitWriter) (b : Block) :
    (Block.writeBlock 30 w b).1 = Compress.Stream.writeBlock w b := rfl

/-- The whole bytes before `r` handed out, the rest kept: nothing is lost. -/
theorem shift_extract (w : BitWriter) (r : Nat) : shift (w.buf.extract 0 r)
    { buf := w.buf.extract r w.buf.size, acc := w.acc, nbits := w.nbits } = w := by
  have : w.buf.extract 0 r ++ w.buf.extract r w.buf.size = w.buf := by
    apply ByteArray.ext
    simp only [ByteArray.data_append, ByteArray.data_extract]
    rw [← Array.toList_inj]
    simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_of_length_le (l := List.drop r _) (by simp), List.take_append_drop]
  simp [shift, this]

/-- The writer before the trailer: the bits kept, the header at the first closing, then the
block if it is not empty. -/
def before (level blockNo : Nat) (bits : BitWriter) (rl : Compress.Blocks.State) : BitWriter :=
  let w0 := if blockNo = 1 then
    Compress.Stream.writeBytes bits #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8] else bits
  if 0 < rl.block.size then (Block.writeBlock 30 w0 rl.toBlock).1 else w0

/-- What a closing does: the combined CRC takes the block's if it is not empty; the last closing
hands out the bytes of the trailer written after `before`, padded (`compress.c:657-666`); another
hands out whole bytes of `before` and keeps the rest. -/
theorem closeBlock_eq (level blockNo : Nat) (combined : UInt32) (bits : BitWriter)
    (rl : Compress.Blocks.State) (isLast : Bool) :
    let c := Block.closeBlock level 30 blockNo combined bits rl isLast
    c.combinedCRC = (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc
      else combined) ∧
    (isLast = true → c.zbits = (Compress.Stream.writeUInt32 (Compress.Stream.writeBytes
      (before level blockNo bits rl) #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90])
      (if 0 < rl.block.size then Crc.combine combined rl.toBlock.crc else combined)).finish) ∧
    (isLast = false → shift c.zbits c.bits = before level blockNo bits rl) := by
  intro c
  cases isLast <;> by_cases hb : blockNo = 1 <;> by_cases hn : 0 < rl.block.size <;>
    simp [c, Block.closeBlock, before, hb, hn, shift_extract, shift_empty] <;>
    split <;> simp [shift_extract, shift_empty]

/-- What the stream has handed out, before its bit buffer, as a one-shot writer after the
blocks `B`: nothing and an empty buffer before the first closing, else the one-shot writer
after the header and `B`. -/
def Emits (level : Nat) (B : List Block) (O : ByteArray) (bits : BitWriter) : Prop :=
  (B = [] → bits = {} ∧ O = .empty) ∧ (B ≠ [] → shift O bits = W level B)

/-- The writer before the trailer of a closing after the blocks `B`, with the bytes handed out
before it, is the one-shot writer after `B` and the block, if it is not empty; it is well
formed. -/
theorem before_eq (level : Nat) (B : List Block) (O : ByteArray) (bits : BitWriter)
    (hwf : WF bits) (hE : Emits level B O bits) (rl : Compress.Blocks.State)
    (hgood : 0 < rl.block.size → Compress.Block.Good level rl.toBlock) :
    WF (before level (B.length + 1) bits rl) ∧
      shift O (before level (B.length + 1) bits rl) =
        W level (B ++ if 0 < rl.block.size then [rl.toBlock] else []) := by
  by_cases hB : B = []
  · subst hB
    obtain ⟨hbits, hO⟩ := hE.1 rfl
    subst hbits hO
    have hh := writes_writeBytes #[0x42, 0x5a, 0x68, (0x30 + level).toUInt8] _ wf_empty
    by_cases hn : 0 < rl.block.size
    · have hw := Compress.Block.writes_writeBlock (hgood hn) _ hh.1
      simp only [before, List.length_nil, Nat.zero_add, ite_true, hn, writeBlock_30,
        List.nil_append, shift_empty]
      exact ⟨hw.1, rfl⟩
    · simp only [before, List.length_nil, Nat.zero_add, ite_true, hn, ite_false,
        List.append_nil, shift_empty]
      exact ⟨hh.1, rfl⟩
  · have hne : B.length + 1 ≠ 1 := by
      have := List.length_pos_iff.2 hB
      omega
    have hS := hE.2 hB
    by_cases hn : 0 < rl.block.size
    · have hw := Compress.Block.writes_writeBlock (hgood hn) _ hwf
      simp only [before, hne, ite_false, hn, ite_true, writeBlock_30]
      refine ⟨hw.1, ?_⟩
      rw [← Writes.shift (Compress.Block.writes_writeBlock (hgood hn)) O bits hwf, hS, W_append]
    · simp only [before, hne, ite_false, hn, List.append_nil]
      exact ⟨hwf, hS⟩

/-- A closing that is not the last, of a nonempty `Good` block after the blocks `B`: the combined
CRC and the one-shot writer take the block, and the bit buffer stays well formed. -/
theorem closeBlock_mid (level : Nat) (B : List Block) (O : ByteArray) (bits : BitWriter)
    (hwf : WF bits) (hE : Emits level B O bits) (rl : Compress.Blocks.State)
    (hn : 0 < rl.block.size) (hgood : Compress.Block.Good level rl.toBlock) :
    let c := Block.closeBlock level 30 (B.length + 1) (combinedCrc B) bits rl false
    c.combinedCRC = combinedCrc (B ++ [rl.toBlock]) ∧ WF c.bits ∧
      shift (O ++ c.zbits) c.bits = W level (B ++ [rl.toBlock]) := by
  intro c
  obtain ⟨h1, -, h3⟩ := closeBlock_eq level (B.length + 1) (combinedCrc B) bits rl false
  obtain ⟨hwfb, hb⟩ := before_eq level B O bits hwf hE rl (fun _ => hgood)
  simp only [hn, ite_true] at h1 hb
  refine ⟨by rw [combinedCrc_append]; exact h1, ?_, ?_⟩
  · have h := h3 rfl
    have : WF (shift c.zbits c.bits) := by rw [h]; exact hwfb
    exact this
  · rw [← shift_shift, h3 rfl, hb]

/-- The last closing, of a block (empty or `Good`) after the blocks `B`: the bytes handed out
before it and by it are the one-shot stream of `B` and the block, if it is not empty. -/
theorem closeBlock_last (level : Nat) (B : List Block) (O : ByteArray) (bits : BitWriter)
    (hwf : WF bits) (hE : Emits level B O bits) (rl : Compress.Blocks.State)
    (hgood : 0 < rl.block.size → Compress.Block.Good level rl.toBlock) :
    O ++ (Block.closeBlock level 30 (B.length + 1) (combinedCrc B) bits rl true).zbits =
      (streamWriter level (B ++ if 0 < rl.block.size then [rl.toBlock] else [])
        BitWriter.empty).finish := by
  obtain ⟨-, h2, -⟩ := closeBlock_eq level (B.length + 1) (combinedCrc B) bits rl true
  obtain ⟨hwfb, hb⟩ := before_eq level B O bits hwf hE rl hgood
  rw [h2 rfl, ← finish_shift]
  have ht := writes_writeBytes #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]
  have hc : (if 0 < rl.block.size then Crc.combine (combinedCrc B) rl.toBlock.crc
      else combinedCrc B) =
      combinedCrc (B ++ if 0 < rl.block.size then [rl.toBlock] else []) := by
    split
    · rw [combinedCrc_append]
    · rw [List.append_nil]
  rw [← Writes.shift (writes_writeUInt32 _) O _ (ht _ hwfb).1,
    ← Writes.shift ht O _ hwfb, hb, hc]
  rfl

end Bzip2.Proofs.StreamInvariance.RunChunks.Close
