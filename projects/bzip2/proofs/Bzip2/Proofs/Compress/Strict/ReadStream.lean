import Bzip2.Proofs.Compress.StreamBits
import Bzip2.Proofs.Compress.Strict.ReadBlock

/-!
# The strict reader reads the stream the compressor writes

`Bzip2.Proofs.Compress.StreamBits.readStream_compress` says that the specification's `readStream`,
with `Quirks.upstream`, reads what `Stream.compress` writes as the level and the decodings of the
blocks of `Blocks.split`, and leaves no bits. This module proves the same for `Quirks.strict`,
which adds to the stream reader (`Bzip2.Spec.Format.readStream`):

* the padding bits after the combined CRC are zero (`ignorePaddingBits`, `discardPadding`). The
  writer pads the last byte with zero bits (`bsFinishWrite`, `compress.c:46-54`), and
  `StreamBits.bits_compress` says that what follows the combined CRC is fewer than 8 zero bits;
* the checks of each block (`Strict.ReadBlock.reads_readBlock`).

That nothing follows the stream is that `readStream` leaves no bits: the padding fills the last
byte and `discardPadding` takes all of it (`reads_discardPadding`). `Spec.Format.decode` then has
no later stream to read and no trailing garbage (`allowTrailingGarbage`), see
`Strict.decodes_of_valid`.

The proofs are those of `reads_discardPadding`, `reads_readBlocks`, `reads_readStream` and
`readStream_compress` of `Bzip2.Proofs.Compress.StreamBits`, with the strict reader of a block and
the padding check, which holds. The stream's header and trailer, and the writer's bits, are those
lemmas' (`StreamBits.bits_compress`, `reads_expect`, `headerBits_eq`).
-/

namespace Bzip2.Proofs.Compress.Strict.ReadStream

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Parse Bzip2.Proofs.Compress.Block
  Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Compress.Strict.Counts
  Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

/-- Fewer than 8 bits are left to `discardPadding`, all zero: the strict reader reads them all and
finds them zero (`Quirks.ignorePaddingBits`). -/
theorem reads_discardPadding (pad : Nat) (hpad : pad < 8) :
    Reads (Spec.Format.discardPadding .strict) (List.replicate pad false) () [] := by
  unfold Spec.Format.discardPadding
  refine Reads.get ?_
  have hlen : (List.replicate pad false).length % 8 = pad := by
    rw [List.length_replicate]
    omega
  dsimp only
  rw [hlen]
  have h := reads_readNat pad 0 (Nat.two_pow_pos pad) []
  rw [written_zero, List.append_nil] at h
  exact Reads.bind h (reads_require _ (by simp) _ _)

/-- Reading the blocks after the header: the blocks, the end-of-stream magic, the combined CRC and
fewer than 8 zero bits of padding. The strict reader returns what it had read before, followed by
what the blocks decode to, and leaves nothing. -/
theorem reads_readBlocks (level : Nat) (pad : Nat) (hpad : pad < 8) :
    ∀ (bs : List Blocks.Block), (∀ b ∈ bs, Good level b) →
      (∀ b ∈ bs, CountsOk b.data.data.toList) → ∀ (fuel : Nat), bs.length < fuel →
      ∀ (output : List UInt8) (c : UInt32),
      Reads (Spec.Format.readBlocks .strict level fuel output c.toBitVec)
        (bs.flatMap blockBits ++ trailerMagic ++
          written 32 (bs.foldl (fun c b => Crc.combine c b.crc) c).toNat ++
          List.replicate pad false)
        (output ++ (bs.map fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  intro bs
  induction bs with
  | nil =>
    intro _ _ fuel hfuel output c
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    unfold Spec.Format.readBlocks
    simp only [List.flatMap_nil, List.nil_append, List.foldl_nil, List.map_nil, List.flatten_nil,
      List.append_nil]
    rw [trailerMagic_eq]
    simp only [List.append_assoc]
    refine Reads.bind (reads_byte 0x17 (by omega) _) ?_
    simp only [ite_true]
    refine Reads.bind (reads_expect .data [0x72, 0x45, 0x38, 0x50, 0x90] (by decide) _) ?_
    refine Reads.bind (reads_readNat 32 c.toNat c.toNat_lt _) ?_
    refine Reads.bind (reads_require _ (by simp) _ _) ?_
    refine Reads.bind (reads_discardPadding pad hpad) ?_
    exact Reads.pure _ _
  | cons b bs ih =>
    intro hbs hcs fuel hfuel output c
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hb : Good level b := hbs b (List.mem_cons_self ..)
    have hcb : CountsOk b.data.data.toList := hcs b (List.mem_cons_self ..)
    have hf : bs.length < f := by simp at hfuel; omega
    unfold Spec.Format.readBlocks
    simp only [List.flatMap_cons, List.foldl_cons, blockBits, blockMagic_eq, List.append_assoc]
    refine Reads.bind (reads_byte 0x31 (by omega) _) ?_
    simp only [show (0x31 : Nat) = 0x17 ↔ False by decide, ite_false]
    refine Reads.bind (reads_require _ (by simp) _ _) ?_
    refine Reads.bind (reads_expect .data [0x41, 0x59, 0x26, 0x53, 0x59] (by decide) _) ?_
    refine Reads.bind (ReadBlock.reads_readBlock hb hcb _) ?_
    have h := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) f hf
      (output ++ Spec.Rle1.decodeRle1 b.data.data.toList) (Crc.combine c b.crc)
    rw [← Bzip2.Proofs.Crc.combine_eq_spec]
    simpa [List.append_assoc] using h

open Spec.Format in
/-- The strict `readStream` reads the bits of a stream of good blocks with RLE1 counts of at most
251 and fewer than 8 zero bits of padding: it returns the level and the decodings of the blocks in
turn, and leaves no bits. -/
theorem reads_readStream (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (bs : List Blocks.Block)
    (hbs : ∀ b ∈ bs, Good level b) (hcs : ∀ b ∈ bs, CountsOk b.data.data.toList) (pad : Nat)
    (hpad : pad < 8) :
    Reads (readStream .strict) (streamBits level bs ++ List.replicate pad false)
      (level, (bs.map fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  unfold readStream streamBits
  rw [headerBits_eq]
  simp only [List.append_assoc]
  refine Reads.bind (reads_expect .magic [0x42, 0x5a, 0x68] (by decide) _) ?_
  refine Reads.bind (reads_byte (0x30 + level) (by omega) _) ?_
  refine Reads.bind (reads_require _ ?_ _ _) ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [Nat.add_sub_cancel_left]
  refine Reads.get ?_
  refine Reads.bind ?_ (Reads.pure _ _)
  have hlen := length_le_flatMap bs
  have hmagic : trailerMagic.length = 48 := by decide
  have h := reads_readBlocks level pad hpad bs hbs hcs
    (bs.flatMap blockBits ++ (trailerMagic ++ (written 32 (combinedCrc bs).toNat ++
      List.replicate pad false))).length
    (by simp only [List.length_append]; omega) [] 0
  simp only [List.nil_append, List.append_assoc] at h
  exact h

/-- The strict `readStream` reads what `Stream.compress` writes, when every block of the split is
good and has RLE1 counts of at most 251: it returns the level and the decodings of the blocks of
`Blocks.split` in turn, and leaves no bits. -/
theorem readStream_compress (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (hbs : ∀ b ∈ (Blocks.split level input).toList, Good level b)
    (hcs : ∀ b ∈ (Blocks.split level input).toList, CountsOk b.data.data.toList) :
    Spec.Format.readStream .strict
        (Spec.Format.bits (Stream.compress level input).data.toList) =
      .ok ((level, ((Blocks.split level input).toList.map
        fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten), []) := by
  obtain ⟨pad, hpad, hbits⟩ := bits_compress level hl.2 input hbs
  have h := reads_readStream level hl _ hbs hcs pad hpad
  rw [← hbits] at h
  exact h

end Bzip2.Proofs.Compress.Strict.ReadStream
