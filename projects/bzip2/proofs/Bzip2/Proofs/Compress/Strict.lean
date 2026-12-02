import Bzip2.Proofs.Compress
import Bzip2.Proofs.Compress.Strict.Counts
import Bzip2.Proofs.Compress.Strict.Fields
import Bzip2.Proofs.Compress.Strict.ReadBlock
import Bzip2.Proofs.Compress.Strict.ReadStream

/-!
# Compression writes a strict stream

`Bzip2.Proofs.Compress.valid` proves that what `Oracle.compress` writes is a valid stream of its
input for `bzip2 -d`, that is, under `Quirks.upstream`, the C decoder with all its leniencies.
`valid_strict` proves it under `Quirks.strict` (`docs/DEVIATIONS.md`): the compressor relies on no
leniency of the C decoder. `decodes_strict` is the corollary that a strict decoder decompresses
the stream back to the input.

What the strict decoder adds to `Quirks.upstream`, and where the writer guarantees it:

* every code table has Kraft sum exactly 1: `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) builds a
  Huffman tree over all `alphaSize` symbols, unused ones with weight 1 (`huffman.c:79-80`), and
  scales the weights down and builds a full tree again when a code is longer than 17 bits
  (`huffman.c:114-146`). This is proved of the oracle's construction, with that loop, in
  `Bzip2.Proofs.Huffman` (`Tree.pass_spec`, `Outer.makeCodeLengths_spec`,
  `Tables.table_lengths`, `choose_lengths`), and put in the strict reader's terms in
  `Strict.Fields.kraftSum_choose`;
* at most 18002 selectors: `sendMTFValues` asserts it (`compress.c:456-458`), and
  `Block.selector_size_bounds` has it from the size of a block;
* RLE1 count bytes of at most 251, as runs end at 255 bytes (`bzlib.c:275-276`):
  `Strict.Counts.countsOk_of_mem_split`;
* zero padding after the combined CRC (`bsFinishWrite`, `compress.c:46-54`:
  `StreamBits.bits_compress`) and nothing after the stream, which is that the strict reader
  leaves no bits (`Strict.ReadStream.readStream_compress`).

The reader's side is `Strict.Fields` (selectors, tables), `Strict.ReadBlock` (a block) and
`Strict.ReadStream` (the stream): each is the lemma of `Bzip2.Proofs.Compress` for the same
reader, with the strict reader and its new check. The writer's side, and what `Block.Good` says
of a block, are the lemmas of `Bzip2.Proofs.Compress` themselves, except for `Strict.Counts`,
which is new: nothing in `Block.Good` said anything about count bytes. The statements hold for
every input, with no hypothesis, as `valid` does.
-/

namespace Bzip2.Proofs.Compress.Strict

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Block

/-- Every block of the split of an input is `Block.Good`: what `Blocks.split` establishes of it,
and that the pointer of the transform points at it, which follows from the two sorts the
compressor uses sorting the rotations, as in `Compress.valid`. -/
theorem good_of_mem_split_of_sorts (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (b : Blocks.Block) (hb : b ∈ Blocks.split level input) : Good level b := by
  have hpos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  have hmax := Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split level hl.1 input false b hb
  refine Compress.good_of_mem_split level hl input b hb ?_
  exact Exact.pointsAtBlock_of_sorts b.data hpos
    (Exact.sortsRotations_order Fallback.Sort.fallbackSortSorts
      (MainSort.Sort.mainSortSorts_of_parts MainSort.Quick.quickSort_spec
        MainSort.Step2.step2_spec) b.data hpos (by omega))

/-- The end result for compression under the strict decoder: what `Oracle.compress` returns is one
complete stream of the requested level that `Quirks.strict` reads back to the input, as
`Compress.valid` says of `Quirks.upstream`. -/
theorem valid_strict (level : Nat) (input z : ByteArray) (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList .strict := by
  obtain ⟨hl, hz⟩ := compress_ok h
  have hgood : ∀ b ∈ (Blocks.split level input).toList, Good level b := fun b hb =>
    good_of_mem_split_of_sorts level hl input b (Array.mem_toList_iff.1 hb)
  have hcounts : ∀ b ∈ (Blocks.split level input).toList, Counts.CountsOk b.data.data.toList :=
    fun b hb => Counts.countsOk_of_mem_split level input false b (Array.mem_toList_iff.1 hb)
  refine ⟨hl.1, hl.2, ?_⟩
  rw [hz, Bzip2.Proofs.Rle.Split.toList_eq, Bzip2.Proofs.Rle.Split.toList_eq,
    ReadStream.readStream_compress level hl input hgood hcounts]
  have hdec := Bzip2.Proofs.Rle.split_decode level input false
  simp only [Bzip2.Proofs.Rle.Split.toList_eq] at hdec ⊢
  rw [hdec]

/-- A valid stream decodes to its input under the same decoder: `Spec.Format.Decodes` for any
quirks. -/
theorem decodes_of_valid {level : Nat} {input output : List UInt8} {q : Spec.Quirks}
    (h : Spec.Format.ValidCompression level input output q) :
    Spec.Format.Decodes output input q := by
  obtain ⟨-, -, h⟩ := h
  unfold Spec.Format.Decodes Spec.Format.decode
  simp [Spec.Format.decodeAll, h]

/-- What `Oracle.compress` returns decodes to its input under the strict decoder
(`Spec.Format.Decodes` with `Quirks.strict`). -/
theorem decodes_strict (level : Nat) (input z : ByteArray)
    (h : Oracle.compress level input = .ok z) :
    Spec.Format.Decodes z.toList input.toList .strict :=
  decodes_of_valid (valid_strict level input z h)

end Bzip2.Proofs.Compress.Strict
