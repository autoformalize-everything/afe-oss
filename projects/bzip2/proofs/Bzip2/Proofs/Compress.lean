import Bzip2.Proofs.Compress.StreamBits
import Bzip2.Oracle.Compress

/-!
# Compression produces a valid stream

`valid`: if `Oracle.compress level input = .ok z`, then `z` is one complete stream of block size
`level` that the specification reads back to `input`, `Spec.Format.ValidCompression`, and in
particular `Spec.Format.Decodes` it to `input` (`decodes`). `Oracle.compress` fails for a level
outside 1 to 9, as the library's `BZ2_bzCompressInit` does (`bzlib.c:159-162`; the wrapper
`BZ2_bzBuffToBuffCompress` checks it too, `bzlib.c:1262-1267`), and otherwise returns
`Stream.compress`, which follows `BZ2_compressBlock` (`compress.c:602-667`): the header, the
blocks of `Blocks.split`, the end-of-stream magic and the combined CRC, with the last byte padded
with zero bits. The proof reads the stream back with the specification's `readStream`, field by
field:

* `Bzip2.Proofs.Compress.Writer`, `Bzip2.Proofs.Compress.Parse`: what the oracle's `BitWriter`
  holds after a write, and what the specification's parsers read from a list of bits.
* `Bzip2.Proofs.Compress.Map`, `Selectors`, `WriteSelectors`, `Lengths`, `WriteLengths`,
  `Symbols`, `WriteSymbols`: for each field of a block (the map of used bytes, the selectors,
  the code lengths, the symbols), the bits `Stream.writeBlock` writes for it and that the
  specification reads them back.
* `Bzip2.Proofs.Compress.MtfFacts`, `MtfSize`, `Exact`: the facts about the symbols
  (`generateMTFValues`, `compress.c:120-231`) and the exact BWT (`BZ2_blockSort`,
  `blocksort.c:1031-1089`) that the field lemmas need.
* `Bzip2.Proofs.Compress.Block`: one block, `Block.writes_writeBlock` and `Block.reads_readBlock`,
  for a block that is `Block.Good`: what `Blocks.split` establishes of each of its blocks
  (`Bzip2.Proofs.Rle.SplitFacts`) and that the pointer of the transform points at the block.
* `Bzip2.Proofs.Compress.StreamBits`: the whole stream, any number of blocks:
  `StreamBits.readStream_compress`.

Everything is proved for any number of blocks, not just one (an empty input has none, since C
writes a block only `if (s->nblock > 0)`, `compress.c:630`). The decoded bytes are those of the
blocks in turn, which `Bzip2.Proofs.Rle.split_decode` shows is the input, and the combined CRC
the specification checks is that of the oracle (`Bzip2.Proofs.Crc.combine_eq_spec`).

What is assumed, and why. The block's last column is the specification's (`Exact.bwt_fst`), but
the pointer `origPtr` is, for a block that is a repetition of a shorter one, the row where the
oracle's copies of C's sorts (`FallbackSort.sort`, `MainSort.sort?`) put rotation 0
(`blocksort.c:1083-1088`), because equal rotations tie. That the pointer points at the block there
needs those two sorts to sort the rotations, which this task does not prove. So `valid` has
the hypothesis `hptr`, for the blocks of the split that are repetitions of a shorter block
(`Compress.Bwt.rootSize` is below their size), and `valid_aperiodic` has none, for inputs
none of whose blocks is such. Followups: prove `Exact.FallbackSortSorts` and
`Exact.MainSortSorts`, that `FallbackSort.sort` (`fallbackSort`, `blocksort.c:212-329`) and
`MainSort.sort?` (`mainSort`, `blocksort.c:751-1011`) return the rotations in order.
`valid_of_sorts` and `decodes_of_sorts` then hold for every input, with no hypothesis left.
-/

namespace Bzip2.Proofs.Compress

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Block

/-- A block of the split is good: what `Blocks.split` establishes of each block, and the pointer
hypothesis. -/
theorem good_of_mem_split (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (input : ByteArray)
    (b : Blocks.Block) (hb : b ∈ Blocks.split level input)
    (hptr : Exact.PointsAtBlock b.data) : Good level b where
  levelOk := hl
  inUse x := by
    rw [← Bzip2.Proofs.Rle.Split.toList_eq]
    exact Bzip2.Proofs.Rle.SplitFacts.inUse_of_mem_split level hl.1 input false b hb x
  pos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  size := Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split level hl.1 input false b hb
  crc := by
    have h := Bzip2.Proofs.Rle.SplitFacts.crc_toBitVec_of_mem_split level hl.1 input false b hb
    rwa [Bzip2.Proofs.Rle.Split.toList_eq] at h
  notTruncated := by
    have h := Bzip2.Proofs.Rle.not_truncated_of_mem_split level input false b hb
    rwa [Bzip2.Proofs.Rle.Split.toList_eq] at h
  ptr := hptr

/-- `Oracle.compress` fails exactly for a level outside 1 to 9, and otherwise returns the stream
`Stream.compress` writes. -/
theorem compress_ok {level : Nat} {input z : ByteArray}
    (h : Oracle.compress level input = .ok z) :
    (1 ≤ level ∧ level ≤ 9) ∧ z = Stream.compress level input := by
  unfold Oracle.compress at h
  split at h
  · cases h
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hn
    exact ⟨⟨hn.1, hn.2⟩, (Except.ok.inj h).symm⟩

/-- The end result for compression: what `Oracle.compress` returns is one complete stream of the
requested level that the specification reads back to the input
(`Spec.Format.ValidCompression`). The hypothesis `hptr` is the one the module doc explains: the
pointer of the exact transform points at the block, for each block of the split that is a
repetition of a shorter one. -/
theorem valid (level : Nat) (input z : ByteArray)
    (hptr : ∀ b ∈ Blocks.split level input,
      Bwt.rootSize b.data ≠ b.data.size → Exact.PointsAtBlock b.data)
    (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList := by
  obtain ⟨hl, hz⟩ := compress_ok h
  have hgood : ∀ b ∈ (Blocks.split level input).toList, Good level b := by
    intro b hb
    have hb' : b ∈ Blocks.split level input := Array.mem_toList_iff.1 hb
    refine good_of_mem_split level hl input b hb' ?_
    by_cases hr : Bwt.rootSize b.data = b.data.size
    · exact Exact.pointsAtBlock_of_aperiodic b.data
        (Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb') hr
    · exact hptr b hb' hr
  refine ⟨hl.1, hl.2, ?_⟩
  rw [hz, Bzip2.Proofs.Rle.Split.toList_eq, Bzip2.Proofs.Rle.Split.toList_eq,
    StreamBits.readStream_compress level hl input hgood]
  have hdec := Bzip2.Proofs.Rle.split_decode level input false
  simp only [Bzip2.Proofs.Rle.Split.toList_eq] at hdec ⊢
  rw [hdec]

/-- For an input none of whose blocks is a repetition of a shorter one, `valid` needs no
hypothesis. -/
theorem valid_aperiodic (level : Nat) (input z : ByteArray)
    (haper : ∀ b ∈ Blocks.split level input, Bwt.rootSize b.data = b.data.size)
    (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList :=
  valid level input z (fun b hb hne => absurd (haper b hb) hne) h

/-- With both of C's sorts sorting the rotations (`Exact.FallbackSortSorts`,
`Exact.MainSortSorts`), `valid` needs no hypothesis on the input: the pointer of every block
points at it (`Exact.pointsAtBlock_of_sorts`). -/
theorem valid_of_sorts (hF : Exact.FallbackSortSorts) (hM : Exact.MainSortSorts) (level : Nat)
    (input z : ByteArray) (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList := by
  obtain ⟨hl, -⟩ := compress_ok h
  refine valid level input z (fun b hb _ => ?_) h
  have hpos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  exact Exact.pointsAtBlock_of_sorts b.data hpos (Exact.sortsRotations_order hF hM b.data hpos)

/-- A valid stream decodes to its input, as `bzip2 -d` does (`Spec.Format.Decodes`). -/
theorem decodes_of_valid {level : Nat} {input output : List UInt8}
    (h : Spec.Format.ValidCompression level input output) : Spec.Format.Decodes output input := by
  obtain ⟨-, -, h⟩ := h
  unfold Spec.Format.Decodes Spec.Format.decode
  simp [Spec.Format.decodeAll, h]

/-- What `Oracle.compress` returns decodes to its input (`Spec.Format.Decodes`), under the same
hypothesis as `valid`. -/
theorem decodes (level : Nat) (input z : ByteArray)
    (hptr : ∀ b ∈ Blocks.split level input,
      Bwt.rootSize b.data ≠ b.data.size → Exact.PointsAtBlock b.data)
    (h : Oracle.compress level input = .ok z) : Spec.Format.Decodes z.toList input.toList :=
  decodes_of_valid (valid level input z hptr h)

/-- With both of C's sorts sorting the rotations, what `Oracle.compress` returns decodes to its
input (`Spec.Format.Decodes`), for every input. -/
theorem decodes_of_sorts (hF : Exact.FallbackSortSorts) (hM : Exact.MainSortSorts) (level : Nat)
    (input z : ByteArray) (h : Oracle.compress level input = .ok z) :
    Spec.Format.Decodes z.toList input.toList :=
  decodes_of_valid (valid_of_sorts hF hM level input z h)

end Bzip2.Proofs.Compress
