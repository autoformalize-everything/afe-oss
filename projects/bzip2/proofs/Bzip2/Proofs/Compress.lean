import Bzip2.Proofs.Compress.Fallback.Sort
import Bzip2.Proofs.Compress.MainSort.Sort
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
* `Bzip2.Proofs.Compress.Fallback.Sort` and the modules it builds on (`Arrays`, `Insertion`,
  `Partition`, `Quick`, `Radix`, `Eclass`, `Marks`, `Groups`): the oracle's copy of
  `fallbackSort` (`blocksort.c:212-329`) sorts the rotations of a block (`fallbackSortSorts`).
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
oracle's copy of the sort that C uses for the block puts rotation 0 (`blocksort.c:1083-1088`),
because equal rotations tie. That the pointer points at the block there needs that sort to sort
the rotations. C sorts a block of fewer than 10000 bytes with `fallbackSort`, a larger one with
`mainSort`, and falls back to `fallbackSort` when `mainSort` runs out of its budget
(`blocksort.c:1044-1045`, `blocksort.c:1068`, `blocksort.c:1075-1080`). The oracle's copy of
`fallbackSort` is proved to sort the rotations (`Fallback.Sort.fallbackSortSorts`); the copy of
`mainSort` (`MainSort.sort?`, `blocksort.c:751-1011`) is proved to, for every block of 10000 to
900000 bytes it returns an order for (`Exact.MainSortSorts`; a block has at most
`100000 * level` bytes, `Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split`), from what two of its
parts do, which is not proved yet (`MainSort.Sort.mainSortSorts_of_parts`). So `valid` has two
hypotheses: `hQ : MainSort.Basic.QuickSortSpec`, that `mainQSort3` (`blocksort.c:620-717`) puts
the places of a small bucket in order when the budget is not used up, and leaves the other places
alone, and `h2 : MainSort.Basic.Step2Spec`, that the scan of a big bucket in step 2
(`blocksort.c:918-935`) puts it and the small buckets `[c, ss]` in order. `valid_small` has no
hypothesis, for inputs none of whose blocks has 10000 bytes or more, and `valid_aperiodic` has
none, for inputs none of whose blocks is a repetition of a shorter one (`Compress.Bwt.rootSize`
is below their size).

The modules `Bzip2.Proofs.Compress.MainSort.*` prove `Exact.MainSortSorts` from the two:
`MainSort.Basic` cuts the main sort into parts and states what each is to do; the radix pass, the
order of the big buckets, the comparison `gt` (`mainGtU`), the quadrant values, the scan of a big
bucket on lists and the loop over the big buckets are proved. Followup: prove the Shell sort
(`Basic.SimpleSortSpec`) and with it the quicksort (`Basic.QuickSortSpec`), and the scan on the
arrays (`Basic.Step2Spec`, from `ListScan.scan_spec` with the relations of `Step2Scan`); `valid`
and `decodes` then hold for every input, with no hypothesis left.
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

/-- What `Oracle.compress` returns is one complete stream of the requested level that the
specification reads back to the input (`Spec.Format.ValidCompression`), if the pointer of the
exact transform points at the block for each block of the split that is a repetition of a
shorter one (`hptr`). The statements below discharge `hptr` from the sorts. -/
theorem valid_of_pointers (level : Nat) (input z : ByteArray)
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

/-- The end result for compression: what `Oracle.compress` returns is one complete stream of the
requested level that the specification reads back to the input
(`Spec.Format.ValidCompression`). The hypotheses `hQ` and `h2` are the ones the module doc
explains: what the quicksort of a small bucket and the scan of step 2 of the oracle's copy of
`mainSort` do. -/
theorem valid (level : Nat) (input z : ByteArray) (hQ : MainSort.Basic.QuickSortSpec)
    (h2 : MainSort.Basic.Step2Spec) (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList := by
  obtain ⟨hl, -⟩ := compress_ok h
  refine valid_of_pointers level input z (fun b hb _ => ?_) h
  have hpos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  have hmax := Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split level hl.1 input false b hb
  exact Exact.pointsAtBlock_of_sorts b.data hpos
    (Exact.sortsRotations_order Fallback.Sort.fallbackSortSorts
      (MainSort.Sort.mainSortSorts_of_parts hQ h2) b.data hpos (by omega))

/-- For an input none of whose blocks has 10000 bytes or more, `valid` needs no hypothesis: C
sorts such a block with `fallbackSort` alone (`blocksort.c:1044-1045`). -/
theorem valid_small (level : Nat) (input z : ByteArray)
    (hsmall : ∀ b ∈ Blocks.split level input, b.data.size < 10000)
    (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList := by
  obtain ⟨hl, -⟩ := compress_ok h
  refine valid_of_pointers level input z (fun b hb _ => ?_) h
  have hpos := Bzip2.Proofs.Rle.SplitFacts.size_pos_of_mem_split level hl.1 input false b hb
  exact Exact.pointsAtBlock_of_sorts b.data hpos
    (Exact.sortsRotations_order_of_lt Fallback.Sort.fallbackSortSorts b.data hpos (hsmall b hb))

/-- For an input none of whose blocks is a repetition of a shorter one, `valid` needs no
hypothesis. -/
theorem valid_aperiodic (level : Nat) (input z : ByteArray)
    (haper : ∀ b ∈ Blocks.split level input, Bwt.rootSize b.data = b.data.size)
    (h : Oracle.compress level input = .ok z) :
    Spec.Format.ValidCompression level input.toList z.toList :=
  valid_of_pointers level input z (fun b hb hne => absurd (haper b hb) hne) h

/-- A valid stream decodes to its input, as `bzip2 -d` does (`Spec.Format.Decodes`). -/
theorem decodes_of_valid {level : Nat} {input output : List UInt8}
    (h : Spec.Format.ValidCompression level input output) : Spec.Format.Decodes output input := by
  obtain ⟨-, -, h⟩ := h
  unfold Spec.Format.Decodes Spec.Format.decode
  simp [Spec.Format.decodeAll, h]

/-- What `Oracle.compress` returns decodes to its input (`Spec.Format.Decodes`), under the same
hypotheses as `valid`. -/
theorem decodes (level : Nat) (input z : ByteArray) (hQ : MainSort.Basic.QuickSortSpec)
    (h2 : MainSort.Basic.Step2Spec) (h : Oracle.compress level input = .ok z) :
    Spec.Format.Decodes z.toList input.toList :=
  decodes_of_valid (valid level input z hQ h2 h)

end Bzip2.Proofs.Compress
