import Bzip2.Proofs.Compress.Block
import Bzip2.Proofs.Compress.Strict.Counts
import Bzip2.Proofs.Compress.Strict.Fields

/-!
# The strict reader reads one block the compressor writes

`Bzip2.Proofs.Compress.Block.reads_readBlock` says that the specification's `readBlock`, with
`Quirks.upstream`, reads the bits `blockBody b` of a good block back as its decoded bytes and its
CRC. `Quirks.strict` adds four checks to `readBlock` (`Bzip2.Spec.Format.readBlock`): at most
18002 selectors, and a Kraft sum neither below nor above 1 for each table (in `readSelectors` and
`readTables`, `Bzip2.Proofs.Compress.Strict.Fields`), and RLE1 counts of at most 251 in the
block's bytes (`allowLongRuns`). `reads_readBlock` here is the same statement for the strict
reader. It takes what `Block.Good` does not have, that the counts of the block are at most 251
(`Strict.Counts.CountsOk`, which `Blocks.split` establishes of every block it returns).

The block is not randomised (the bit is 0, `compress.c:648`), so the bytes whose counts are
checked are those the inverse transform returns, the block's own (`Block.decode_bwt_column`).
The proof is that of the lemma above, with the strict readers of `Fields` for the selectors and
the tables and the new check, which holds by `hc`, in the place of the one `Quirks.upstream` turns
off. Everything about the compressor (the transform, the symbols, the CRC) is that lemma's: the
steps and the lemmas they use are the same.
-/

namespace Bzip2.Proofs.Compress.Strict.ReadBlock

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Block Bzip2.Proofs.Compress.Parse
  Bzip2.Proofs.Compress.Strict.Counts Bzip2.Proofs.Rle Bzip2.Spec.Format

variable {level : Nat} {b : Blocks.Block}

/-- The strict reader reads the bits of a good block whose RLE1 counts are at most 251 (`hc`),
followed by anything, back as the block's decoded bytes and its CRC, and leaves the rest. -/
theorem reads_readBlock (hb : Good level b) (hc : CountsOk b.data.data.toList)
    (rest : List Bool) :
    Reads (readBlock .strict level) (blockBody b ++ rest)
      (Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList, b.crc.toBitVec) rest := by
  obtain ⟨P, hP, hPlt⟩ := syms_facts hb
  have hdec := decode_syms hb P hP
  have hp := origPtr_lt_pow hb
  have hsz := hb.size
  have hlev := hb.levelOk.2
  have hcrc : b.crc.toNat < 2 ^ 32 := b.crc.toNat_lt
  unfold readBlock blockBody
  simp only [List.append_assoc]
  refine Reads.bind (reads_readNat 32 b.crc.toNat hcrc _) ?_
  refine Reads.bind (reads_readBit false _) ?_
  refine Reads.bind (reads_readNat 24 (origPtr b) hp _) ?_
  refine Reads.bind (reads_require _ (decide_eq_true ?_) _ _) ?_
  · have := origPtr_lt hb
    simp only [Bzip2.Spec.MtfRle2.maxBlock]
    omega
  refine Reads.bind (Map.reads_readMap b.inUse (used_ne_nil hb) _) ?_
  refine Reads.bind (Fields.reads_readSelectors (tablesOf b).nGroups
    (tablesOf b).selector.toList (nGroups_bounds b).1 (nGroups_bounds b).2 ?_ ?_
    (selector_facts hb).2 _) ?_
  · have := (selector_size_bounds hb).1
    simpa using this
  · have := (selector_size_bounds hb).2
    simpa using this
  dsimp only
  refine Reads.bind (Fields.reads_readTables (tablesOf b).nGroups
    ((MtfEncode.usedOf b.inUse).length + 2) ((tablesOf b).len.toList.map Array.toList)
    (by simp [len_size hb]) (fun t ht => (table_legal hb t ht).2.1)
    (fun t ht x hx => (table_legal hb t ht).1 x hx) (fun t ht => (table_legal hb t ht).2.2) _) ?_
  refine Reads.get ?_
  rw [hP]
  refine Reads.bind (Symbols.reads_readSymbols level (MtfEncode.usedOf b.inUse)
    (tablesOf b).selector.toList ((tablesOf b).len.toList.map Array.toList) P
    (lastColumn b).data.toList (MtfEncode.length_usedOf_le b.inUse) hPlt hdec
    (table_legal hb) ?_ rest) ?_
  · intro i hi
    have hlen := syms_length P hP
    have hsel := selector_facts hb
    have hi' : i / 50 < (tablesOf b).selector.toList.length := by
      rw [Array.length_toList, hsel.1, hlen]
      omega
    refine ⟨(tablesOf b).selector.toList[i / 50], List.getElem?_eq_getElem hi', ?_⟩
    rw [List.length_map, Array.length_toList, len_size hb]
    exact hsel.2 _ (List.getElem_mem hi')
  simp only [Bool.false_eq_true, ↓reduceIte, decode_bwt_column hb]
  refine Reads.bind (reads_require _ (decide_eq_true ?_) _ _) ?_
  · rw [lastColumn_length]
    exact origPtr_lt hb
  refine Reads.bind (reads_require _ (not_truncated_match _ hb.notTruncated) _ _) ?_
  refine Reads.bind (reads_require _ (by simp [all_countBytes_of_countsOk hc]) _ _) ?_
  rw [crc_eq hb]
  refine Reads.bind (reads_require _ ?_ _ _) ?_
  · simp
  exact Reads.pure _ _

end Bzip2.Proofs.Compress.Strict.ReadBlock
