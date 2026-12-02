import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Compress.Parse
import Bzip2.Proofs.Compress.Map
import Bzip2.Proofs.Compress.Selectors
import Bzip2.Proofs.Compress.WriteSelectors
import Bzip2.Proofs.Compress.Lengths
import Bzip2.Proofs.Compress.WriteLengths
import Bzip2.Proofs.Compress.Symbols
import Bzip2.Proofs.Compress.WriteSymbols
import Bzip2.Proofs.Compress.MtfFacts
import Bzip2.Proofs.Compress.MtfSize
import Bzip2.Proofs.Compress.Exact
import Bzip2.Proofs.Rle
import Bzip2.Proofs.Bwt
import Bzip2.Proofs.Huffman
import Bzip2.Oracle.Compress.Stream

/-!
# One block: what the oracle writes and what the specification reads

`Stream.writeBlock` writes a block as `BZ2_compressBlock` does after the stream header: the
magic `0x314159265359`, the CRC of the block, the randomisation bit (always 0), the 24-bit
`origPtr`, then the map of used bytes, the selectors, the code lengths and the symbols
(`compress.c:632-652`; `generateMTFValues`, `compress.c:120-231`, makes the symbols and
`sendMTFValues`, `compress.c:239-598`, the tables and the four fields: `compress.c:494-515`,
`compress.c:519-524`, `compress.c:531-539` and `compress.c:548-593`). This module proves, for a
block that is `Good`, that `writeBlock` appends exactly `blockBits`, and that the specification's
`readBlock` (with `Quirks.upstream`, the C decoder's leniencies) reads `blockBody`, the bits after
the magic, and returns the block's decoded bytes and its CRC:

* `Good`: what the lemmas ask of a block. `Blocks.split` establishes all of it except `ptr`
  (`Bzip2.Proofs.Rle.SplitFacts`); `ptr` is that the pointer of the transform points at the block
  (`Exact.PointsAtBlock`).
* `lastColumn`, `origPtr`, `mtfOf`, `tablesOf`: the stages of the compressor for a block, named
  after the C code (`BZ2_blockSort`, `generateMTFValues`, `sendMTFValues`).
* `blockMagic`, `blockBody`, `blockBits`: the bits of a block, field by field, with the field
  lemmas of `Map`, `Selectors`, `Lengths`, `Symbols` (what the specification reads) and
  `WriteSelectors`, `WriteLengths`, `WriteSymbols` (what the oracle writes).
* `writes_writeBlock` and `reads_readBlock`: the two halves.

Edge cases. The randomisation bit is 0 (`compress.c:648`), so `readBlock` does not derandomise.
The pointer is below `2 ^ 24` because a block has at most `100000 * level` bytes (a block is
closed when `nblock` reaches `nblockMAX = 100000 * blockSize100k - 19`, `bzlib.c:194`,
`bzlib.c:298`, `bzlib.c:314`). The selectors number `(nMTF + 49) / 50`, one for each group of 50
symbols (`compress.c:348-350`, `compress.c:404-405`), at most `18002` for a block of that size
(`BZ_MAX_SELECTORS`, `bzlib_private.h:125`), so `readSelectors`, which like the decoder reads but
drops those past that many (`decompress.c:299-306`), keeps them all. `readBlock` also checks that
the block does not end right after four equal bytes (`Rle1.Truncated`) and that the stored CRC is
the block's, which `Good` provides.
-/

namespace Bzip2.Proofs.Compress.Block

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.Map Bzip2.Proofs.Compress.Selectors Bzip2.Proofs.Compress.Lengths
  Bzip2.Proofs.Compress.Symbols Bzip2.Proofs.Huffman.Tables Bzip2.Proofs.Rle

/-- What the block lemmas ask of a block: what `Blocks.split` establishes of each block of its
result (`Rle.SplitFacts`), and that the exact transform's pointer points at the block. -/
structure Good (level : Nat) (b : Blocks.Block) : Prop where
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
  /-- The pointer of the exact transform points at the block. -/
  ptr : Exact.PointsAtBlock b.data

/-- The last column of the block (`BZ2_blockSort`'s result read through `ptr`,
`compress.c:166-167`). -/
def lastColumn (b : Blocks.Block) : ByteArray := (ExactBwt.bwt b.data).1

/-- The pointer `origPtr` of the block. -/
def origPtr (b : Blocks.Block) : Nat := (ExactBwt.bwt b.data).2

/-- The symbols of the block (`generateMTFValues`). -/
def mtfOf (b : Blocks.Block) : Mtf.MtfResult := Mtf.generateMtf (lastColumn b) b.inUse

/-- The coding tables and selectors of the block (`sendMTFValues`). -/
def tablesOf (b : Blocks.Block) : Huffman.Tables :=
  Huffman.choose (mtfOf b).syms ((mtfOf b).nInUse + 2)

/-- The bits that follow the block magic: CRC, randomisation bit, pointer, map, selectors,
code lengths and symbols. -/
def blockBody (b : Blocks.Block) : List Bool :=
  written 32 b.crc.toNat ++ ([false] ++ (written 24 (origPtr b) ++ (mapBits b.inUse ++
    (selBits (tablesOf b).nGroups (tablesOf b).selector.toList ++
    (tablesBits ((tablesOf b).len.toList.map Array.toList) ++
    symBits ((tablesOf b).len.toList.map Array.toList) (tablesOf b).selector.toList
      ((mtfOf b).syms.toList.map UInt16.toNat))))))

/-- The magic that starts a block, `0x314159265359` (`compress.c:632-634`). -/
def blockMagic : List Bool :=
  (#[0x31, 0x41, 0x59, 0x26, 0x53, 0x59] : Array UInt8).toList.flatMap fun b => written 8 b.toNat

/-- The bits of a block. -/
def blockBits (b : Blocks.Block) : List Bool := blockMagic ++ blockBody b

/-! ### The pipeline of a good block -/

variable {level : Nat} {b : Blocks.Block}

theorem lastColumn_toList (b : Blocks.Block) :
    (lastColumn b).data.toList = Bzip2.Spec.Bwt.bwt b.data.data.toList := by
  unfold lastColumn
  rw [Exact.bwt_fst]
  exact (Bzip2.Proofs.Bwt.bwt_eq_spec b.data).1

theorem lastColumn_size (b : Blocks.Block) : (lastColumn b).size = b.data.size := by
  have h := congrArg List.length (lastColumn_toList b)
  rw [Bzip2.Proofs.Bwt.Rotations.length_bwt] at h
  simpa using h

theorem mem_inUse (hb : Good level b) :
    ∀ x ∈ (lastColumn b).data.toList, b.inUse[x.toNat]! = true := by
  intro x hx
  rw [lastColumn_toList] at hx
  exact (hb.inUse x).2 (Exact.mem_of_mem_bwt _ x hx)

theorem used_ne_nil (hb : Good level b) : MtfEncode.usedOf b.inUse ≠ [] := by
  intro h
  have hlen : 0 < b.data.data.toList.length := by simpa using hb.pos
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlen
  have := MtfEncode.mem_usedOf ((hb.inUse x).2 hx)
  rw [h] at this
  simp at this

theorem origPtr_lt (hb : Good level b) : origPtr b < b.data.size := by
  have := hb.ptr.1
  unfold origPtr
  simpa using this

theorem nInUse_eq (hb : Good level b) :
    (mtfOf b).nInUse = (MtfEncode.usedOf b.inUse).length :=
  (MtfFacts.generateMtf_facts (lastColumn b) b.inUse (mem_inUse hb)).1

theorem nInUse_pos (hb : Good level b) : 1 ≤ (mtfOf b).nInUse := by
  rw [nInUse_eq hb]
  exact List.length_pos_iff.2 (used_ne_nil hb)

theorem nInUse_le (b : Blocks.Block) (hb : Good level b) : (mtfOf b).nInUse ≤ 256 := by
  rw [nInUse_eq hb]
  exact MtfEncode.length_usedOf_le b.inUse

theorem syms_facts (hb : Good level b) :
    ∃ P : List Nat, (mtfOf b).syms.toList.map UInt16.toNat =
      P ++ [(MtfEncode.usedOf b.inUse).length + 1] ∧
      ∀ x ∈ P, x < (MtfEncode.usedOf b.inUse).length + 1 :=
  (MtfFacts.generateMtf_facts (lastColumn b) b.inUse (mem_inUse hb)).2

theorem syms_size_le (hb : Good level b) : (mtfOf b).syms.size ≤ b.data.size + 1 := by
  have := MtfSize.size_syms_le (lastColumn b) b.inUse (mem_inUse hb)
  rwa [lastColumn_size] at this

theorem syms_size_pos (hb : Good level b) : 0 < (mtfOf b).syms.size := by
  obtain ⟨P, hP, -⟩ := syms_facts hb
  have := congrArg List.length hP
  simp only [List.length_map, Array.length_toList, List.length_append, List.length_cons,
    List.length_nil] at this
  omega

theorem alphaSize_bounds (hb : Good level b) :
    2 ≤ (mtfOf b).nInUse + 2 ∧ (mtfOf b).nInUse + 2 ≤ 258 :=
  ⟨by omega, by have := nInUse_le b hb; omega⟩

theorem nGroups_bounds (b : Blocks.Block) :
    2 ≤ (tablesOf b).nGroups ∧ (tablesOf b).nGroups ≤ 6 :=
  Selectors.choose_nGroups _ _

theorem selector_facts (hb : Good level b) :
    (tablesOf b).selector.size = ((mtfOf b).syms.size + 49) / 50 ∧
      ∀ s ∈ (tablesOf b).selector.toList, s < (tablesOf b).nGroups :=
  Selectors.choose_selector _ _ (syms_size_pos hb)

theorem selector_size_bounds (hb : Good level b) :
    0 < (tablesOf b).selector.size ∧ (tablesOf b).selector.size ≤ 18002 := by
  rw [(selector_facts hb).1]
  have h1 := syms_size_le hb
  have h2 := syms_size_pos hb
  have h3 := hb.size
  have h4 := hb.levelOk.2
  constructor <;> omega

theorem tables_facts (hb : Good level b) :
    ∀ t, t < (tablesOf b).nGroups →
      (tablesOf b).len[t]!.size = (mtfOf b).nInUse + 2 ∧
      (∀ l ∈ (tablesOf b).len[t]!, 1 ≤ l ∧ l ≤ 17) ∧
      Bzip2.Spec.Huffman.Complete (tablesOf b).len[t]!.toList :=
  (Bzip2.Proofs.Huffman.choose_lengths _ _ (alphaSize_bounds hb).1 (alphaSize_bounds hb).2).2

theorem len_size (hb : Good level b) :
    (tablesOf b).len.size = (tablesOf b).nGroups :=
  (Bzip2.Proofs.Huffman.choose_lengths _ _ (alphaSize_bounds hb).1 (alphaSize_bounds hb).2).1

theorem mem_len (a : Array Nat) (ha : a ∈ (tablesOf b).len.toList) :
    ∃ t, t < (tablesOf b).len.size ∧ a = (tablesOf b).len[t]! := by
  obtain ⟨t, ht, rfl⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 ha)
  exact ⟨t, ht, (getElem!_pos (tablesOf b).len t ht).symm⟩

theorem len_lt (hb : Good level b) :
    ∀ a ∈ (tablesOf b).len.toList, ∀ x ∈ a.toList, x < 32 := by
  intro a ha x hx
  obtain ⟨t, ht, rfl⟩ := mem_len a ha
  rw [len_size hb] at ht
  have := ((tables_facts hb t ht).2.1 x (Array.mem_toList_iff.1 hx)).2
  omega

theorem sym_lt (hb : Good level b) :
    ∀ s ∈ (mtfOf b).syms.toList, s.toNat < (mtfOf b).nInUse + 2 := by
  intro s hs
  obtain ⟨P, hP, hlt⟩ := syms_facts hb
  have hmem : s.toNat ∈ P ++ [(MtfEncode.usedOf b.inUse).length + 1] := by
    rw [← hP]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  rw [nInUse_eq hb]
  rcases List.mem_append.1 hmem with h | h
  · have := hlt _ h
    omega
  · rw [List.mem_singleton.1 h]
    omega

theorem origPtr_lt_pow (hb : Good level b) : origPtr b < 2 ^ 24 := by
  have h1 := origPtr_lt hb
  have h2 := hb.size
  have h3 := hb.levelOk.2
  have : 100000 * level ≤ 900000 := by omega
  have : (900000 : Nat) < 2 ^ 24 := by norm_num
  omega

theorem writes_writeBlock (hb : Good level b) :
    Writes (fun w => Stream.writeBlock w b) (blockBits b) := by
  have hp := origPtr_lt_pow hb
  have h1 := writes_writeBytes #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59]
  have h2 := writes_writeUInt32 b.crc
  have h3 := writes_writeBit false
  have h4 := writes_writeBits 24 (by omega) (origPtr b).toUInt32
  have h5 := Map.writes_writeMap b.inUse
  have h6 := WriteSelectors.writes_writeSelectors (tablesOf b)
    (by have := (nGroups_bounds b).2; omega)
    (by have := (selector_size_bounds hb).2; omega) (selector_facts hb).2
  have h7 := WriteLengths.writes_writeLengths (tablesOf b) (len_lt hb)
  have h8 := WriteSymbols.writes_writeSymbols (mtfOf b).syms ((mtfOf b).nInUse + 2)
    (alphaSize_bounds hb).1 (alphaSize_bounds hb).2 (sym_lt hb) (selector_facts hb).2
  have h := ((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7).comp h8
  have hcast : (origPtr b).toUInt32.toNat = origPtr b := by
    simp only [Nat.toUInt32]
    exact UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega)
  rw [hcast] at h
  unfold Stream.writeBlock
  simp only [Id.run]
  rcases hr : ExactBwt.bwt b.data with ⟨last, p⟩
  unfold blockBits blockBody
  simp only [List.append_assoc] at h ⊢
  simp only [origPtr, tablesOf, mtfOf, lastColumn, hr] at h ⊢
  exact h

theorem decode_syms (hb : Good level b) (P : List Nat)
    (hP : (mtfOf b).syms.toList.map UInt16.toNat =
      P ++ [(MtfEncode.usedOf b.inUse).length + 1]) :
    Bzip2.Spec.MtfRle2.decode level (MtfEncode.usedOf b.inUse)
      (P ++ [(MtfEncode.usedOf b.inUse).length + 1]) = .ok (lastColumn b).data.toList := by
  rw [← hP]
  refine MtfEncode.decode_generateMtf level (lastColumn b) b.inUse (mem_inUse hb)
    (used_ne_nil hb) ?_ hb.levelOk.2
  rw [lastColumn_size]
  have := hb.size
  unfold Bzip2.Spec.MtfRle2.maxBlock
  omega

theorem decode_bwt_column (hb : Good level b) :
    Bzip2.Spec.Bwt.decodeBwt (lastColumn b).data.toList (origPtr b) = b.data.data.toList := by
  rw [lastColumn_toList]
  exact (Bzip2.Proofs.Bwt.decode_bwt _ _ hb.ptr).2

theorem not_truncated_match (xs : List UInt8) (h : ¬ Bzip2.Spec.Rle1.Truncated xs) :
    (match (Bzip2.Spec.Rle1.decState xs).run with
      | some (_, 4) => false
      | _ => true) = true := by
  rcases hrun : (Bzip2.Spec.Rle1.decState xs).run with _ | ⟨c, n⟩
  · rfl
  · by_cases hn : n = 4
    · subst hn
      exact absurd ⟨c, hrun⟩ h
    · split
      · rename_i h4
        exact absurd (Prod.mk.inj (Option.some.inj h4)).2 hn
      · rfl

theorem ofNat_toNat_eq (x : UInt8) : BitVec.ofNat 8 x.toNat = x.toBitVec := by
  simp

theorem lastColumn_length (b : Blocks.Block) :
    (lastColumn b).data.toList.length = b.data.size := by
  rw [← lastColumn_size]
  simp

theorem syms_length (P : List Nat)
    (hP : (mtfOf b).syms.toList.map UInt16.toNat =
      P ++ [(MtfEncode.usedOf b.inUse).length + 1]) :
    (mtfOf b).syms.size = P.length + 1 := by
  have := congrArg List.length hP
  simp only [List.length_map, Array.length_toList, List.length_append, List.length_cons,
    List.length_nil] at this
  omega

theorem crc_eq (hb : Good level b) :
    Bzip2.Spec.Crc.blockCrc
      ((Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).map fun x => BitVec.ofNat 8 x.toNat) =
      b.crc.toBitVec := by
  rw [hb.crc]
  simp only [ofNat_toNat_eq]

theorem table_legal (hb : Good level b) :
    ∀ t ∈ (tablesOf b).len.toList.map Array.toList,
      Bzip2.Spec.Huffman.Legal t ∧ t.length = (MtfEncode.usedOf b.inUse).length + 2 ∧
        Bzip2.Spec.Huffman.Complete t := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
  obtain ⟨i, hi, rfl⟩ := mem_len a ha
  have hi' : i < (tablesOf b).nGroups := by rw [← len_size hb]; exact hi
  obtain ⟨h1, h2, h3⟩ := tables_facts hb i hi'
  refine ⟨fun l hl => ?_, ?_, h3⟩
  · have := h2 l (Array.mem_toList_iff.1 hl)
    omega
  · rw [Array.length_toList, h1, nInUse_eq hb]

open Bzip2.Spec.Format Bzip2.Proofs.Compress.Parse in
theorem reads_readBlock (hb : Good level b) (rest : List Bool) :
    Reads (readBlock .upstream level) (blockBody b ++ rest)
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
  refine Reads.bind (reads_readMap b.inUse (used_ne_nil hb) _) ?_
  refine Reads.bind (Selectors.reads_readSelectors (tablesOf b).nGroups
    (tablesOf b).selector.toList (nGroups_bounds b).1 (nGroups_bounds b).2 ?_ ?_
    (selector_facts hb).2 _) ?_
  · have := (selector_size_bounds hb).1
    simpa using this
  · have := (selector_size_bounds hb).2
    simpa using this
  dsimp only
  refine Reads.bind (Lengths.reads_readTables (tablesOf b).nGroups
    ((MtfEncode.usedOf b.inUse).length + 2) ((tablesOf b).len.toList.map Array.toList)
    (by simp [len_size hb]) (fun t ht => (table_legal hb t ht).2.1)
    (fun t ht x hx => (table_legal hb t ht).1 x hx) _) ?_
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
  refine Reads.bind (reads_require _ (by simp) _ _) ?_
  rw [crc_eq hb]
  refine Reads.bind (reads_require _ ?_ _ _) ?_
  · simp
  exact Reads.pure _ _

end Bzip2.Proofs.Compress.Block
