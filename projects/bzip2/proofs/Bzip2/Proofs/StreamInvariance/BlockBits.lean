import Bzip2.Proofs.StreamInvariance.Sort
import Bzip2.Proofs.Compress.StreamBits
import Bzip2.Proofs.Compress
import Bzip2.Proofs.StreamInvariance.BlockBits.Decode
import Bzip2.Proofs.Rle.SplitFacts
import Bzip2.Oracle.Stream.Compress.Block
import Bzip2.Oracle.Decompress

/-!
# Stream invariance: blocks and streams of any work factor, written and read back

`Bzip2.Proofs.Compress.Block` and `Bzip2.Proofs.Compress.StreamBits` prove, for the work factor
30 that `Stream.writeBlock` uses, that the bits written for a good block are `blockBits` and that
the specification reads the stream of the bits of good blocks back. The resumable compressor has a
work factor of its own, and its `Block.writeBlock` has the same body; here the same is proved for
every work factor, with the pointer of the exact transform for that work factor
(`Bzip2.Proofs.StreamInvariance.Sort`). Everything is that of the modules above with `workFactor`
given to `ExactBwt.bwt`: `lastColumnW`, `origPtrW`, `mtfOfW`, `tablesOfW`, `blockBodyW`,
`blockBitsW`, `streamBitsW`, `GoodW`.

How. Only the pointer depends on the work factor: the last column of `ExactBwt.bwt` is
`Compress.Bwt.bwt`'s whatever the sort (`bwt_fst_wf`), so the symbols and the tables are those of
`Compress.Block` (`mtfOfW_eq`, `tablesOfW_eq`). A block that is `GoodW` is `Block.Good`
(`good_of_goodW`: its pointer for the work factor 30 points at it, as in `Compress.valid`), so the
facts `Compress.Block` proves of its symbols and tables apply, and `writes_writeBlockW` and
`reads_readBlockW` are the proofs of `Block.writes_writeBlock` and `Block.reads_readBlock` with
`origPtrW` for the pointer. The stream follows as in `Compress.StreamBits`. `goodW_of_blockOk`
takes the pointer from `Sort.pointsAtBlockW`. `decompressStream_stream` is `reads_readStreamW`
through `Decompress.Stream.sim_decode`, with `BlockBits.Decode.decode_eq` for the number of bytes
the stream takes.
-/

namespace Bzip2.Proofs.StreamInvariance.BlockBits

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Compress.Map
  Bzip2.Proofs.Compress.Selectors Bzip2.Proofs.Compress.Lengths Bzip2.Proofs.Compress.Symbols
  Bzip2.Proofs.Huffman.Tables Bzip2.Proofs.Compress.StreamBits Bzip2.Proofs.Compress.Parse
  Bzip2.Proofs.Compress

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

/-! ### The stages of a block for any work factor -/

/-- The last column `ExactBwt.bwt` returns does not depend on the work factor. -/
theorem bwt_fst_wf (block : ByteArray) (wf : Nat) :
    (ExactBwt.bwt block wf).1 = (ExactBwt.bwt block).1 := by
  rw [Exact.bwt_fst]
  unfold ExactBwt.bwt
  simp only [Id.run]
  split <;> rfl

/-- The last column for the work factor `wf` is that of `Block`. -/
theorem lastColumnW_eq (wf : Nat) (b : Blocks.Block) :
    lastColumnW wf b = Block.lastColumn b :=
  bwt_fst_wf b.data wf

/-- The symbols for the work factor `wf` are those of `Block`. -/
theorem mtfOfW_eq (wf : Nat) (b : Blocks.Block) :
    mtfOfW wf b = Block.mtfOf b := by
  unfold mtfOfW Block.mtfOf
  rw [lastColumnW_eq]

/-- The tables for the work factor `wf` are those of `Block`. -/
theorem tablesOfW_eq (wf : Nat) (b : Blocks.Block) :
    tablesOfW wf b = Block.tablesOf b := by
  unfold tablesOfW Block.tablesOf
  rw [mtfOfW_eq]

/-- The pointer of the exact transform for the work factor 30 points at every nonempty block of
at most 900000 bytes: both sorts sort the rotations (as in `Compress.valid`). -/
theorem pointsAtBlock_30 (block : ByteArray) (hn : 0 < block.size)
    (hmax : block.size ≤ 900000) : Exact.PointsAtBlock block :=
  Exact.pointsAtBlock_of_sorts block hn
    (Exact.sortsRotations_order
      Fallback.Sort.fallbackSortSorts
      (MainSort.Sort.mainSortSorts_of_parts
        MainSort.Quick.quickSort_spec
        MainSort.Step2.step2_spec) block hn hmax)

/-- A block good for some work factor is good for the work factor 30 (`Block.Good`). -/
theorem good_of_goodW {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b) :
    Block.Good level b where
  levelOk := hb.levelOk
  inUse := hb.inUse
  pos := hb.pos
  size := hb.size
  crc := hb.crc
  notTruncated := hb.notTruncated
  ptr := pointsAtBlock_30 b.data hb.pos (by have := hb.size; have := hb.levelOk.2; omega)

/-- The pointer for the work factor `wf` of a good block is a row of the block. -/
theorem origPtrW_lt {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b) :
    origPtrW wf b < b.data.size := by
  have := hb.ptr.1
  unfold origPtrW
  simpa using this

/-- The pointer for the work factor `wf` of a good block fits in its 24 bits. -/
theorem origPtrW_lt_pow {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b) :
    origPtrW wf b < 2 ^ 24 := by
  have h1 := origPtrW_lt hb
  have h2 := hb.size
  have h3 := hb.levelOk.2
  have : 100000 * level ≤ 900000 := by omega
  have : (900000 : Nat) < 2 ^ 24 := by norm_num
  omega

/-- The last column decodes back to the block from the pointer for the work factor `wf`. -/
theorem decode_bwt_columnW {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b) :
    Bzip2.Spec.Bwt.decodeBwt (Block.lastColumn b).data.toList
      (origPtrW wf b) = b.data.data.toList := by
  rw [Block.lastColumn_toList]
  exact (Bzip2.Proofs.Bwt.decode_bwt _ _ hb.ptr).2

/-- For the work factor 30 the bits of a block are those of `Bzip2.Proofs.Compress.Block`. -/
theorem blockBitsW_30 (b : Blocks.Block) :
    blockBitsW 30 b = Bzip2.Proofs.Compress.Block.blockBits b := rfl

/-- For the work factor 30 the bits of a stream are those of `StreamBits.streamBits`. -/
theorem streamBitsW_30 (level : Nat) (bs : List Blocks.Block) :
    streamBitsW 30 level bs = streamBits level bs := rfl

/-- A block that has what the run-length stage makes of every block (`Rle.SplitFacts.BlockOk`),
is not cut off after four equal bytes, and has the level's block size, is good for every work
factor. -/
theorem goodW_of_blockOk (wf level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (b : Blocks.Block)
    (hok : Bzip2.Proofs.Rle.SplitFacts.BlockOk (Blocks.nblockMax level) b)
    (htr : ¬ Bzip2.Spec.Rle1.Truncated b.data.data.toList) : GoodW wf level b := by
  obtain ⟨hcrc, -, hin, hpos, hsize⟩ := hok
  have hsize' : b.data.size ≤ 100000 * level := by
    unfold Blocks.nblockMax at hsize
    omega
  refine ⟨hl, hin, hpos, hsize', ?_, htr,
    Sort.pointsAtBlockW wf b.data hpos (by have := hl.2; omega)⟩
  rw [hcrc, Crc.finalise, UInt32.toBitVec_not, Bzip2.Proofs.Rle.SplitFacts.foldl_updateByte]
  rfl

/-- `Block.writeBlock`, the resumable compressor's, appends the bits of the block to a
well-formed writer. -/
theorem writes_writeBlockW (wf level : Nat) (b : Blocks.Block) (hb : GoodW wf level b) :
    Writes (fun w => (Bzip2.Oracle.Stream.Compress.Block.writeBlock wf w b).1)
      (blockBitsW wf b) := by
  have hg := good_of_goodW hb
  have hp := origPtrW_lt_pow hb
  have h1 := writes_writeBytes #[0x31, 0x41, 0x59, 0x26, 0x53, 0x59]
  have h2 := writes_writeUInt32 b.crc
  have h3 := writes_writeBit false
  have h4 := writes_writeBits 24 (by omega) (origPtrW wf b).toUInt32
  have h5 := Map.writes_writeMap b.inUse
  have h6 := WriteSelectors.writes_writeSelectors (Block.tablesOf b)
    (by have := (Block.nGroups_bounds b).2; omega)
    (by have := (Block.selector_size_bounds hg).2; omega) (Block.selector_facts hg).2
  have h7 := WriteLengths.writes_writeLengths (Block.tablesOf b) (Block.len_lt hg)
  have h8 := WriteSymbols.writes_writeSymbols (Block.mtfOf b).syms ((Block.mtfOf b).nInUse + 2)
    (Block.alphaSize_bounds hg).1 (Block.alphaSize_bounds hg).2 (Block.sym_lt hg)
    (Block.selector_facts hg).2
  have h := ((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7).comp h8
  have hcast : (origPtrW wf b).toUInt32.toNat = origPtrW wf b := by
    simp only [Nat.toUInt32]
    exact UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega)
  rw [hcast] at h
  unfold Bzip2.Oracle.Stream.Compress.Block.writeBlock
  simp only [Id.run]
  unfold blockBitsW blockBodyW
  rw [tablesOfW_eq, mtfOfW_eq]
  simp only [List.append_assoc] at h ⊢
  rcases hr : ExactBwt.bwt b.data wf with ⟨last, p⟩
  have hlast : Block.lastColumn b = last := by rw [← lastColumnW_eq, lastColumnW, hr]
  have hp' : origPtrW wf b = p := by rw [origPtrW, hr]
  simp only [Block.tablesOf, Block.mtfOf, hlast, hp'] at h ⊢
  exact h

/-- The bits after the magic for the work factor `wf`, with the symbols and tables of `Block`. -/
theorem blockBodyW_eq (wf : Nat) (b : Blocks.Block) :
    blockBodyW wf b =
      written 32 b.crc.toNat ++ ([false] ++ (written 24 (origPtrW wf b) ++ (mapBits b.inUse ++
        (selBits (Block.tablesOf b).nGroups (Block.tablesOf b).selector.toList ++
        (tablesBits ((Block.tablesOf b).len.toList.map Array.toList) ++
        symBits ((Block.tablesOf b).len.toList.map Array.toList)
          (Block.tablesOf b).selector.toList
          ((Block.mtfOf b).syms.toList.map UInt16.toNat)))))) := by
  rw [blockBodyW, tablesOfW_eq, mtfOfW_eq]

open Bzip2.Spec.Format in
/-- The specification's `readBlock` reads the bits after the magic of a good block, for the work
factor `wf`, and returns the block's decoded bytes and its CRC (`Block.reads_readBlock`). -/
theorem reads_readBlockW {wf level : Nat} {b : Blocks.Block} (hb : GoodW wf level b)
    (rest : List Bool) :
    Reads (readBlock .upstream level) (blockBodyW wf b ++ rest)
      (Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList, b.crc.toBitVec) rest := by
  have hg := good_of_goodW hb
  obtain ⟨P, hP, hPlt⟩ := Block.syms_facts hg
  have hdec := Block.decode_syms hg P hP
  have hp := origPtrW_lt_pow hb
  have hsz := hb.size
  have hlev := hb.levelOk.2
  have hcrc : b.crc.toNat < 2 ^ 32 := b.crc.toNat_lt
  rw [blockBodyW_eq]
  unfold readBlock
  simp only [List.append_assoc]
  refine Reads.bind (reads_readNat 32 b.crc.toNat hcrc _) ?_
  refine Reads.bind (reads_readBit false _) ?_
  refine Reads.bind (reads_readNat 24 (origPtrW wf b) hp _) ?_
  refine Reads.bind (reads_require _ (decide_eq_true ?_) _ _) ?_
  · have := origPtrW_lt hb
    simp only [Bzip2.Spec.MtfRle2.maxBlock]
    omega
  refine Reads.bind (reads_readMap b.inUse (Block.used_ne_nil hg) _) ?_
  refine Reads.bind (Selectors.reads_readSelectors (Block.tablesOf b).nGroups
    (Block.tablesOf b).selector.toList (Block.nGroups_bounds b).1 (Block.nGroups_bounds b).2
    ?_ ?_ (Block.selector_facts hg).2 _) ?_
  · have := (Block.selector_size_bounds hg).1
    simpa using this
  · have := (Block.selector_size_bounds hg).2
    simpa using this
  dsimp only
  refine Reads.bind (Lengths.reads_readTables (Block.tablesOf b).nGroups
    ((Rle.MtfEncode.usedOf b.inUse).length + 2) ((Block.tablesOf b).len.toList.map Array.toList)
    (by simp [Block.len_size hg]) (fun t ht => (Block.table_legal hg t ht).2.1)
    (fun t ht x hx => (Block.table_legal hg t ht).1 x hx) _) ?_
  refine Reads.get ?_
  rw [hP]
  refine Reads.bind (Symbols.reads_readSymbols level (Rle.MtfEncode.usedOf b.inUse)
    (Block.tablesOf b).selector.toList ((Block.tablesOf b).len.toList.map Array.toList) P
    (Block.lastColumn b).data.toList (Rle.MtfEncode.length_usedOf_le b.inUse) hPlt hdec
    (Block.table_legal hg) ?_ rest) ?_
  · intro i hi
    have hlen := Block.syms_length P hP
    have hsel := Block.selector_facts hg
    have hi' : i / 50 < (Block.tablesOf b).selector.toList.length := by
      rw [Array.length_toList, hsel.1, hlen]
      omega
    refine ⟨(Block.tablesOf b).selector.toList[i / 50], List.getElem?_eq_getElem hi', ?_⟩
    rw [List.length_map, Array.length_toList, Block.len_size hg]
    exact hsel.2 _ (List.getElem_mem hi')
  simp only [Bool.false_eq_true, ↓reduceIte, decode_bwt_columnW hb]
  refine Reads.bind (reads_require _ (decide_eq_true ?_) _ _) ?_
  · rw [Block.lastColumn_length]
    exact origPtrW_lt hb
  refine Reads.bind (reads_require _ (Block.not_truncated_match _ hb.notTruncated) _ _) ?_
  refine Reads.bind (reads_require _ (by simp) _ _) ?_
  rw [Block.crc_eq hg]
  refine Reads.bind (reads_require _ ?_ _ _) ?_
  · simp
  exact Reads.pure _ _

/-- Reading the blocks after the header, for the work factor `wf`
(`StreamBits.reads_readBlocks`): the blocks, the end-of-stream magic, the combined CRC and fewer
than 8 padding bits. The reader returns what it had read before, followed by what the blocks
decode to, and leaves nothing. -/
theorem reads_readBlocksW (wf level : Nat) (pad : Nat) (hpad : pad < 8) :
    ∀ (bs : List Blocks.Block), (∀ b ∈ bs, GoodW wf level b) →
      ∀ (fuel : Nat), bs.length < fuel →
      ∀ (output : List UInt8) (c : UInt32),
      Reads (Bzip2.Spec.Format.readBlocks .upstream level fuel output c.toBitVec)
        (bs.flatMap (blockBitsW wf) ++ trailerMagic ++
          written 32 (bs.foldl (fun c b => Crc.combine c b.crc) c).toNat ++
          List.replicate pad false)
        (output ++ (bs.map fun b => Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).flatten)
        [] := by
  intro bs
  induction bs with
  | nil =>
    intro _ fuel hfuel output c
    have h := reads_readBlocks level pad hpad [] (by simp) fuel hfuel output c
    simpa using h
  | cons b bs ih =>
    intro hbs fuel hfuel output c
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hb : GoodW wf level b := hbs b (List.mem_cons_self ..)
    have hf : bs.length < f := by simp at hfuel; omega
    unfold Bzip2.Spec.Format.readBlocks
    simp only [List.flatMap_cons, List.foldl_cons, blockBitsW, blockMagic_eq, List.append_assoc]
    refine Reads.bind (reads_byte 0x31 (by omega) _) ?_
    simp only [show (0x31 : Nat) = 0x17 ↔ False by decide, ite_false]
    refine Reads.bind (reads_require _ (by simp) _ _) ?_
    refine Reads.bind (reads_expect .data [0x41, 0x59, 0x26, 0x53, 0x59] (by decide) _) ?_
    refine Reads.bind (reads_readBlockW hb _) ?_
    have h := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) f hf
      (output ++ Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList) (Crc.combine c b.crc)
    rw [← Bzip2.Proofs.Crc.combine_eq_spec]
    simpa [List.append_assoc] using h

/-- Each block takes at least one bit, so the bits of the blocks are at least as many as they. -/
theorem length_le_flatMapW (wf : Nat) :
    ∀ bs : List Blocks.Block, bs.length ≤ (bs.flatMap (blockBitsW wf)).length
  | [] => by simp
  | b :: bs => by
    have h := length_le_flatMapW wf bs
    have hb : Block.blockMagic.length = 48 := by decide
    simp only [List.length_cons, List.flatMap_cons, List.length_append, blockBitsW, hb]
    omega

/-- The specification's `readStream` reads the bits of a stream of good blocks and fewer than 8
bits of padding: it returns the level and the decodings of the blocks in turn, and leaves no
bits. -/
theorem reads_readStreamW (wf level : Nat) (hl : 1 ≤ level ∧ level ≤ 9)
    (bs : List Blocks.Block) (hbs : ∀ b ∈ bs, GoodW wf level b) (pad : Nat) (hpad : pad < 8) :
    Reads (Bzip2.Spec.Format.readStream .upstream)
      (streamBitsW wf level bs ++ List.replicate pad false)
      (level, (bs.map fun b => Bzip2.Spec.Rle1.decodeRle1 b.data.data.toList).flatten) [] := by
  unfold Bzip2.Spec.Format.readStream streamBitsW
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
  have hlen := length_le_flatMapW wf bs
  have hmagic : trailerMagic.length = 48 := by decide
  have h := reads_readBlocksW wf level pad hpad bs hbs
    (bs.flatMap (blockBitsW wf) ++ (trailerMagic ++ (written 32 (combinedCrc bs).toNat ++
      List.replicate pad false))).length
    (by simp only [List.length_append]; omega) [] 0
  simp only [List.nil_append, List.append_assoc] at h
  exact h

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
  have hr := reads_readStreamW wf level hl bs hbs pad hpad
  rw [← hz] at hr
  exact Decode.decode_eq z _ level hr

end Bzip2.Proofs.StreamInvariance.BlockBits
