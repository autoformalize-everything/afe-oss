import Bzip2.Proofs.Rle.Split
import Bzip2.Proofs.Crc

/-!
# RLE1 encoding: what each block of the oracle's splitting holds

For a level from 1, every block of `Bzip2.Oracle.Compress.Blocks.split` (`blockOk_of_mem_split`):
* has the CRC of the bytes it decodes to (`crc_eq_of_mem_split`, and in the specification's
  terms `crc_toBitVec_of_mem_split`): `add_pair_to_block` folds the run's bytes into `blockCRC`
  when it writes the run (`bzlib.c:220-222`), and `BZ2_compressBlock` finalises it
  (`compress.c:606`);
* has an `inUse` that marks exactly its bytes (`inUse_of_mem_split`): the run's byte and, for a
  run of 4 or more, its count byte (`bzlib.c:223`, `bzlib.c:238`);
* is not empty and has at most `nblockMax level + 9` bytes, so at most `100000 * level`
  (`size_pos_of_mem_split`, `size_le_of_mem_split`): a block is closed once it has
  `nblockMax level` bytes (`bzlib.c:298`), the run written last adds at most 5 bytes, and with
  `oneShot` the final `flush_RL` (`bzlib.c:385`) may write one more run into a full block.

The proof extends the invariant of `Bzip2.Proofs.Rle.Split` with these facts (`Facts`): for the
block being filled, its CRC state is that of the bytes it decodes to, `inUse` marks its bytes,
and it has at most `nblockMax level + 4` bytes. Level 0 is excluded: there `nblockMax` is 0, so
`split` closes the block before every byte, also when it is empty (the library rejects level 0,
`bzlib.c:159-161`).
-/

namespace Bzip2.Proofs.Rle.SplitFacts

open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks Bzip2.Spec.Rle1 Bzip2.Proofs.Rle.Runs
  Bzip2.Proofs.Rle.Split

/-- What a closed block of `split` satisfies, for the block limit `max`: its CRC is that of the
bytes it decodes to, its `inUse` marks exactly its bytes, and it has 1 to `max + 9` bytes. -/
def BlockOk (max : Nat) (b : Block) : Prop :=
  b.crc = Crc.finalise ((decodeRle1 b.data.data.toList).foldl Crc.updateByte Crc.init) ∧
    b.inUse.size = 256 ∧ (∀ x : UInt8, b.inUse[x.toNat]! = true ↔ x ∈ b.data.data.toList) ∧
    0 < b.data.size ∧ b.data.size ≤ max + 9

/-- What the block being filled satisfies: its CRC state is that of the bytes it decodes to, its
`inUse` marks exactly its bytes, and it has at most `max + 4` bytes. -/
def StateOk (max : Nat) (s : State) : Prop :=
  s.crc = (decodeRle1 s.block.data.toList).foldl Crc.updateByte Crc.init ∧
    s.inUse.size = 256 ∧ (∀ x : UInt8, s.inUse[x.toNat]! = true ↔ x ∈ s.block.data.toList) ∧
    s.block.size ≤ max + 4

/-- `BlockOk` for the closed blocks and `StateOk` for the block being filled. -/
def Facts (max : Nat) (acc : Array Block × State) : Prop :=
  (∀ b ∈ acc.1.toList, BlockOk max b) ∧ StateOk max acc.2

theorem setIfInBounds_true (arr : Array Bool) (h : arr.size = 256) (i : Nat) (x : UInt8) :
    (arr.setIfInBounds i true)[x.toNat]! = true ↔ (x.toNat = i ∨ arr[x.toNat]! = true) := by
  have hxa : x.toNat < arr.size := by rw [h]; exact x.toNat_lt
  have hxs : x.toNat < (arr.setIfInBounds i true).size := by
    rw [Array.size_setIfInBounds]; exact hxa
  rw [getElem!_pos (arr.setIfInBounds i true) x.toNat hxs, getElem!_pos arr x.toNat hxa,
    Array.getElem_setIfInBounds hxa]
  by_cases hij : i = x.toNat
  · simp [hij]
  · simp [hij, Ne.symm hij]

theorem mem_pair (c x : UInt8) (n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 255) :
    x ∈ pair c n ↔ x = c ∨ (4 ≤ n ∧ x.toNat = n - 4) := by
  unfold pair
  split
  · rename_i h4
    simp only [List.mem_replicate]
    constructor
    · rintro ⟨-, rfl⟩; exact Or.inl rfl
    · rintro (rfl | ⟨h, -⟩)
      · exact ⟨by omega, rfl⟩
      · omega
  · rename_i h4
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
    have hof : ∀ y : UInt8, y = UInt8.ofNat (n - 4) ↔ y.toNat = n - 4 := by
      intro y
      constructor
      · rintro rfl
        exact UInt8.toNat_ofNat_of_lt' (by change n - 4 < 256; omega)
      · intro hy
        apply UInt8.toNat_inj.1
        rw [hy, UInt8.toNat_ofNat_of_lt' (by change n - 4 < 256; omega)]
    rw [hof]
    constructor
    · rintro (⟨-, rfl⟩ | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, h⟩
    · rintro (rfl | ⟨-, h⟩)
      · exact Or.inl ⟨by omega, rfl⟩
      · exact Or.inr h

theorem length_pair_le (c : UInt8) (n : Nat) : (pair c n).length ≤ 5 := by
  unfold pair
  split
  · rw [List.length_replicate]
    omega
  · rw [List.length_append, List.length_replicate, List.length_singleton]

theorem decode_addPair (s : State) (c : UInt8) (hc : s.ch = some c) (hrun : RunOk s) :
    decodeRle1 (addPairToBlock s).block.data.toList =
      decodeRle1 s.block.data.toList ++ List.replicate s.len c := by
  unfold RunOk at hrun
  rw [hc] at hrun
  obtain ⟨hcomp, h1, h255⟩ := hrun
  rw [decodeRle1, addPairToBlock_block s c hc, decState_append,
    foldl_pair _ _ c s.len hcomp h1 h255]
  rfl

/-- `add_pair_to_block` keeps `StateOk`, with 5 more bytes allowed. -/
theorem stateOk_addPair (s : State) (hrun : RunOk s)
    (h : s.crc = (decodeRle1 s.block.data.toList).foldl Crc.updateByte Crc.init ∧
      s.inUse.size = 256 ∧ (∀ x : UInt8, s.inUse[x.toNat]! = true ↔ x ∈ s.block.data.toList)) :
    (addPairToBlock s).crc =
        (decodeRle1 (addPairToBlock s).block.data.toList).foldl Crc.updateByte Crc.init ∧
      (addPairToBlock s).inUse.size = 256 ∧
      (∀ x : UInt8, (addPairToBlock s).inUse[x.toNat]! = true ↔
        x ∈ (addPairToBlock s).block.data.toList) ∧
      (addPairToBlock s).block.size ≤ s.block.size + 5 := by
  obtain ⟨hcrc, hsize, hin⟩ := h
  cases hch : s.ch with
  | none =>
    rw [addPairToBlock_none s hch]
    exact ⟨hcrc, hsize, hin, by omega⟩
  | some c =>
    have hrun' := hrun
    unfold RunOk at hrun'
    rw [hch] at hrun'
    obtain ⟨-, h1, h255⟩ := hrun'
    obtain ⟨hcrc', hin'⟩ := addPairToBlock_crc_inUse s c hch
    have hblock := addPairToBlock_block s c hch
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcrc', decode_addPair s c hch hrun, List.foldl_append, hcrc]
    · rw [hin']
      split <;> simp [hsize]
    · intro x
      rw [hblock, List.mem_append, mem_pair c x s.len h1 h255, hin']
      have hc256 : c.toNat < 256 := c.toNat_lt
      have hx : x.toNat = c.toNat ↔ x = c := ⟨fun h => UInt8.toNat_inj.1 h, fun h => h ▸ rfl⟩
      split
      · rename_i h3
        rw [setIfInBounds_true _ hsize, hin x, hx]
        constructor
        · rintro (h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · rintro (h | h | ⟨h4, -⟩)
          · exact Or.inr h
          · exact Or.inl h
          · omega
      · rename_i h3
        rw [setIfInBounds_true _ (by simp [hsize]), setIfInBounds_true _ hsize, hin x, hx]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inr ⟨by omega, h⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · rintro (h | h | ⟨-, h⟩)
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
    · rw [← length_data, ← length_data, hblock, List.length_append]
      have := length_pair_le c s.len
      omega

theorem replicate_false (x : UInt8) : (Array.replicate 256 false)[x.toNat]! = false := by
  rw [getElem!_pos _ x.toNat (by rw [Array.size_replicate]; exact x.toNat_lt)]
  simp

theorem facts_init (max : Nat) : Facts max (#[], {}) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simp [decodeRle1, decState]
  · simp
  · intro x
    simp [replicate_false]
  · simp

theorem facts_close (max : Nat) (hmax : 0 < max) (blocks : Array Block) (s : State)
    (hfull : max ≤ s.block.size) (h : Facts max (blocks, s)) :
    Facts max (blocks.push s.toBlock, s.next) := by
  obtain ⟨hblocks, hcrc, hsize, hin, hlen⟩ := h
  dsimp only at hblocks hcrc hsize hin hlen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hblocks b hb
    · exact ⟨by simp only [State.toBlock, hcrc], hsize, hin,
        by simp only [State.toBlock]; omega, by simp only [State.toBlock]; omega⟩
  · simp [State.next, decodeRle1, decState]
  · simp [State.next]
  · intro x
    simp [State.next, replicate_false]
  · simp [State.next]

theorem facts_add (max : Nat) (blocks : Array Block) (s : State) (p : List UInt8) (b : UInt8)
    (hinv : Inv (blocks, s) p) (h : Facts max (blocks, s)) (hlt : s.block.size < max) :
    Facts max (blocks, addCharToBlock s b) := by
  obtain ⟨hblocks, hcrc, hsize, hin, hlen⟩ := h
  dsimp only at hblocks hcrc hsize hin hlen
  have hrun : RunOk s := hinv.2.2
  refine ⟨hblocks, ?_⟩
  unfold addCharToBlock
  split
  · exact ⟨hcrc, hsize, hin, by omega⟩
  · obtain ⟨hcrc', hsize', hin', hlen'⟩ := stateOk_addPair s hrun ⟨hcrc, hsize, hin⟩
    refine ⟨hcrc', hsize', hin', ?_⟩
    show (addPairToBlock s).block.size ≤ max + 4
    omega

theorem facts_step (max : Nat) (hmax : 0 < max) (acc : Array Block × State) (p : List UInt8)
    (b : UInt8) (hinv : Inv acc p) (h : Facts max acc) : Facts max (step max acc b) := by
  unfold step
  split
  · rename_i hfull
    have h' := facts_close max hmax acc.1 acc.2 hfull h
    exact facts_add max _ _ p b (inv_close acc.1 acc.2 p hinv) h' (by simp [State.next]; omega)
  · rename_i hfull
    exact facts_add max _ _ p b hinv h (by omega)

theorem facts_foldl (max : Nat) (hmax : 0 < max) (l : List UInt8) :
    ∀ (acc : Array Block × State) (p : List UInt8), Inv acc p → Facts max acc →
      Facts max (l.foldl (step max) acc) := by
  induction l with
  | nil => intro acc p _ h; exact h
  | cons b l ih =>
    intro acc p hinv h
    exact ih _ _ (inv_step max acc p b hinv) (facts_step max hmax acc p b hinv h)

/-- Every block of `split`, at a level from 1, has the CRC of the bytes it decodes to, an
`inUse` that marks exactly its bytes, and 1 to `nblockMax level + 9` bytes. -/
theorem blockOk_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ (split level input oneShot).toList) :
    BlockOk (nblockMax level) b := by
  have hmax : 0 < nblockMax level := by unfold nblockMax; omega
  have hinv0 := inv_foldl (nblockMax level) input.data.toList (#[], {}) [] inv_init
  rw [List.nil_append] at hinv0
  have hf0 := facts_foldl (nblockMax level) hmax input.data.toList (#[], {}) [] inv_init
    (facts_init _)
  have hboth : Inv (closeLast oneShot (nblockMax level)
      (input.data.toList.foldl (step (nblockMax level)) (#[], {}))) input.data.toList ∧
      Facts (nblockMax level) (closeLast oneShot (nblockMax level)
        (input.data.toList.foldl (step (nblockMax level)) (#[], {}))) := by
    unfold closeLast
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      exact ⟨inv_close _ _ _ hinv0, facts_close _ hmax _ _ hc.2 hf0⟩
    · exact ⟨hinv0, hf0⟩
  rw [split_eq] at hb
  revert hb
  generalize closeLast oneShot (nblockMax level)
    (input.data.toList.foldl (step (nblockMax level)) (#[], {})) = acc at hboth ⊢
  obtain ⟨hinv, hblocks, hcrc, hsize, hin, hlen⟩ := hboth
  intro hb
  unfold flushLast at hb
  split at hb
  · rename_i hpos
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hblocks b hb
    · obtain ⟨hcrc', hsize', hin', hlen'⟩ :=
        stateOk_addPair acc.2 hinv.2.2 ⟨hcrc, hsize, hin⟩
      exact ⟨by simp [State.toBlock, hcrc'], hsize', hin', by simp [State.toBlock]; omega,
        by simp [State.toBlock]; omega⟩
  · exact hblocks b hb

theorem mem_toList {level : Nat} {input : ByteArray} {oneShot : Bool} {b : Block}
    (hb : b ∈ split level input oneShot) : b ∈ (split level input oneShot).toList := by
  simpa using hb

/-- Each block's CRC is the CRC of the bytes it decodes to (`bzlib.c:220-222`, `compress.c:606`). -/
theorem crc_eq_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ split level input oneShot) :
    b.crc = Crc.finalise ((decodeRle1 b.data.toList).foldl Crc.updateByte Crc.init) := by
  rw [toList_eq]
  exact (blockOk_of_mem_split level hlevel input oneShot b (mem_toList hb)).1

theorem foldl_updateByte (bytes : List UInt8) (c : UInt32) :
    (bytes.foldl Crc.updateByte c).toBitVec =
      (bytes.map UInt8.toBitVec).foldl Spec.Crc.crcUpdate c.toBitVec := by
  induction bytes generalizing c with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Bzip2.Proofs.Crc.updateByte_eq_spec]

/-- Each block's CRC, in the specification's terms: `blockCrc` of the bytes it decodes to. -/
theorem crc_toBitVec_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ split level input oneShot) :
    b.crc.toBitVec = Spec.Crc.blockCrc ((decodeRle1 b.data.toList).map UInt8.toBitVec) := by
  rw [crc_eq_of_mem_split level hlevel input oneShot b hb, Crc.finalise, UInt32.toBitVec_not,
    foldl_updateByte]
  rfl

/-- Each block's `inUse` marks exactly the bytes of the block (`bzlib.c:223`, `bzlib.c:238`). -/
theorem inUse_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ split level input oneShot) :
    ∀ x : UInt8, b.inUse[x.toNat]! = true ↔ x ∈ b.data.toList := by
  rw [toList_eq]
  exact (blockOk_of_mem_split level hlevel input oneShot b (mem_toList hb)).2.2.1

/-- No block is empty. -/
theorem size_pos_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ split level input oneShot) : 0 < b.data.size :=
  (blockOk_of_mem_split level hlevel input oneShot b (mem_toList hb)).2.2.2.1

/-- A block has at most `nblockMax level + 9 = 100000 * level - 10` bytes: it is closed once it
has `nblockMax level` bytes or more, the run written last adds at most 5, and with `oneShot` the
final `flush_RL` may add one more run to a full block. -/
theorem size_le_of_mem_split (level : Nat) (hlevel : 1 ≤ level) (input : ByteArray)
    (oneShot : Bool) (b : Block) (hb : b ∈ split level input oneShot) :
    b.data.size ≤ 100000 * level := by
  have h := (blockOk_of_mem_split level hlevel input oneShot b (mem_toList hb)).2.2.2.2
  unfold nblockMax at h
  omega

end Bzip2.Proofs.Rle.SplitFacts
