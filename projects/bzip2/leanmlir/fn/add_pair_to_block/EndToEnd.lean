import add_pair_to_block.Refines
import Bzip2.Proofs.Crc

/-!
# `add_pair_to_block` meets the Spec (L4)

`add_pair_to_block_refines` (L2) chained with the project's `Oracle ⊑ Spec` theorems:
`Bzip2.Proofs.Rle.Split.addPairToBlock_block` (the Oracle's block grows by `Spec.Rle1.pair c len`,
the bytes the Spec's RLE1 encoder emits for a run of `len` bytes `c`),
`Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse` (the Oracle's CRC folds in `len` bytes `c`) and
`Bzip2.Proofs.Crc.updateByte_eq_spec` (the Oracle's table-driven CRC step is the Spec's bitwise
`Spec.Crc.crcUpdate`).
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Oracle.Compress.Blocks

/-- The Oracle's CRC of a list of bytes is the Spec's. -/
theorem foldl_updateByte (l : List UInt8) (crc : UInt32) :
    (l.foldl Bzip2.Oracle.Crc.updateByte crc).toBitVec =
      (l.map UInt8.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate crc.toBitVec := by
  induction l generalizing crc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Bzip2.Proofs.Crc.updateByte_eq_spec]

theorem ite_flag (P Q : Prop) [Decidable P] [Decidable Q] (b : Bool) (x y : BitVec 8) :
    (if (if P ∨ Q then true else b) = true then x else y) =
      if P ∨ Q ∨ b = true then x else y := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- **End to end.** With the hypotheses of `add_pair_to_block_refines`, the imported function
returns without UB, and in the memory `s'` it leaves, besides the Oracle state
`addPairToBlock S` (`Fields`):
* `s->nblock` is `S.block.size` plus the length of `Spec.Rle1.pair c S.len`, the bytes the Spec's
  RLE1 encoder emits for a run of `S.len` bytes `c`;
* `s->blockCRC` is `S.crc` with `S.len` bytes `c` folded in by the Spec's bitwise CRC step
  `Spec.Crc.crcUpdate`;
* `s->inUse[i]` is 1 for `i = c`, for `i = S.len - 4` when `S.len ≥ 4`, and where `S.inUse[i]`,
  0 elsewhere; no other bit of the `EState` changes;
* the block from `block[S.block.size]` holds `Spec.Rle1.pair c S.len`, so that if it held
  `S.block` before, it holds `S.block ++ Spec.Rle1.pair c S.len` after; no other bit of the
  block changes, nor any other block. -/
theorem add_pair_to_block_spec (X : Env) (s : GlobalState) (p blk tbl : Pointer) (S : State)
    (c : UInt8) {ne nb nt : Nat} {E : BitVec (8 * ne)} {B : BitVec (8 * nb)}
    {T : BitVec (8 * nt)}
    (hE : s.mem.mem[p.id]? = some (.live ⟨ne, E⟩)) (hEsz : p.offset.toNat + 652 ≤ ne)
    (hE64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hF : Fields E p.offset.toNat S) (hc : S.ch = some c) (hlen1 : 1 ≤ S.len)
    (hlen255 : S.len ≤ 255)
    (hbp : SLLVM.ptrToInt (PoisonOr.value blk) =
      PoisonOr.value (E.extractLsb' (8 * (p.offset.toNat + 64)) 64))
    (hB : s.mem.mem[blk.id]? = some (.live ⟨nb, B⟩)) (hBne : blk.id ≠ p.id)
    (hroom : blk.offset.toNat + (addPairToBlock S).block.size ≤ nb)
    (hovf : (addPairToBlock S).block.size < 2 ^ 31)
    (hT : X.global "BZ2_crc32Table" = PoisonOr.value tbl)
    (hTm : s.mem.mem[tbl.id]? = some (.live ⟨nt, T⟩)) (hTne : tbl.id ≠ p.id)
    (hTsz : tbl.offset.toNat + 1024 ≤ nt) (hT64 : tbl.offset.toNat + 1024 ≤ 2 ^ 64)
    (hTab : ∀ j < 256, T.extractLsb' (8 * (tbl.offset.toNat + 4 * j)) 32 =
      (Bzip2.Oracle.Crc.table[j]!).toBitVec) :
    ∃ s', (sem X (args p) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      s'.alloc = s.alloc ∧
      (∀ id, id ≠ p.id → id ≠ blk.id → s'.mem.mem[id]? = s.mem.mem[id]?) ∧
      (∃ E' : BitVec (8 * ne), s'.mem.mem[p.id]? = some (.live ⟨ne, E'⟩) ∧
        Fields E' p.offset.toNat (addPairToBlock S) ∧
        E'.extractLsb' (8 * (p.offset.toNat + 108)) 32 =
          BitVec.ofNat 32 (S.block.size + (Bzip2.Spec.Rle1.pair c S.len).length) ∧
        E'.extractLsb' (8 * (p.offset.toNat + 648)) 32 =
          (List.replicate S.len c.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate S.crc.toBitVec ∧
        (∀ i < 256, E'.extractLsb' (8 * (p.offset.toNat + 128 + i)) 8 =
          if i = c.toNat ∨ (4 ≤ S.len ∧ i = S.len - 4) ∨ S.inUse[i]! = true then 1#8 else 0#8) ∧
        ∀ k, ¬ Written p.offset.toNat k → E'.getLsbD k = E.getLsbD k) ∧
      (∃ B' : BitVec (8 * nb), s'.mem.mem[blk.id]? = some (.live ⟨nb, B'⟩) ∧
        (∀ j (hj : j < (Bzip2.Spec.Rle1.pair c S.len).length),
          B'.extractLsb' (8 * (blk.offset.toNat + S.block.size + j)) 8 =
            ((Bzip2.Spec.Rle1.pair c S.len)[j]).toBitVec) ∧
        ((∀ j < S.block.size,
            B.extractLsb' (8 * (blk.offset.toNat + j)) 8 = (S.block[j]!).toBitVec) →
          ∀ j < S.block.size + (Bzip2.Spec.Rle1.pair c S.len).length,
            B'.extractLsb' (8 * (blk.offset.toNat + j)) 8 =
              ((S.block.data.toList ++ Bzip2.Spec.Rle1.pair c S.len)[j]!).toBitVec) ∧
        ∀ k, (k < 8 * (blk.offset.toNat + S.block.size) ∨
            8 * (blk.offset.toNat + S.block.size + (Bzip2.Spec.Rle1.pair c S.len).length) ≤ k) →
          B'.getLsbD k = B.getLsbD k) := by
  obtain ⟨s', hrun, halloc, hother, ⟨E', hE', hF', hEk⟩, ⟨B', hB', hbytes, hBk⟩⟩ :=
    add_pair_to_block_refines X s p blk tbl S c hE hEsz hE64 hF hc hlen1 hlen255 hbp hB hBne
      hroom hovf hT hTm hTne hTsz hT64 hTab
  have hblk := Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hc
  have hsz : (addPairToBlock S).block.size =
      S.block.size + (Bzip2.Spec.Rle1.pair c S.len).length := by
    have := congrArg List.length hblk
    rwa [List.length_append, Bzip2.Proofs.Rle.Split.length_data,
      Bzip2.Proofs.Rle.Split.length_data] at this
  refine ⟨s', hrun, halloc, hother, ⟨E', hE', hF', ?_, ?_, ?_, hEk⟩, ⟨B', hB', ?_, ?_, ?_⟩⟩
  · rw [hF'.nblock, hsz]
  · rw [hF'.crc, (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c hc).1, foldl_updateByte,
      List.map_replicate]
  · intro i hi
    rw [hF'.inUse i hi, apb_inUse S c hc hF.inUse_size i hi, ite_flag]
  · intro j hj
    have h2 : S.block.size + j < (addPairToBlock S).block.size := by omega
    rw [Nat.add_assoc, hbytes _ (Nat.le_add_right _ _) h2, getElem!_byteArray _ _ h2, hblk,
      List.getElem!_eq_getElem?_getD, List.getElem?_append_right
        (by rw [Bzip2.Proofs.Rle.Split.length_data]; omega),
      Bzip2.Proofs.Rle.Split.length_data, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
    rfl
  · intro hold j hj
    by_cases hjn : j < S.block.size
    · rw [extract_congr (fun k _ h2 => hBk k (Or.inl (by omega))), hold j hjn,
        getElem!_byteArray _ _ hjn, List.getElem!_eq_getElem?_getD,
        List.getElem!_eq_getElem?_getD, List.getElem?_append_left
          (by rw [Bzip2.Proofs.Rle.Split.length_data]; exact hjn)]
    · rw [hbytes j (by omega) (by omega), getElem!_byteArray _ _ (by omega), hblk]
  · intro k hk
    exact hBk k (by omega)

end Bzip2LeanMLIR.Fn.add_pair_to_block
