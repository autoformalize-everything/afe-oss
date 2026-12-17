import add_pair_to_block.Run
import Bzip2.Proofs.Rle.Split

/-!
# `add_pair_to_block`: what the Oracle's `addPairToBlock` computes

`Bzip2.Oracle.Compress.Blocks.addPairToBlock` on a state `S` with a pending run (`S.ch = some c`),
read off with `Bzip2.Proofs.Rle.Split.addPairToBlock_block` and `addPairToBlock_crc_inUse`, in the
terms the C's run is proved in (`Run.lean`): the block grows by `written c S.len`, the bytes
`add_pair_to_block` writes (`bzlib.c:224-246`); the CRC is `crcN S.crc c S.len`; the flags of `c`
and, for a run of 4 or more, of `S.len - 4` are set. Nothing here is about the C.
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open Bzip2.Oracle.Compress.Blocks

/-- The bytes `add_pair_to_block` writes to the block for a run of `len` bytes `c`: `len` copies
for a run of 1 to 3 (`bzlib.c:225-236`), else four copies and the byte `len - 4`
(`bzlib.c:237-245`). -/
def written (c : UInt8) (len : Nat) : List (BitVec 8) :=
  if len ≤ 3 then List.replicate len c.toBitVec
  else List.replicate 4 c.toBitVec ++ [BitVec.ofNat 8 (len - 4)]

theorem written_length (c : UInt8) (len : Nat) :
    (written c len).length = if len ≤ 3 then len else 5 := by
  unfold written
  split_ifs <;> simp

/-- `written` is the Spec's `Rle1.pair`, byte by byte. -/
theorem written_eq_pair (c : UInt8) (len : Nat) :
    written c len = (Bzip2.Spec.Rle1.pair c len).map UInt8.toBitVec := by
  unfold written Bzip2.Spec.Rle1.pair
  by_cases h : len ≤ 3
  · rw [ite_eq_left h, ite_eq_left (by omega), List.map_replicate]
  · rw [ite_eq_right h, ite_eq_right (by omega), List.map_append, List.map_replicate]
    rfl

theorem getElem!_byteArray (b : ByteArray) (j : Nat) (h : j < b.size) :
    b[j]! = b.data.toList[j]! := by
  rw [getElem!_pos b j h, ByteArray.getElem_eq_getElem_data, List.getElem!_eq_getElem?_getD]
  simp [h]

theorem getElem!_setIfInBounds {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) : (a.setIfInBounds i v)[j]! = if i = j then v else a[j]! := by
  have : j < (a.setIfInBounds i v).size := by simpa using hj
  rw [getElem!_pos (a.setIfInBounds i v) j this, getElem!_pos a j hj,
    Array.getElem_setIfInBounds hj]

/-- `state_in_ch` and `state_in_len` are not changed. -/
theorem apb_ch (S : State) : (addPairToBlock S).ch = S.ch :=
  (Bzip2.Proofs.Rle.Split.addPairToBlock_ch S).1

theorem apb_len (S : State) : (addPairToBlock S).len = S.len :=
  (Bzip2.Proofs.Rle.Split.addPairToBlock_ch S).2

section
variable (S : State) (c : UInt8) (hc : S.ch = some c)
include hc

/-- The block grows by the bytes `add_pair_to_block` writes. -/
theorem apb_size :
    (addPairToBlock S).block.size = S.block.size + (written c S.len).length := by
  have := congrArg List.length (Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hc)
  rw [List.length_append, Bzip2.Proofs.Rle.Split.length_data,
    Bzip2.Proofs.Rle.Split.length_data] at this
  rw [this, written_eq_pair, List.length_map]

/-- The block's bytes before `S.block.size` are `S`'s. -/
theorem apb_get_lt (j : Nat) (hj : j < S.block.size) :
    (addPairToBlock S).block[j]! = S.block[j]! := by
  have hs := apb_size S c hc
  rw [getElem!_byteArray _ j (by omega), getElem!_byteArray _ j hj,
    Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hc, List.getElem!_eq_getElem?_getD,
    List.getElem!_eq_getElem?_getD, List.getElem?_append_left
      (by rw [Bzip2.Proofs.Rle.Split.length_data]; exact hj)]

/-- The block's bytes from `S.block.size` on are `written c S.len`. -/
theorem apb_get_ge (j : Nat) (hj : S.block.size ≤ j)
    (hj' : j < (addPairToBlock S).block.size) :
    ((addPairToBlock S).block[j]!).toBitVec = (written c S.len)[j - S.block.size]! := by
  have hs := apb_size S c hc
  have hl : j - S.block.size < (Bzip2.Spec.Rle1.pair c S.len).length := by
    have := (written_eq_pair c S.len) ▸ (show j - S.block.size < (written c S.len).length by
      omega)
    simpa using this
  rw [getElem!_byteArray _ j hj', Bzip2.Proofs.Rle.Split.addPairToBlock_block S c hc,
    List.getElem!_eq_getElem?_getD, List.getElem?_append_right
      (by rw [Bzip2.Proofs.Rle.Split.length_data]; exact hj),
    Bzip2.Proofs.Rle.Split.length_data, written_eq_pair, List.getElem!_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

/-- The CRC is `S.crc` with `S.len` bytes `c` folded in (`crcN`). -/
theorem apb_crc : (addPairToBlock S).crc = crcN S.crc c S.len :=
  (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c hc).1

theorem apb_inUse_size : (addPairToBlock S).inUse.size = S.inUse.size := by
  rw [(Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c hc).2]
  split_ifs <;> simp

/-- The flags: `c`'s, and `len - 4`'s when `len ≥ 4`, are set; the others are `S`'s. -/
theorem apb_inUse (hs : S.inUse.size = 256) (i : Nat) (hi : i < 256) :
    (addPairToBlock S).inUse[i]! =
      if i = c.toNat ∨ (4 ≤ S.len ∧ i = S.len - 4) then true else S.inUse[i]! := by
  rw [(Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c hc).2]
  split_ifs with h3 h1 h1
  · rw [getElem!_setIfInBounds _ _ _ _ (by omega), ite_eq_left (by omega)]
  · rw [getElem!_setIfInBounds _ _ _ _ (by omega), ite_eq_right (by omega)]
  · rw [getElem!_setIfInBounds _ _ _ _ (by simp; omega), getElem!_setIfInBounds _ _ _ _ (by omega)]
    by_cases e : S.len - 4 = i
    · rw [ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_left (by omega)]
  · rw [getElem!_setIfInBounds _ _ _ _ (by simp; omega), getElem!_setIfInBounds _ _ _ _ (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]

end

end Bzip2LeanMLIR.Fn.add_pair_to_block
