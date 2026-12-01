import Bzip2.Oracle.Compress.Blocks
import Bzip2.Proofs.Rle.Runs

/-!
# RLE1 encoding: the oracle's blocks decode back to the input

`Bzip2.Oracle.Compress.Blocks.split` reads the input byte by byte as `copy_input_until_stop`
does (`bzlib.c:289-329`): it closes the block when it is full, before the next byte
(`bzlib.c:298`), and adds the byte with `ADD_CHAR_TO_BLOCK` (`bzlib.c:260-284`), which writes the
pending run with `add_pair_to_block` (`bzlib.c:216-247`) when the byte ends it. `split_decode`
proves that decoding each block with the specification's `Rle1.decodeRle1` and concatenating
gives the input back, for every level, input and `oneShot`; `not_truncated_of_mem_split`, that
no block ends right after four equal bytes, so that the decompressor accepts each of them.

The proof is an invariant of the loop (`Inv`): the closed blocks, the block being filled and the
pending run decode to the input read so far, and the decoder, after the block being filled, may
take the pending run (`RunOk`, with `Runs.Compat`): a run of 1 to 3 bytes is cut only by a
different byte, and a longer one ends with its count byte, after which the decoder starts
afresh. A block is closed only between runs, and a run that is still pending when its block is
closed is written to the next block (`State.next` keeps it, `bzlib.c:390-393` do not flush it),
so each block decodes on its own. After the loop, the optional closing of a full block
(`closeLast`), `flush_RL` (`bzlib.c:252-256`, called at `bzlib.c:385`) and the closing of the
last block if it is not empty (`compress.c:604`) keep the invariant (`flushLast`).

Choices. `ByteArray` loops are turned into folds over the bytes as a list (`forIn_eq`), and
`ByteArray.toList` is the list of the underlying array (`toList_eq`).
-/

namespace Bzip2.Proofs.Rle.Split

open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks Bzip2.Spec.Rle1 Bzip2.Proofs.Rle.Runs

/-! ### Byte arrays and their loops -/

theorem length_data (as : ByteArray) : as.data.toList.length = as.size := by
  rw [Array.length_toList, ByteArray.size_data]

theorem forIn_loop_eq {β : Type} (as : ByteArray) (f : UInt8 → β → Id (ForInStep β)) :
    ∀ (i : Nat) (h : i ≤ as.size) (b : β),
      ByteArray.forIn.loop as f i h b = forIn (as.data.toList.drop (as.size - i)) b f := by
  intro i
  induction i with
  | zero =>
    intro h b
    rw [ByteArray.forIn.loop, Nat.sub_zero, List.drop_eq_nil_of_le (by rw [length_data]; omega)]
    rfl
  | succ i ih =>
    intro h b
    rw [ByteArray.forIn.loop]
    have hlt : as.size - (i + 1) < as.data.toList.length := by rw [length_data]; omega
    rw [List.drop_eq_getElem_cons hlt, List.forIn_cons]
    have hidx : as.size - 1 - i = as.size - (i + 1) := by omega
    simp only [hidx, show as.size - (i + 1) + 1 = as.size - i by omega, ih]
    simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_toList]
    rfl

/-- A `for` loop over a `ByteArray` is a `for` loop over its bytes as a list. -/
theorem forIn_eq {β : Type} (as : ByteArray) (b : β) (f : UInt8 → β → Id (ForInStep β)) :
    forIn as b f = forIn as.data.toList b f := by
  show ByteArray.forIn as b f = _
  rw [ByteArray.forIn, forIn_loop_eq, Nat.sub_self, List.drop_zero]

theorem toList_loop (data : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop data i acc = acc.reverse ++ data.data.toList.drop i := by
  fun_induction ByteArray.toList.loop data i acc with
  | case1 i r h ih =>
    have hi : i < data.data.size := h
    have hd := List.drop_eq_getElem_cons (l := data.data.toList) (i := i) (by simpa using hi)
    rw [ih, hd]
    simp [ByteArray.get!, getElem!_pos data.data i hi]
  | case2 i r h =>
    rw [List.drop_eq_nil_of_le (by simpa using h)]
    simp

/-- `ByteArray.toList` is the list of the underlying array. -/
theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop]
  simp

/-- A `for` loop whose body always continues is a left fold. -/
theorem forIn_eq_foldl {α β : Type} (l : List α) (init : β) (body : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, body a b = pure (.yield (g b a))) :
    forIn l init body = pure (l.foldl g init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h]
    exact ih (g init a)

theorem foldl_push (bs : ByteArray) (c : UInt8) (l : List Nat) :
    (l.foldl (fun b _ => b.push c) bs).data.toList =
      bs.data.toList ++ List.replicate l.length c := by
  induction l generalizing bs with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [ByteArray.push, List.replicate_succ]

/-! ### `add_pair_to_block` and `ADD_CHAR_TO_BLOCK` -/

theorem addPairToBlock_none (s : State) (h : s.ch = none) : addPairToBlock s = s := by
  unfold addPairToBlock
  rw [h]

theorem addPairToBlock_block (s : State) (c : UInt8) (hc : s.ch = some c) :
    (addPairToBlock s).block.data.toList = s.block.data.toList ++ pair c s.len := by
  unfold addPairToBlock
  rw [hc]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, Nat.reduceAdd, Nat.toUInt8_eq,
    pure_bind]
  unfold pair
  split
  · rename_i h3
    rw [ite_eq_left (by omega)]
    exact (foldl_push s.block c _).trans (by rw [List.length_range'])
  · rename_i h3
    rw [ite_eq_right (by omega)]
    change ((List.foldl (fun b _ => b.push c) s.block (List.range' 0 4)).data.push
      (UInt8.ofNat (s.len - 4))).toList = _
    rw [Array.toList_push, foldl_push]
    simp [List.replicate_succ]

theorem addPairToBlock_ch (s : State) :
    (addPairToBlock s).ch = s.ch ∧ (addPairToBlock s).len = s.len := by
  unfold addPairToBlock
  split
  · exact ⟨rfl, rfl⟩
  · simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
      bind_pure_comp, map_pure, pure_bind]
    split <;> exact ⟨rfl, rfl⟩

theorem foldl_crc (crc : UInt32) (c : UInt8) (l : List Nat) :
    l.foldl (fun b _ => Crc.updateByte b c) crc =
      (List.replicate l.length c).foldl Crc.updateByte crc := by
  induction l generalizing crc with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.length_cons, List.replicate_succ, List.foldl_cons]

theorem addPairToBlock_crc_inUse (s : State) (c : UInt8) (hc : s.ch = some c) :
    (addPairToBlock s).crc = (List.replicate s.len c).foldl Crc.updateByte s.crc ∧
      (addPairToBlock s).inUse = if s.len ≤ 3 then s.inUse.setIfInBounds c.toNat true
        else (s.inUse.setIfInBounds c.toNat true).setIfInBounds (s.len - 4) true := by
  unfold addPairToBlock
  rw [hc]
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    Array.set!_eq_setIfInBounds, bind_pure_comp, map_pure, Nat.reduceAdd, Nat.toUInt8_eq,
    pure_bind]
  split <;> exact ⟨(foldl_crc _ _ _).trans (by rw [List.length_range']), rfl⟩

/-! ### The loop of `split` -/

/-- One pass of the loop of `split`: close the block if it is full (`bzlib.c:298`), then add
the byte (`ADD_CHAR_TO_BLOCK`). -/
def step (max : Nat) (acc : Array Block × State) (b : UInt8) : Array Block × State :=
  if acc.2.block.size ≥ max then (acc.1.push acc.2.toBlock, addCharToBlock acc.2.next b)
  else (acc.1, addCharToBlock acc.2 b)

/-- The bytes of the run still pending in `s` (`state_in_ch`, `state_in_len`). -/
def pendingOf (s : State) : List UInt8 :=
  match s.ch with
  | none => []
  | some c => List.replicate s.len c

/-- The decoder, after the bytes of the block being filled, may take the pending run, which has
1 to 255 bytes; with no run pending (before the first byte), it has no run open. -/
def RunOk (s : State) : Prop :=
  match s.ch with
  | none => (decState s.block.data.toList).run = none
  | some c => Compat (decState s.block.data.toList).run c ∧ 1 ≤ s.len ∧ s.len ≤ 255

/-- What the loop of `split` keeps after reading the bytes `p`: the closed blocks, then the block
being filled, then the pending run decode to `p`; no closed block ends right after four equal
bytes; and the decoder may take the pending run. -/
def Inv (acc : Array Block × State) (p : List UInt8) : Prop :=
  (acc.1.toList.map fun b => decodeRle1 b.data.data.toList).flatten ++
      decodeRle1 acc.2.block.data.toList ++ pendingOf acc.2 = p ∧
    (∀ b ∈ acc.1.toList, ¬ Truncated b.data.data.toList) ∧ RunOk acc.2

theorem not_truncated_of_runOk (s : State) (h : RunOk s) :
    ¬ Truncated s.block.data.toList := by
  rintro ⟨c, hc⟩
  unfold RunOk at h
  split at h
  · rw [hc] at h
    exact absurd h (by simp)
  · rw [hc] at h
    simp [Compat] at h

theorem inv_close (blocks : Array Block) (s : State) (p : List UInt8) (h : Inv (blocks, s) p) :
    Inv (blocks.push s.toBlock, s.next) p := by
  obtain ⟨hdec, htr, hrun⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdec]
    simp [State.toBlock, State.next, pendingOf, decodeRle1, decState]
  · intro b hb
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact htr b hb
    · exact not_truncated_of_runOk s hrun
  · unfold RunOk at hrun ⊢
    simp only [State.next]
    split
    · rfl
    · rename_i c hc
      rw [hc] at hrun
      exact ⟨trivial, hrun.2⟩

theorem inv_add (blocks : Array Block) (s : State) (p : List UInt8) (b : UInt8)
    (h : Inv (blocks, s) p) : Inv (blocks, addCharToBlock s b) (p ++ [b]) := by
  obtain ⟨hdec, htr, hrun⟩ := h
  dsimp only at hdec htr hrun
  unfold addCharToBlock
  by_cases hext : (s.ch == some b && s.len != 255) = true
  · rw [ite_eq_left hext]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hext
    obtain ⟨hch, hlen⟩ := hext
    unfold RunOk at hrun
    rw [hch] at hrun
    obtain ⟨hc, h1, h255⟩ := hrun
    refine ⟨?_, htr, ?_⟩
    · rw [← hdec]
      simp [pendingOf, hch, List.replicate_succ']
    · unfold RunOk
      simp only [hch]
      exact ⟨hc, by omega, by omega⟩
  · rw [ite_eq_right hext]
    have ⟨hch', hlen'⟩ := addPairToBlock_ch s
    cases hch : s.ch with
    | none =>
      rw [addPairToBlock_none s hch]
      unfold RunOk at hrun
      rw [hch] at hrun
      refine ⟨?_, htr, ?_⟩
      · rw [← hdec]
        simp [pendingOf, hch]
      · unfold RunOk
        simp only [hrun]
        exact ⟨trivial, Nat.le_refl _, by omega⟩
    | some c =>
      unfold RunOk at hrun
      rw [hch] at hrun
      obtain ⟨hc, h1, h255⟩ := hrun
      have hblock := addPairToBlock_block s c hch
      have hdecb : decState (addPairToBlock s).block.data.toList =
          { out := (decState s.block.data.toList).out ++ List.replicate s.len c,
            run := if s.len < 4 then some (c, s.len) else none } := by
        rw [hblock, decState_append]
        exact foldl_pair _ _ c s.len hc h1 h255
      refine ⟨?_, htr, ?_⟩
      · rw [← hdec]
        simp only [decodeRle1, hdecb, pendingOf, hch, List.append_assoc, List.replicate_one]
      · unfold RunOk
        simp only [hdecb]
        refine ⟨?_, Nat.le_refl _, by omega⟩
        split
        · rename_i h4
          refine ⟨h4, fun hcb => hext ?_⟩
          simp [hch, hcb]
          omega
        · trivial

theorem inv_step (max : Nat) (acc : Array Block × State) (p : List UInt8) (b : UInt8)
    (h : Inv acc p) : Inv (step max acc b) (p ++ [b]) := by
  unfold step
  split
  · exact inv_add _ _ _ b (inv_close acc.1 acc.2 p h)
  · exact inv_add _ _ _ b h

theorem inv_foldl (max : Nat) (l : List UInt8) (acc : Array Block × State) (p : List UInt8)
    (h : Inv acc p) : Inv (l.foldl (step max) acc) (p ++ l) := by
  induction l generalizing acc p with
  | nil => simpa using h
  | cons b l ih =>
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    exact ih _ _ (inv_step max acc p b h)

theorem inv_init : Inv (#[], {}) [] := by
  refine ⟨?_, by simp, ?_⟩
  · simp [pendingOf, decodeRle1, decState]
  · simp [RunOk, decState]

/-- After the loop of `split`: a block that is full after the last byte is closed first, unless
the whole input came in one `BZ_FINISH` call (`bzlib.c:390-393`, `oneShot`). -/
def closeLast (oneShot : Bool) (max : Nat) (acc : Array Block × State) : Array Block × State :=
  if (!oneShot && decide (acc.2.block.size ≥ max)) = true then
    (acc.1.push acc.2.toBlock, acc.2.next)
  else acc

/-- The end of `split`: `flush_RL` writes the pending run (`bzlib.c:385`), and the last block
is closed if it is not empty (`compress.c:604`). -/
def flushLast (acc : Array Block × State) : Array Block :=
  if (addPairToBlock acc.2).block.size > 0 then acc.1.push (addPairToBlock acc.2).toBlock
  else acc.1

/-- `split` is its loop, as a left fold of `step` over the input, then `closeLast` and
`flushLast`. -/
theorem split_eq (level : Nat) (input : ByteArray) (oneShot : Bool) :
    split level input oneShot =
      flushLast (closeLast oneShot (nblockMax level)
        (input.data.toList.foldl (step (nblockMax level)) (#[], {}))) := by
  unfold split flushLast closeLast
  simp only [Id.run]
  rw [forIn_eq, forIn_eq_foldl _ _ _ (step (nblockMax level))]
  · simp only [pure_bind]
    split <;> rfl
  · intro a b
    unfold step
    split <;> rfl

theorem inv_flush (acc : Array Block × State) (p : List UInt8) (h : Inv acc p) :
    (acc.1.toList.map fun b => decodeRle1 b.data.data.toList).flatten ++
        decodeRle1 (addPairToBlock acc.2).block.data.toList = p ∧
      ¬ Truncated (addPairToBlock acc.2).block.data.toList := by
  obtain ⟨hdec, -, hrun⟩ := h
  unfold RunOk at hrun
  cases hch : acc.2.ch with
  | none =>
    rw [hch] at hrun
    rw [addPairToBlock_none _ hch]
    refine ⟨by rw [← hdec]; simp [pendingOf, hch], ?_⟩
    rintro ⟨c, hc⟩
    rw [hrun] at hc
    exact absurd hc (by simp)
  | some c =>
    rw [hch] at hrun
    obtain ⟨hc, h1, h255⟩ := hrun
    have hdecb : decState (addPairToBlock acc.2).block.data.toList =
        { out := (decState acc.2.block.data.toList).out ++ List.replicate acc.2.len c,
          run := if acc.2.len < 4 then some (c, acc.2.len) else none } := by
      rw [addPairToBlock_block _ c hch, decState_append]
      exact foldl_pair _ _ c _ hc h1 h255
    refine ⟨?_, ?_⟩
    · rw [← hdec]
      simp only [decodeRle1, hdecb, pendingOf, hch, List.append_assoc]
    · rintro ⟨c', hc'⟩
      rw [hdecb] at hc'
      split at hc'
      · simp at hc'
        omega
      · simp at hc'

/-- The blocks of `split` decode to its input, and none ends right after four equal bytes. -/
theorem split_spec (level : Nat) (input : ByteArray) (oneShot : Bool) :
    ((split level input oneShot).toList.map fun b => decodeRle1 b.data.data.toList).flatten =
        input.data.toList ∧
      ∀ b ∈ (split level input oneShot).toList, ¬ Truncated b.data.data.toList := by
  have hinv : Inv (closeLast oneShot (nblockMax level)
      (input.data.toList.foldl (step (nblockMax level)) (#[], {}))) input.data.toList := by
    have h := inv_foldl (nblockMax level) input.data.toList (#[], {}) [] inv_init
    rw [List.nil_append] at h
    unfold closeLast
    split
    · exact inv_close _ _ _ h
    · exact h
  rw [split_eq]
  generalize closeLast oneShot (nblockMax level)
    (input.data.toList.foldl (step (nblockMax level)) (#[], {})) = acc at hinv ⊢
  have ⟨hdec, hlast⟩ := inv_flush acc _ hinv
  have htr := hinv.2.1
  unfold flushLast
  split
  · refine ⟨?_, ?_⟩
    · rw [← hdec]
      simp [State.toBlock]
    · intro b hb
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact htr b hb
      · exact hlast
  · rename_i hsize
    refine ⟨?_, htr⟩
    have hnil : (addPairToBlock acc.2).block.data.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [length_data]
      omega
    rw [hnil] at hdec
    simpa [decodeRle1, decState] using hdec

/-- The oracle's block splitting with RLE1 encoding decodes back to its input: decoding each
block with the specification's `decodeRle1` and concatenating the results gives the input. -/
theorem split_decode (level : Nat) (input : ByteArray) (oneShot : Bool) :
    ((split level input oneShot).toList.map fun b => decodeRle1 b.data.toList).flatten =
      input.toList := by
  simp only [toList_eq]
  exact (split_spec level input oneShot).1

/-- No block of `split` ends right after four equal bytes. -/
theorem not_truncated_of_mem_split (level : Nat) (input : ByteArray) (oneShot : Bool)
    (b : Block) (hb : b ∈ split level input oneShot) : ¬ Truncated b.data.toList := by
  rw [toList_eq]
  exact (split_spec level input oneShot).2 b (by simpa using hb)

end Bzip2.Proofs.Rle.Split
