import Bzip2.Proofs.Rle.Split

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: blocks closed as soon as they are full

`Blocks.split` closes a full block before the next byte (`bzlib.c:298`), and, with
`oneShot = false`, a block that is full after the last byte at the end (`bzlib.c:390-393`). The
resumable compressor under `BZ_RUN` closes a block as soon as `copy_input_until_stop` stops on it
full (`bzlib.c:390-393`), so after each byte no full block is open. `estep` is that eager loop
pass: add the byte (`ADD_CHAR_TO_BLOCK`, `bzlib.c:260-284`), then close the block if it is full;
`efold` folds it over the bytes. It is the lazy loop of `split` followed by its closing of a full
last block (`efold_eq`), so `split` is `efold` and then `flushLast` (`split_efold`).

`foldl_estep_run` is the fold over bytes all added to a block that is not full until the last of
them (as `copy_input_until_stop` adds them, `bzlib.c:296-307`), and `efold_pending` says that a
run is pending after any byte (`state_in_ch < 256`, `state_in_len ≥ 1`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Eager

open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks Bzip2.Proofs.Rle.Split

/-- One pass of the eager loop: add the byte, then close the block if it is full. -/
def estep (max : Nat) (acc : Array Block × State) (b : UInt8) : Array Block × State :=
  if (addCharToBlock acc.2 b).block.size ≥ max then
    (acc.1.push (addCharToBlock acc.2 b).toBlock, (addCharToBlock acc.2 b).next)
  else (acc.1, addCharToBlock acc.2 b)

/-- The eager loop over the bytes `l`: the blocks closed, and the block being filled with the run
pending. -/
def efold (max : Nat) (l : List UInt8) : Array Block × State := l.foldl (estep max) (#[], {})

/-- A lazy pass then the closing of a full block is the closing then an eager pass. -/
theorem estep_closeLast (max : Nat) (acc : Array Block × State) (b : UInt8) :
    estep max (closeLast false max acc) b = closeLast false max (step max acc b) := by
  unfold estep closeLast step
  by_cases h : acc.2.block.size ≥ max
  · by_cases h' : (addCharToBlock acc.2.next b).block.size ≥ max
    · simp [h, h']
    · simp [h, h']
  · by_cases h' : (addCharToBlock acc.2 b).block.size ≥ max
    · simp [h, h']
    · simp [h, h']

/-- The eager loop is the lazy loop of `split` and then the closing of a full last block. -/
theorem efold_eq (max : Nat) (hmax : 0 < max) (l : List UInt8) :
    efold max l = closeLast false max (l.foldl (step max) (#[], {})) := by
  have key : ∀ (l : List UInt8) (acc : Array Block × State),
      l.foldl (estep max) (closeLast false max acc) =
        closeLast false max (l.foldl (step max) acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons b l ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, estep_closeLast, ih]
  have h0 : closeLast false max ((#[], {}) : Array Block × State) = (#[], {}) := by
    unfold closeLast
    simp
    omega
  rw [← key, h0]
  rfl

/-- `split` (with `oneShot = false`) is the eager loop, then `flush_RL` and the closing of the
last block if it is not empty. -/
theorem split_efold (level : Nat) (hl : 1 ≤ level) (input : ByteArray) :
    split level input = flushLast (efold (nblockMax level) input.data.toList) := by
  rw [split_eq, efold_eq _ (by unfold nblockMax; omega)]

/-- The blocks of `flushLast`: the closed ones, then the last one if it is not empty. -/
theorem flushLast_toList (acc : Array Block × State) :
    (flushLast acc).toList = acc.1.toList ++
      (if (addPairToBlock acc.2).block.size > 0 then [(addPairToBlock acc.2).toBlock]
        else []) := by
  unfold flushLast
  split <;> simp

/-- A closed block of the eager loop is a block of the split. -/
theorem mem_split_of_mem_efold (level : Nat) (hl : 1 ≤ level) (input : ByteArray)
    (b : Block) (hb : b ∈ (efold (nblockMax level) input.data.toList).1) :
    b ∈ split level input := by
  rw [split_efold level hl, ← Array.mem_toList_iff, flushLast_toList]
  exact List.mem_append_left _ (Array.mem_toList_iff.2 hb)

/-- Bytes added to a block that is not full until the last of them: the blocks are those before
and, if the block is full after the last byte, that block. -/
theorem foldl_estep_run (max : Nat) : ∀ (cs : List UInt8) (B : Array Block) (r : State),
    r.block.size < max →
    (∀ k < cs.length, ((cs.take k).foldl addCharToBlock r).block.size < max) →
    cs.foldl (estep max) (B, r) =
      if (cs.foldl addCharToBlock r).block.size ≥ max then
        (B.push (cs.foldl addCharToBlock r).toBlock, (cs.foldl addCharToBlock r).next)
      else (B, cs.foldl addCharToBlock r)
  | [], B, r, hr, _ => by
    have h : ¬ ([].foldl addCharToBlock r).block.size ≥ max := by
      simp only [List.foldl_nil]
      omega
    exact (ite_eq_right_of_eq_false _ _ (eq_false h)).symm
  | c :: cs, B, r, _, hk => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hc : (addCharToBlock r c).block.size ≥ max
    · have hnil : cs = [] := by
        cases cs with
        | nil => rfl
        | cons d cs =>
          have := hk 1 (by simp)
          simp at this
          omega
      subst hnil
      simp [estep, hc]
    · have he : estep max (B, r) c = (B, addCharToBlock r c) := by
        simp [estep, hc]
      rw [he]
      apply foldl_estep_run max cs B (addCharToBlock r c) (by omega)
      intro k hk'
      have := hk (k + 1) (by simp; omega)
      simpa using this

/-- After a byte a run is pending: `ADD_CHAR_TO_BLOCK` leaves `state_in_ch` at that byte and
`state_in_len` at least 1 (`bzlib.c:260-284`). -/
theorem addCharToBlock_pending (r : State) (b : UInt8) :
    (addCharToBlock r b).ch = some b ∧ (addCharToBlock r b).len ≠ 0 := by
  unfold addCharToBlock
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    exact ⟨h.1, Nat.succ_ne_zero _⟩
  · exact ⟨rfl, Nat.one_ne_zero⟩

/-- After a byte of the eager loop a run is pending. -/
theorem estep_pending (max : Nat) (acc : Array Block × State) (b : UInt8) :
    (estep max acc b).2.ch.isSome ∧ (estep max acc b).2.len ≠ 0 := by
  obtain ⟨h1, h2⟩ := addCharToBlock_pending acc.2 b
  unfold estep
  split <;> simp [State.next, h1, h2]

/-- After at least one byte, the eager loop has a run pending. -/
theorem efold_pending (max : Nat) (l : List UInt8) (hl : l ≠ []) :
    (efold max l).2.ch.isSome ∧ (efold max l).2.len ≠ 0 := by
  obtain ⟨l', b, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left hl
  unfold efold
  rw [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact estep_pending max _ b

/-- No byte, no block. -/
theorem efold_nil (max : Nat) : efold max [] = (#[], {}) := rfl

/-- The eager loop over more bytes goes on from where it was. -/
theorem efold_append (max : Nat) (l l' : List UInt8) :
    efold max (l ++ l') = l'.foldl (estep max) (efold max l) := by
  unfold efold
  rw [List.foldl_append]

/-- A closed block makes the input not empty. -/
theorem ne_nil_of_efold (max : Nat) (l : List UInt8) (h : (efold max l).1.toList ≠ []) :
    l ≠ [] := by
  rintro rfl
  exact h rfl

end Bzip2.Proofs.StreamInvariance.RunChunks.Eager
