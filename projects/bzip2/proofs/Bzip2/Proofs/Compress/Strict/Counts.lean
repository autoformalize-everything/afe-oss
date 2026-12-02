import Bzip2.Spec.Format
import Bzip2.Proofs.Rle.Split

/-!
# The RLE1 counts of the oracle's blocks are at most 251

The strict reader (`Quirks.strict`: the field `allowLongRuns` is `false`) rejects a block with an
RLE1 count byte above 251, a run of more than 255 bytes (`Bzip2.Spec.Format.readBlock`;
`countBytes` finds the bytes that `Rle1.decStep` takes as counts, those that follow four equal
bytes). The writer never writes one. `ADD_CHAR_TO_BLOCK` extends the pending run only with the
same byte and while it has fewer than 255 bytes, and otherwise writes it and starts another
(`bzlib.c:275-283`), so `state_in_len` is at most 255. `add_pair_to_block` (`bzlib.c:216-247`)
writes a run of 1 to 3 bytes as it is, and a longer one as four copies and the count byte
`state_in_len - 4` (`bzlib.c:237-243`), at most 251.

This module proves that every block of `Blocks.split` has only such counts
(`countsOk_of_mem_split`). `CountsOk xs` says that the count bytes of `xs` are at most 251, with
the count bytes of `Spec.Format.countBytes` found from the decoder's empty state, where the
reader starts a block.

The proof extends the invariant of `Bzip2.Proofs.Rle.Split` (`Split.Inv`: the decoder, after the
bytes of the block being filled, may take the pending run, which has 1 to 255 bytes, `Split.RunOk`)
with `LoopOk`: the closed blocks and the block being filled have `CountsOk` bytes. The count bytes
of a concatenation are those of its parts (`countBytes_append`), and a run that the decoder may
take starts a run of its own (`Runs.Compat`), so what `add_pair_to_block` writes for a run of `n`
bytes, `Rle1.pair`, has a count byte only for `n ≥ 4`, namely `n - 4` (`countBytes_pair`).

Edge cases. A run of 255 bytes is the longest and has the count 251; a run of 4 has the count 0.
A block is closed only between runs, and the run that is pending then is written to the next
block (`bzlib.c:390-393` do not flush it, `Split.inv_close`), so each block starts from the
decoder's empty state, as the reader does. The statement holds at every level, also 0, which the
library rejects (`bzlib.c:159-161`), and for both ways of driving the library (`oneShot`).
-/

namespace Bzip2.Proofs.Compress.Strict.Counts

open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks Bzip2.Spec.Rle1 Bzip2.Spec.Format
  Bzip2.Proofs.Rle.Runs Bzip2.Proofs.Rle.Split

/-- The RLE1 count bytes of the block bytes `xs` are at most 251: the strict reader's check, the
bytes `countBytes` finds from the decoder's empty state. -/
def CountsOk (xs : List UInt8) : Prop := ∀ x ∈ countBytes {} xs, x.toNat ≤ 251

/-- `CountsOk` is the check of `readBlock` without `allowLongRuns`:
`(countBytes {} xs).all (·.toNat ≤ 251)`. -/
theorem all_countBytes_of_countsOk {xs : List UInt8} (h : CountsOk xs) :
    (countBytes {} xs).all (·.toNat ≤ 251) = true := by
  rw [List.all_eq_true]
  intro x hx
  exact decide_eq_true (h x hx)

/-! ### The count bytes of a concatenation -/

/-- The count bytes of a concatenation are those of the first part, then those of the second part
from the decoder state the first leaves. -/
theorem countBytes_append (xs ys : List UInt8) :
    ∀ s, countBytes s (xs ++ ys) = countBytes s xs ++ countBytes (xs.foldl decStep s) ys := by
  induction xs with
  | nil => intro s; simp [countBytes]
  | cons x xs ih =>
    intro s
    simp only [List.cons_append, countBytes, List.foldl_cons]
    split <;> simp [ih]

/-- Which bytes are counts depends on the open run only, not on the output. -/
theorem countBytes_congr (xs : List UInt8) :
    ∀ s t, s.run = t.run → countBytes s xs = countBytes t xs := by
  induction xs with
  | nil => intro s t _; simp [countBytes]
  | cons x xs ih =>
    intro s t h
    simp only [countBytes, h]
    have hrun : (decStep s x).run = (decStep t x).run := by
      rw [decStep_run, decStep_run t x, h]
    split
    · rw [ih _ _ hrun]
    · rw [ih _ _ hrun]

/-- The count bytes of what `add_pair_to_block` writes for a run of `n` copies of `c`
(`Rle1.pair`), when the decoder may take it (`Compat`): none for a run of 1 to 3, and the byte
`n - 4` for a longer one (`bzlib.c:237-243`). -/
theorem countBytes_pair (s : DecState) (c : UInt8) (n : Nat) (hr : Compat s.run c)
    (hn1 : 1 ≤ n) (hn : n ≤ 255) :
    countBytes s (pair c n) = if n < 4 then [] else [UInt8.ofNat (n - 4)] := by
  -- the first byte starts a run of one, whatever the run was
  have hnot4 : ∀ c' : UInt8, s.run ≠ some (c', 4) := by
    intro c' h
    rcases hrun : s.run with _ | ⟨c'', m⟩
    · rw [hrun] at h; exact absurd h (by simp)
    · rw [hrun] at hr
      obtain ⟨hm, -⟩ := hr
      rw [hrun] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
  have hfirst : (decStep s c).run = some (c, 1) := by
    obtain ⟨out, run⟩ := s
    rcases run with _ | ⟨c', m⟩
    · simp [decStep]
    · obtain ⟨hm, hc'⟩ := hr
      rw [decStep_some out c' c m (by omega)]
      simp [Ne.symm hc']
  have h1 : ∀ rest : List UInt8, countBytes s (c :: rest) = countBytes (decStep s c) rest := by
    intro rest
    simp only [countBytes]
  have h2 : ∀ rest : List UInt8, countBytes s (c :: rest) =
      countBytes { run := some (c, 1) } rest := by
    intro rest
    rw [h1, countBytes_congr rest _ { run := some (c, 1) } hfirst]
  unfold pair
  split
  · rename_i h4
    obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    · simp [h2, countBytes]
    · simp [List.replicate_succ, h2, countBytes]
    · simp [List.replicate_succ, h2, countBytes, decStep]
  · simp [List.replicate_succ, h2, countBytes, decStep]

/-! ### The loop of `Blocks.split` -/

/-- The closed blocks and the block being filled have at most 251 as their RLE1 counts. -/
def LoopOk (acc : Array Block × State) : Prop :=
  (∀ b ∈ acc.1.toList, CountsOk b.data.data.toList) ∧ CountsOk acc.2.block.data.toList

/-- `add_pair_to_block` writes the run, and its count byte, if any, is at most 251: the run has at
most 255 bytes. -/
theorem countsOk_addPairToBlock (s : State) (hrun : RunOk s) (h : CountsOk s.block.data.toList) :
    CountsOk (addPairToBlock s).block.data.toList := by
  cases hch : s.ch with
  | none => rw [addPairToBlock_none s hch]; exact h
  | some c =>
    have hrun' := hrun
    unfold RunOk at hrun'
    rw [hch] at hrun'
    obtain ⟨hcomp, h1, h255⟩ := hrun'
    rw [addPairToBlock_block s c hch]
    intro x hx
    unfold decState at hcomp
    rw [countBytes_append, countBytes_pair _ c s.len hcomp h1 h255] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · split at hx
      · simp at hx
      · rw [List.mem_singleton] at hx
        subst hx
        rw [UInt8.toNat_ofNat_of_lt' (by change s.len - 4 < 256; omega)]
        omega

/-- `ADD_CHAR_TO_BLOCK` keeps the counts of the block being filled at most 251. -/
theorem countsOk_addCharToBlock (s : State) (b : UInt8) (hrun : RunOk s)
    (h : CountsOk s.block.data.toList) : CountsOk (addCharToBlock s b).block.data.toList := by
  unfold addCharToBlock
  split
  · exact h
  · exact countsOk_addPairToBlock s hrun h

/-- Closing the block keeps `LoopOk`: the new block is empty, and the closed one was
filled. -/
theorem loopOk_close (blocks : Array Block) (s : State) (h : LoopOk (blocks, s)) :
    LoopOk (blocks.push s.toBlock, s.next) := by
  obtain ⟨hblocks, hs⟩ := h
  refine ⟨fun b hb => ?_, fun x hx => ?_⟩
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hblocks b hb
    · exact hs
  · simp [countBytes, State.next] at hx

/-- One pass of the loop of `split` keeps `LoopOk`, given the invariant of `Rle.Split`. -/
theorem loopOk_step (max : Nat) (acc : Array Block × State) (p : List UInt8) (b : UInt8)
    (hinv : Inv acc p) (h : LoopOk acc) : LoopOk (step max acc b) := by
  unfold step
  split
  · have hc := loopOk_close acc.1 acc.2 h
    have hi := inv_close acc.1 acc.2 p hinv
    exact ⟨hc.1, countsOk_addCharToBlock _ b hi.2.2 hc.2⟩
  · exact ⟨h.1, countsOk_addCharToBlock _ b hinv.2.2 h.2⟩

/-- The loop of `split` over any bytes keeps `LoopOk`. -/
theorem loopOk_foldl (max : Nat) (l : List UInt8) :
    ∀ (acc : Array Block × State) (p : List UInt8), Inv acc p → LoopOk acc →
      LoopOk (l.foldl (step max) acc) := by
  induction l with
  | nil => intro acc p _ h; exact h
  | cons b l ih =>
    intro acc p hinv h
    exact ih _ (p ++ [b]) (inv_step max acc p b hinv) (loopOk_step max acc p b hinv h)

/-- Every block of `Blocks.split`, at any level and with either way of driving the library
(`oneShot`), has at most 251 as its RLE1 counts. -/
theorem countsOk_of_mem_split (level : Nat) (input : ByteArray) (oneShot : Bool) (b : Block)
    (hb : b ∈ split level input oneShot) : CountsOk b.data.data.toList := by
  have hloop := loopOk_foldl (nblockMax level) input.data.toList (#[], {}) []
    inv_init ⟨by simp, fun x hx => by simp [countBytes] at hx⟩
  have hinv : Inv (input.data.toList.foldl (step (nblockMax level)) (#[], {}))
      input.data.toList := by
    have h := inv_foldl (nblockMax level) input.data.toList (#[], {}) [] inv_init
    rwa [List.nil_append] at h
  rw [split_eq] at hb
  generalize hacc : closeLast oneShot (nblockMax level)
    (input.data.toList.foldl (step (nblockMax level)) (#[], {})) = acc at hb
  have hacc' : Inv acc input.data.toList ∧ LoopOk acc := by
    rw [← hacc]
    unfold closeLast
    split
    · exact ⟨inv_close _ _ _ hinv, loopOk_close _ _ hloop⟩
    · exact ⟨hinv, hloop⟩
  obtain ⟨hi, hc⟩ := hacc'
  unfold flushLast at hb
  split at hb
  · rw [← Array.mem_toList_iff, Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hc.1 b hb
    · exact countsOk_addPairToBlock acc.2 hi.2.2 hc.2
  · exact hc.1 b (Array.mem_toList_iff.2 hb)

end Bzip2.Proofs.Compress.Strict.Counts
