import fn.BZ2_compressBlock.StateInv
import Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

/-!
# The Oracle's steps keep the state's invariant

`Inv` (`fn/BZ2_compressBlock/StateInv.lean`) is what the callees of `handle_compress` ask of the
Oracle's state. This file shows that the steps of the Oracle's `handleCompress` keep it:
`copyInput` (`fill_inv`), `flushRL` (`Inv.flush`), `prepareNewBlock` (`Inv.prepare`) and handing out
bytes (`Inv.handOut`). `closeBlock`'s is `Leaves.inv` (`fn/BZ2_compressBlock/After.lean`).
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax addPairToBlock addCharToBlock)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Inv PairRoom pairRoom_addChar)
open Bzip2.Proofs.Rle
open Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput (stopOf copyBody copyInput_eq)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Inv (mode_beq mode_bne)

theorem nblockMax_pos {s : State} (h : Inv s) : 0 < nblockMax s.level := by
  have := h.level
  unfold nblockMax
  omega

/-- Nothing has been handed out of the block that is being filled. -/
theorem Inv.pos_zero {s : State} (h : Inv s) (hi : s.outputting = false) : s.stateOutPos = 0 := by
  have := h.pos
  rw [h.input hi] at this
  simpa using this

/-- One byte of input (`ADD_CHAR_TO_BLOCK`, `bzlib.c:260-284`). -/
theorem Inv.addChar {s : State} (h : Inv s) (b : UInt8)
    (hf : s.rl.block.size < nblockMax s.level) : Inv { s with rl := addCharToBlock s.rl b } := by
  unfold addCharToBlock
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    have hl := h.len
    exact { h with
      run := by simp [hc.1]
      len := by show s.rl.len + 1 ≤ 255; omega }
  · have key : Inv { s with rl := addPairToBlock s.rl } := by
      cases hc : s.rl.ch with
      | none => rw [Split.addPairToBlock_none _ hc]; exact h
      | some c => exact h.addPair hc (Or.inl hf)
    exact { key with
      run := by simp
      len := by show 1 ≤ 255; omega }

/-- A byte taken only adds to the block. -/
theorem prefix_addChar (r : Bzip2.Oracle.Compress.Blocks.State) (b : UInt8) :
    r.block.data.toList <+: (addCharToBlock r b).block.data.toList := by
  unfold addCharToBlock
  split
  · exact List.prefix_rfl
  · show _ <+: (addPairToBlock r).block.data.toList
    cases hc : r.ch with
    | none => rw [Split.addPairToBlock_none _ hc]
    | some c => rw [Split.addPairToBlock_block _ _ hc]; exact List.prefix_append _ _

/-- The loop of `copyInput` keeps whatever a byte taken into a block that is not full keeps, and
stops at `stop` or at a full block. -/
theorem fill_loop (s : State) (input : ByteArray) (pos : Nat) (Q : State → Nat → Prop)
    (hQ : ∀ t i, Q t i → i < stopOf s input pos → t.rl.block.size < nblockMax s.level →
      Q { t with rl := addCharToBlock t.rl input[i]! } (i + 1)) :
    ∀ d (t : State) (i : Nat), stopOf s input pos - i = d → Q t i →
      Q (forIn (m := Id) Lean.Loop.mk (t, i) (copyBody s input pos)).1
          (forIn (m := Id) Lean.Loop.mk (t, i) (copyBody s input pos)).2 ∧
        (stopOf s input pos ≤ (forIn (m := Id) Lean.Loop.mk (t, i) (copyBody s input pos)).2 ∨
          nblockMax s.level ≤
            (forIn (m := Id) Lean.Loop.mk (t, i) (copyBody s input pos)).1.rl.block.size) := by
  intro d
  induction d with
  | zero =>
    intro t i hd hq
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold, copyBody, ite_eq_right (by simp; omega)]
    exact ⟨hq, Or.inl (by dsimp only; omega)⟩
  | succ d ih =>
    intro t i hd hq
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold, copyBody]
    by_cases hf : t.rl.block.size < nblockMax s.level
    · rw [ite_eq_left (by simp [hf]; omega)]
      exact ih _ _ (by omega) (hQ t i hq (by omega) hf)
    · rw [ite_eq_right (by simp [hf])]
      exact ⟨hq, Or.inr (by dsimp only; omega)⟩

/-- What `copyInput` does to a state: it changes the run-length state and `availInExpect` only, and
stops at a full block, at the end of the input, or when the input promised is used up. -/
structure Filled (s : State) (input : ByteArray) (pos n : Nat) (t : State) : Prop where
  shape : ∃ rl a, t = { s with rl := rl, availInExpect := a }
  used : pos + n ≤ input.size
  none : n = 0 → t = s
  grown : s.rl.block.data.toList <+: t.rl.block.data.toList
  stop : nblockMax s.level ≤ t.rl.block.size ∨ pos + n = input.size ∨
    (s.mode ≠ .running ∧ t.availInExpect = 0)

/-- `fill_loop` for `copyInput` itself, which then lowers `availInExpect`. -/
theorem fill_ind (s : State) {input : ByteArray} {pos : Nat} (hp : pos ≤ input.size)
    (Q : State → Nat → Prop) (hs : Q s pos)
    (hQ : ∀ t i, Q t i → t.rl.block.size < nblockMax s.level →
      Q { t with rl := addCharToBlock t.rl input[i]! } (i + 1)) :
    ∃ rl i a, Q { s with rl := rl } i ∧ pos ≤ i ∧ i ≤ input.size ∧ a ≤ s.availInExpect ∧
      (i = pos → a = s.availInExpect) ∧
      s.copyInput input pos = (i - pos, { s with rl := rl, availInExpect := a }) ∧
      (nblockMax s.level ≤ rl.block.size ∨ i = input.size ∨ (s.mode ≠ .running ∧ a = 0)) := by
  have hstop : stopOf s input pos ≤ input.size := by
    unfold stopOf; split <;> omega
  have hpos : pos ≤ stopOf s input pos := by
    unfold stopOf; split <;> omega
  obtain ⟨⟨⟨rl, hrl⟩, h1, h2, h3⟩, h6⟩ := fill_loop s input pos
    (fun t i => (∃ rl, t = { s with rl := rl }) ∧ pos ≤ i ∧ i ≤ stopOf s input pos ∧ Q t i)
    (by
      rintro t i ⟨⟨rl, rfl⟩, h1, h2, h3⟩ hi hf
      exact ⟨⟨_, rfl⟩, by omega, by omega, hQ _ _ h3 hf⟩)
    _ s pos rfl ⟨⟨s.rl, rfl⟩, le_rfl, hpos, hs⟩
  rw [copyInput_eq]
  revert h6; revert h3; revert h2; revert h1; revert hrl
  generalize (forIn (m := Id) Lean.Loop.mk (s, pos) (copyBody s input pos)) = r
  obtain ⟨t, i⟩ := r
  dsimp only
  rintro rfl h1 h2 h3 h6
  by_cases hm : s.mode = .running
  · rw [ite_eq_right (by simp [hm, mode_bne])]
    refine ⟨rl, i, s.availInExpect, h3, h1, by omega, le_rfl, fun _ => rfl, rfl, ?_⟩
    rcases h6 with h6 | h6
    · right; left
      have : stopOf s input pos = input.size := by simp [stopOf, hm, mode_beq]
      omega
    · exact Or.inl h6
  · rw [ite_eq_left (by simp [hm, mode_bne])]
    refine ⟨rl, i, _, h3, h1, by omega, Nat.sub_le _ _, fun e => by rw [e]; simp, rfl, ?_⟩
    rcases h6 with h6 | h6
    · right
      have : stopOf s input pos = min input.size (pos + s.availInExpect) := by
        simp [stopOf, hm, mode_beq]
      by_cases hx : i = input.size
      · exact Or.inl hx
      · right; exact ⟨hm, by omega⟩
    · exact Or.inl h6

theorem fill_core (s : State) {input : ByteArray} {pos : Nat} (hp : pos ≤ input.size) :
    Filled s input pos (s.copyInput input pos).1 (s.copyInput input pos).2 := by
  obtain ⟨rl, i, a, ⟨h1, h2⟩, h3, h4, -, h5, e, h6⟩ := fill_ind s hp
    (fun t i => (i = pos → t = s) ∧ pos ≤ i ∧ s.rl.block.data.toList <+: t.rl.block.data.toList)
    ⟨fun _ => rfl, le_rfl, List.prefix_rfl⟩
    (fun t i h _ => ⟨fun e => by have := h.2.1; omega, by have := h.2.1; omega,
      h.2.2.trans (prefix_addChar _ _)⟩)
  rw [e]
  refine ⟨⟨rl, a, rfl⟩, by dsimp only; omega, fun hn => ?_, h2.2, ?_⟩
  · have hi : i = pos := by dsimp only at hn; omega
    rw [h5 hi]
    exact h1 hi
  · dsimp only
    rcases h6 with h | h | h
    · exact Or.inl h
    · right; left; omega
    · exact Or.inr (Or.inr h)

/-- `copyInput` keeps the invariant, and leaves room for the pending run. -/
theorem fill_inv {s : State} (h : Inv s) {input : ByteArray} {pos : Nat} (hp : pos ≤ input.size)
    (hf : s.rl.block.size < nblockMax s.level) :
    Inv (s.copyInput input pos).2 ∧
      PairRoom (nblockMax s.level) (s.copyInput input pos).2.rl := by
  obtain ⟨rl, i, a, ⟨h1, h2, h3⟩, -, -, h4, -, e, -⟩ := fill_ind s hp
    (fun t _ => Inv t ∧ PairRoom (nblockMax s.level) t.rl ∧ t.level = s.level)
    ⟨h, Or.inl hf, rfl⟩
    (fun t i k hf' => ⟨Inv.addChar k.1 _ (by rw [k.2.2]; exact hf'),
      pairRoom_addChar _ _ hf', k.2.2⟩)
  rw [e]
  have := h.expect
  exact ⟨{ h1 with expect := by dsimp only; omega }, h2⟩

/-- `flush_RL` (`bzlib.c:252-256`). -/
theorem Inv.flush {s : State} (h : Inv s) (hs : PairRoom (nblockMax s.level) s.rl) :
    Inv s.flushRL := by
  have key : Inv { s with rl := addPairToBlock s.rl } := by
    cases hc : s.rl.ch with
    | none => rw [Split.addPairToBlock_none _ hc]; exact h
    | some c => exact h.addPair hc hs
  exact { key with
    run := by simp [State.flushRL]
    len := by show 0 ≤ 255; omega }

theorem flushRL_rlEmpty (s : State) : s.flushRL.rlEmpty = true := rfl

/-- `prepare_new_block` and the change of `s->state` after it (`bzlib.c:375-376`). -/
theorem Inv.prepare {s : State} (h : Inv s) (hn : s.blockNo + 1 < 2 ^ 31) :
    Inv s.prepareNewBlock where
  level := h.level
  factor := h.factor
  number := ⟨by show 1 ≤ s.blockNo + 1; omega, hn⟩
  expect := h.expect
  size := Nat.zero_le _
  run := h.run
  len := h.len
  flags := by simp [State.prepareNewBlock, Bzip2.Oracle.Compress.Blocks.State.next]
  used := fun x => by
    have hx := x.toNat_lt
    simp [State.prepareNewBlock, Bzip2.Oracle.Compress.Blocks.State.next,
      getElem!_pos, hx]
  wf := h.wf
  pending := h.pending
  first := fun _ h1 => by
    have : s.blockNo + 1 = 1 := h1
    have := h.number
    omega
  pos := Nat.zero_le _
  input := fun _ => rfl

/-- Bytes handed out (`copy_output_until_stop`, `bzlib.c:334-356`). -/
theorem Inv.handOut {s : State} (h : Inv s) (ho : s.outputting = true) {n : Nat}
    (hn : n ≤ s.zbits.size - s.stateOutPos) :
    Inv { s with stateOutPos := s.stateOutPos + n } :=
  { h with
    pos := by have := h.pos; show s.stateOutPos + n ≤ s.zbits.size; omega
    first := fun hi => absurd (hi.symm.trans ho) (by decide)
    input := fun hi => absurd (hi.symm.trans ho) (by decide) }

end Bzip2.Bridge.Fn.handle_compress
