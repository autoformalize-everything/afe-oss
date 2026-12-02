import Bzip2.Proofs.StreamInvariance.Roundtrip.Ops
import Bzip2.Proofs.Rle.MtfEncode

/-!
# Stream invariance, roundtrip: taking input into the block

`State.copyInput` is `copy_input_until_stop` (`bzlib.c:289-329`): it adds the bytes of the call's
input from `pos` on to the block with `ADD_CHAR_TO_BLOCK` (`bzlib.c:260-284`) while the block is
not full and the input (in the modes that are not running, `avail_in_expect`) allows.
`copyInput_spec` proves that it keeps the invariant, the input consumed growing by the bytes it
takes, and that it stops only at the end of the input or at a full block. The `while` loop is
unfolded one pass at a time (`Rle.MtfEncode.loop_unfold`) by induction on the bytes left
(`copy_loop`).
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Split
  Bzip2.Proofs.Rle.SplitFacts Bzip2.Proofs.StreamInvariance.Roundtrip.Inv

/-- The bytes of `input` from `pos` on, `n` of them, then the next one. -/
theorem take_succ_byte (input : ByteArray) (pos i : Nat) (h1 : pos ≤ i) (h2 : i < input.size) :
    (input.data.toList.drop pos).take (i + 1 - pos) =
      (input.data.toList.drop pos).take (i - pos) ++ [input[i]!] := by
  rw [show i + 1 - pos = (i - pos) + 1 by omega, List.take_add_one]
  congr 1
  rw [List.getElem?_drop, show pos + (i - pos) = i by omega]
  rw [getElem!_pos input i h2]
  simp [ByteArray.getElem_eq_getElem_data]

/-- `ADD_CHAR_TO_BLOCK` on a block that is not full keeps the run-length invariant, the input
growing by the byte. -/
theorem rInv_add (lv : Nat) (bs : List Blocks.Block) (r : Blocks.State) (P : List UInt8)
    (b : UInt8) (h : RInv lv bs r P) (hlt : r.block.size < Blocks.nblockMax lv) :
    RInv lv bs (Blocks.addCharToBlock r b) (P ++ [b]) := by
  refine ⟨inv_add _ _ _ b h.1, facts_add _ _ _ P b h.1 h.2.1 hlt, fun _ => ?_⟩
  unfold Blocks.addCharToBlock
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hc.1]
  · simp

/-- The loop of `copy_input_until_stop`, from the byte `i` on, `stop` the end: it ends at `stop` or
at a full block, having added the bytes before to the block, and keeps the run-length
invariant. -/
theorem copy_loop (lv : Nat) (input : ByteArray) (bs : List Blocks.Block) (P0 : List UInt8)
    (pos stop : Nat) (hstop : stop ≤ input.size)
    (F : Unit → State × Nat → Id (ForInStep (State × Nat)))
    (hF : ∀ t i, F () (t, i) =
      if (decide (i < stop) && decide (t.rl.block.size < Blocks.nblockMax lv)) = true then
        .yield ({ t with rl := Blocks.addCharToBlock t.rl input[i]! }, i + 1)
      else .done (t, i)) :
    ∀ d (t : State) (i : Nat), stop - i = d → pos ≤ i → i ≤ stop →
      RInv lv bs t.rl (P0 ++ (input.data.toList.drop pos).take (i - pos)) →
      (∃ rl, (forIn Lean.Loop.mk (t, i) F).1 = { t with rl := rl }) ∧
      i ≤ (forIn Lean.Loop.mk (t, i) F).2 ∧ (forIn Lean.Loop.mk (t, i) F).2 ≤ stop ∧
      RInv lv bs (forIn Lean.Loop.mk (t, i) F).1.rl
        (P0 ++ (input.data.toList.drop pos).take ((forIn Lean.Loop.mk (t, i) F).2 - pos)) ∧
      ((forIn Lean.Loop.mk (t, i) F).2 = stop ∨
        Blocks.nblockMax lv ≤ (forIn Lean.Loop.mk (t, i) F).1.rl.block.size) ∧
      ((forIn Lean.Loop.mk (t, i) F).2 = i → (forIn Lean.Loop.mk (t, i) F).1 = t) := by
  intro d
  induction d with
  | zero =>
    intro t i hd hpi his hr
    have hi : i = stop := by omega
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold, hF, ite_eq_right (by simp [hi])]
    dsimp only
    exact ⟨⟨t.rl, rfl⟩, Nat.le_refl _, his, hr, Or.inl hi, fun _ => rfl⟩
  | succ d ih =>
    intro t i hd hpi his hr
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold, hF]
    by_cases hfull : t.rl.block.size < Blocks.nblockMax lv
    · rw [ite_eq_left (by simp [hfull]; omega)]
      dsimp only
      have hr' : RInv lv bs (Blocks.addCharToBlock t.rl input[i]!)
          (P0 ++ (input.data.toList.drop pos).take (i + 1 - pos)) := by
        rw [take_succ_byte input pos i hpi (by omega), ← List.append_assoc]
        exact rInv_add lv bs t.rl _ _ hr hfull
      obtain ⟨⟨rl, hrl⟩, h1, h2, h3, h4, -⟩ :=
        ih { t with rl := Blocks.addCharToBlock t.rl input[i]! } (i + 1) (by omega) (by omega)
          (by omega) hr'
      refine ⟨⟨rl, by rw [hrl]⟩, by omega, h2, h3, h4, fun h => by omega⟩
    · rw [ite_eq_right (by simp [hfull])]
      dsimp only
      exact ⟨⟨t.rl, rfl⟩, Nat.le_refl _, his, hr, Or.inr (by omega), fun _ => rfl⟩

/-- Where `copy_input_until_stop` stops at the latest (`bzlib.c:297-327`): the end of the input,
and in the modes that are not running the end of what `avail_in_expect` allows. -/
def stopOf (s : State) (input : ByteArray) (pos : Nat) : Nat :=
  if (s.mode == .running) = true then input.size else min input.size (pos + s.availInExpect)

/-- One pass of the loop of `copy_input_until_stop`. -/
def copyBody (s : State) (input : ByteArray) (pos : Nat) (_ : Unit) (x : State × Nat) :
    Id (ForInStep (State × Nat)) :=
  if (decide (x.2 < stopOf s input pos) &&
      decide (x.1.rl.block.size < Blocks.nblockMax s.level)) = true then
    .yield ({ x.1 with rl := Blocks.addCharToBlock x.1.rl input[x.2]! }, x.2 + 1)
  else .done x

/-- `copyInput` is its loop, then the update of `avail_in_expect`. -/
theorem copyInput_eq (s : State) (input : ByteArray) (pos : Nat) :
    s.copyInput input pos =
      if ((forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).1.mode != .running) = true then
        ((forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).2 - pos,
          { (forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).1 with
            availInExpect := (forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).1.availInExpect -
              ((forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).2 - pos) })
      else
        ((forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).2 - pos,
          (forIn Lean.Loop.mk (s, pos) (copyBody s input pos)).1) := by
  unfold State.copyInput
  rfl

/-- Changing the block being filled (while input is taken) and `avail_in_expect` keeps the
invariant when the run-length invariant holds for the new block. -/
theorem sInv_setRl {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = false) (rl : Blocks.State)
    (P' : List UInt8) (hr : RInv lv bs rl P') (n : Nat) :
    SInv wf lv { s with rl := rl, availInExpect := n } bs P' O false :=
  { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor
    rle := by simp only [cur, hout]; exact hr
    drained := h.drained, outPos := h.outPos, blockNo := h.blockNo, first := h.first
    crc := h.crc
    flushing := fun h' => absurd h' (by simp [hout])
    idle := h.idle
    bitsLive := fun hf => by
      have hh : hdr lv { s with rl := rl, availInExpect := n } = hdr lv s := rfl
      rw [hh]
      exact h.bitsLive hf
    bitsFin := fun h' => by simp at h' }

/-- `copy_input_until_stop` while input is taken, from the byte `pos` of the call's input, with
`avail_in_expect` (in the modes that are not running) the bytes left: it takes `k` bytes, which
the input consumed gains, and keeps the invariant; it stops at the end of the input or at a full
block; taking nothing, it changes no block. -/
theorem copyInput_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = false) (input : ByteArray)
    (pos : Nat) (hpos : pos ≤ input.size)
    (haie : s.mode ≠ .running → s.availInExpect = input.size - pos) :
    ∃ rl, (s.copyInput input pos).2 =
        { s with rl := rl, availInExpect := if (s.mode != .running) = true then
            s.availInExpect - (s.copyInput input pos).1 else s.availInExpect } ∧
      pos + (s.copyInput input pos).1 ≤ input.size ∧
      RInv lv bs rl (P ++ (input.data.toList.drop pos).take (s.copyInput input pos).1) ∧
      (pos + (s.copyInput input pos).1 = input.size ∨ Blocks.nblockMax lv ≤ rl.block.size) ∧
      ((s.copyInput input pos).1 = 0 → rl = s.rl) := by
  have hstop : stopOf s input pos = input.size := by
    unfold stopOf
    split
    · rfl
    · rename_i hm
      have : s.mode ≠ .running := fun h' => hm (by rw [h']; rfl)
      rw [haie this]
      omega
  have hcur : cur s = s.rl := by simp [cur, hout]
  have hr0 : RInv lv bs s.rl (P ++ (input.data.toList.drop pos).take (pos - pos)) := by
    rw [Nat.sub_self, List.take_zero, List.append_nil, ← hcur]
    exact h.rle
  have hF : ∀ t i, copyBody s input pos () (t, i) =
      if (decide (i < input.size) && decide (t.rl.block.size < Blocks.nblockMax lv)) = true then
        .yield ({ t with rl := Blocks.addCharToBlock t.rl input[i]! }, i + 1)
      else .done (t, i) := by
    intro t i
    rw [copyBody, hstop, h.level]
  obtain ⟨⟨rl, hrl⟩, h1, h2, h3, h4, h5⟩ :=
    copy_loop lv input bs P pos input.size (Nat.le_refl _) (copyBody s input pos) hF _ s pos rfl
      (Nat.le_refl _) hpos hr0
  rw [copyInput_eq]
  generalize forIn Lean.Loop.mk (s, pos) (copyBody s input pos) = r at h1 h2 h3 h4 h5 hrl
  obtain ⟨t, i⟩ := r
  dsimp only at h1 h2 h3 h4 h5 hrl ⊢
  subst hrl
  have h2' : i ≤ input.size := h2
  have h4' : i = input.size ∨ Blocks.nblockMax lv ≤ rl.block.size := h4
  have h5' : i = pos → rl = s.rl := fun hi => by
    have := h5 hi
    rw [← this]
  clear h2 h4 h5
  split
  · exact ⟨rl, rfl, by omega, h3, by omega, fun h0 => h5' (by omega)⟩
  · rename_i hm
    refine ⟨rl, ?_, by omega, h3, by omega, fun h0 => h5' (by omega)⟩
    simp only

end Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput
