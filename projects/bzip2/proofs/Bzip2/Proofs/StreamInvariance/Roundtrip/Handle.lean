import Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput

/-!
# Stream invariance, roundtrip: `handle_compress`

`State.handleCompress` is `handle_compress` (`bzlib.c:360-403`): a `repeat` loop whose pass
copies the closed block out (`copy_output_until_stop`, `bzlib.c:334-356`), and once it is all out
either stops (a finish that is done, `bzlib.c:370-371`; a flush that is done, `bzlib.c:377-378`)
or makes a new block (`prepare_new_block`, `bzlib.c:375`) and takes input into it
(`copy_input_until_stop`, `bzlib.c:383`), closing it at a flush or a finish once all the input
promised is taken (`bzlib.c:384-388`) or when it is full (`bzlib.c:390-393`), else stopping at the
end of the input (`bzlib.c:395-397`).

The pass is restated as `hcBody` (with `afterOut`, `inputPhase`, `afterCopy` for its parts), which
is the loop body of `handleCompress` (`handleCompress_eq`). The loop keeps `LInv`, the invariant
`Inv.SInv` with the input consumed and the bytes reported of the call so far, and the facts of
the call's mode; `handle_spec` proves that it ends with `LInv` and `ExitOk`, which says which
state a call that is done stops in. The loop ends because each pass that goes on closes a block,
and the next closing needs input or is the closing at a flush or a finish, which leaves no run
pending (`measure`).
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Split
  Bzip2.Proofs.Rle.SplitFacts Bzip2.Proofs.StreamInvariance.Roundtrip.Inv
  Bzip2.Proofs.StreamInvariance.Roundtrip.Ops Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput

/-- The state of the loop of `handle_compress`: the compressor's state, the input bytes consumed,
the bytes copied out and whether the call made progress. -/
abbrev LS := State × Nat × ByteArray × Bool

/-- After input was taken (`bzlib.c:384-397`): close the block at a flush or a finish when all the
input promised is taken, or when it is full; else stop at the end of the input. -/
def afterCopy (input : ByteArray) (s : State) (used : Nat) (out : ByteArray) (progress : Bool) :
    Id (ForInStep LS) :=
  if (s.mode != .running && s.availInExpect == 0) = true then
    pure (.yield (s.flushRL.compressBlock (s.mode == .finishing), used, out, progress))
  else if Blocks.nblockMax s.level ≤ s.rl.block.size then
    pure (.yield (s.compressBlock false, used, out, progress))
  else if (used == input.size) = true then pure (.done (s, used, out, progress))
  else pure (.yield (s, used, out, progress))

/-- Taking input into the block (`bzlib.c:381-397`). -/
def inputPhase (input : ByteArray) (used : Nat) (s : State) (out : ByteArray) (progress : Bool) :
    Id (ForInStep LS) :=
  if (!s.outputting) = true then
    match s.copyInput input used with
    | (n, taken) =>
      if 0 < n then afterCopy input taken (used + n) out true
      else afterCopy input taken (used + n) out progress
  else pure (.yield (s, used, out, progress))

/-- After copying out (`bzlib.c:367-379`): stop if the block is not all out, or at a finish that
is done; else make a new block, and stop at a flush that is done, or take input. -/
def afterOut (input : ByteArray) (used : Nat) (s : State) (out : ByteArray) (progress : Bool) :
    Id (ForInStep LS) :=
  if s.stateOutPos < s.zbits.size then pure (.done (s, used, out, progress))
  else if (s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty) = true then
    pure (.done (s, used, out, progress))
  else if (s.prepareNewBlock.mode == .flushing && s.prepareNewBlock.availInExpect == 0 &&
      s.prepareNewBlock.rlEmpty) = true then
    pure (.done (s.prepareNewBlock, used, out, progress))
  else inputPhase input used s.prepareNewBlock out progress

/-- One pass of the loop of `handle_compress`. -/
def hcBody (input : ByteArray) (availOut : Nat) (_ : Unit) (x : LS) : Id (ForInStep LS) :=
  if x.1.outputting = true then
    if 0 < min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos) then
      afterOut input x.2.1
        { x.1 with stateOutPos :=
            x.1.stateOutPos + min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos) }
        (x.2.2.1 ++ x.1.zbits.extract x.1.stateOutPos
          (x.1.stateOutPos + min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos)))
        true
    else afterOut input x.2.1 x.1 x.2.2.1 x.2.2.2
  else inputPhase input x.2.1 x.1 x.2.2.1 x.2.2.2

/-- `handleCompress` is the loop of `hcBody`. -/
theorem handleCompress_eq (s : State) (input : ByteArray) (availOut : Nat) :
    s.handleCompress input availOut =
      ((forIn Lean.Loop.mk (s, 0, ByteArray.empty, false) (hcBody input availOut)).2.2.2,
        (forIn Lean.Loop.mk (s, 0, ByteArray.empty, false) (hcBody input availOut)).2.1,
        (forIn Lean.Loop.mk (s, 0, ByteArray.empty, false) (hcBody input availOut)).2.2.1,
        (forIn Lean.Loop.mk (s, 0, ByteArray.empty, false) (hcBody input availOut)).1) := by
  rfl

/-- The invariant of the loop of `handle_compress` in a call of mode `m0` with the input `input`,
the input consumed before the call `P0` and the bytes reported before it `O0`. -/
structure LInv (wf lv : Nat) (input : ByteArray) (P0 O0 : List UInt8) (m0 : Mode) (x : LS) :
    Prop where
  /-- The compressor's invariant, with the bytes consumed and copied out in the call. -/
  sinv : ∃ bs fin, SInv wf lv x.1 bs (P0 ++ input.data.toList.take x.2.1)
    (O0 ++ x.2.2.1.data.toList) fin
  /-- The bytes consumed are in the input. -/
  used : x.2.1 ≤ input.size
  /-- The mode is the call's. -/
  mode : x.1.mode = m0
  /-- In the modes that are not running, `avail_in_expect` is the input left. -/
  aie : m0 ≠ .running → x.1.availInExpect = input.size - x.2.1
  /-- While input is taken, the block is not full. -/
  notFull : x.1.outputting = false → x.1.rl.block.size < Blocks.nblockMax lv

/-- The state a call stops in: at a flush or a finish with all input promised taken, no run
pending and all copied out, the stream is copying out exactly when it is finishing (a finish
that is done keeps its last block, a flush that is done has made a new block). -/
def ExitOk (s : State) : Prop :=
  s.mode ≠ .running → s.availInExpect = 0 → s.rlEmpty = true → s.zbits.size ≤ s.stateOutPos →
    (s.outputting = true ↔ s.mode = .finishing)

/-- What decreases at each pass of the loop that goes on: the input left, then whether input is
being taken, then whether a run is pending. -/
def measure (input : ByteArray) (x : LS) : Nat :=
  4 * (input.size - x.2.1) + (if x.1.outputting = true then 0 else 2) +
    (if x.1.rlEmpty = true then 0 else 1)

/-- A state that takes input is not finished. -/
theorem fin_false {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (hout : s.outputting = false) : fin = false := by
  cases fin with
  | false => rfl
  | true =>
    have := (h.bitsFin rfl).2.1
    rw [hout] at this
    exact absurd this (by decide)

/-- `afterCopy`, after input was taken into a block that is full or took the input to its end:
it closes the block and goes on, or stops with what `ExitOk` says; a block that was not full is
closed at a flush or a finish, with no run pending after. -/
theorem afterCopy_spec {wf lv : Nat} {input : ByteArray} {P0 O0 : List UInt8} {m0 : Mode}
    (hidle : m0 ≠ .idle) (s : State) (used : Nat) (out : ByteArray) (progress : Bool)
    (bs : List Blocks.Block)
    (h : SInv wf lv s bs (P0 ++ input.data.toList.take used) (O0 ++ out.data.toList) false)
    (hout : s.outputting = false) (hused : used ≤ input.size) (hmode : s.mode = m0)
    (haie : m0 ≠ .running → s.availInExpect = input.size - used)
    (hend : used = input.size ∨ Blocks.nblockMax lv ≤ s.rl.block.size) :
    (∃ y, afterCopy input s used out progress = pure (.done y) ∧
        LInv wf lv input P0 O0 m0 y ∧ ExitOk y.1) ∨
      (∃ y, afterCopy input s used out progress = pure (.yield y) ∧
        LInv wf lv input P0 O0 m0 y ∧ y.2.1 = used ∧ y.1.outputting = true ∧
        (s.rl.block.size < Blocks.nblockMax lv →
          y.1.rlEmpty = true ∧ s.mode ≠ .running ∧ s.availInExpect = 0)) := by
  unfold afterCopy
  by_cases ha : (s.mode != .running && s.availInExpect == 0) = true
  · rw [ite_eq_left ha]
    simp only [Bool.and_eq_true, mode_bne, beq_iff_eq] at ha
    right
    refine ⟨_, rfl, ⟨⟨_, _, sInv_closeFlush h hout ha.1 (by rw [hmode]; exact hidle) ha.2 _ rfl⟩,
      hused, hmode, haie, fun h' => by simp [State.compressBlock] at h'⟩, rfl, rfl,
      fun _ => ⟨rfl, ha.1, ha.2⟩⟩
  · rw [ite_eq_right ha]
    by_cases hf : Blocks.nblockMax s.level ≤ s.rl.block.size
    · rw [ite_eq_left hf]
      right
      rw [h.level] at hf
      refine ⟨_, rfl, ⟨⟨_, _, sInv_closeFull h hout hf⟩, hused, hmode, haie,
        fun h' => by simp [State.compressBlock] at h'⟩, rfl, rfl, fun h' => by omega⟩
    · rw [ite_eq_right hf]
      rw [h.level] at hf
      have hu : used = input.size := by omega
      rw [ite_eq_left (by simp [hu])]
      left
      refine ⟨_, rfl, ⟨⟨_, _, h⟩, hused, hmode, haie,
        fun _ => (by omega : s.rl.block.size < _)⟩, ?_⟩
      intro hr hz _ _
      simp only [Bool.and_eq_true, mode_bne, beq_iff_eq, not_and] at ha
      exact absurd hz (ha hr)

/-- The input consumed before the call, then `used` bytes of the call's input, then `k` more. -/
theorem take_add_take (P0 : List UInt8) (input : ByteArray) (used k : Nat) :
    P0 ++ input.data.toList.take used ++ (input.data.toList.drop used).take k =
      P0 ++ input.data.toList.take (used + k) := by
  rw [List.append_assoc, List.take_add]

/-- `inputPhase` while input is taken: it stops with what `ExitOk` says, or closes a block and
goes on, having consumed input or closed at a flush or a finish with no run pending left. -/
theorem inputPhase_spec {wf lv : Nat} {input : ByteArray} {P0 O0 : List UInt8} {m0 : Mode}
    (hidle : m0 ≠ .idle) (x : LS) (hx : LInv wf lv input P0 O0 m0 x)
    (hout : x.1.outputting = false) :
    (∃ y, inputPhase input x.2.1 x.1 x.2.2.1 x.2.2.2 = pure (.done y) ∧
        LInv wf lv input P0 O0 m0 y ∧ ExitOk y.1) ∨
      (∃ y, inputPhase input x.2.1 x.1 x.2.2.1 x.2.2.2 = pure (.yield y) ∧
        LInv wf lv input P0 O0 m0 y ∧ y.1.outputting = true ∧
        (x.2.1 < y.2.1 ∨ (y.2.1 = x.2.1 ∧ y.1.rlEmpty = true ∧ x.1.mode ≠ .running ∧
          x.1.availInExpect = 0))) := by
  obtain ⟨s, used, out, progress⟩ := x
  dsimp only at hx hout ⊢
  obtain ⟨⟨bs, fin, h⟩, hused, hmode, haie, hnf⟩ := hx
  dsimp only at h hused hmode haie hnf
  have hfin := fin_false h hout
  subst hfin
  obtain ⟨rl, heq, hle, hr, hend, hzero⟩ := copyInput_spec h hout input used hused
    (fun hm => haie (by rw [← hmode]; exact hm))
  generalize hk : (s.copyInput input used).1 = k at heq hle hr hend hzero
  have hci : s.copyInput input used = (k, { s with rl := rl, availInExpect :=
      if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect }) :=
    Prod.ext hk heq
  rw [take_add_take] at hr
  have h' := sInv_setRl h hout rl _ hr
    (if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect)
  have haie' : m0 ≠ .running → (if (s.mode != .running) = true then s.availInExpect - k
      else s.availInExpect) = input.size - (used + k) := by
    intro hm
    rw [ite_eq_left ((mode_bne _ _).2 (by rw [hmode]; exact hm)), haie hm]
    omega
  have key : ∀ p, (∃ y, afterCopy input { s with rl := rl, availInExpect :=
        if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect }
        (used + k) out p = pure (.done y) ∧ LInv wf lv input P0 O0 m0 y ∧ ExitOk y.1) ∨
      (∃ y, afterCopy input { s with rl := rl, availInExpect :=
        if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect }
        (used + k) out p = pure (.yield y) ∧ LInv wf lv input P0 O0 m0 y ∧
        y.1.outputting = true ∧ (used < y.2.1 ∨ (y.2.1 = used ∧ y.1.rlEmpty = true ∧
          s.mode ≠ .running ∧ s.availInExpect = 0))) := by
    intro p
    rcases afterCopy_spec hidle _ (used + k) out p bs h' hout (by omega) hmode haie' hend with
      hd | ⟨y, hy, hl, hu, ho, hnf'⟩
    · exact Or.inl hd
    · right
      refine ⟨y, hy, hl, ho, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hrl := hzero rfl
        subst hrl
        obtain ⟨he, hm, ha⟩ := hnf' (hnf hout)
        refine Or.inr ⟨by omega, he, hm, ?_⟩
        rw [← ha]
        split <;> simp
      · exact Or.inl (by omega)
  unfold inputPhase
  rw [ite_eq_left (by simp [hout]), hci]
  dsimp only
  split
  · exact key true
  · exact key progress

/-- `afterOut` once the closed block has been copied out as far as the room allows: it stops with
what `ExitOk` says, or makes a new block, takes input and closes it, the measure decreasing. -/
theorem afterOut_spec {wf lv : Nat} {input : ByteArray} {P0 O0 : List UInt8} {m0 : Mode}
    (hidle : m0 ≠ .idle) (x : LS) (hx : LInv wf lv input P0 O0 m0 x)
    (hout : x.1.outputting = true) :
    (∃ y, afterOut input x.2.1 x.1 x.2.2.1 x.2.2.2 = pure (.done y) ∧
        LInv wf lv input P0 O0 m0 y ∧ ExitOk y.1) ∨
      (∃ y, afterOut input x.2.1 x.1 x.2.2.1 x.2.2.2 = pure (.yield y) ∧
        LInv wf lv input P0 O0 m0 y ∧ measure input y < measure input x) := by
  obtain ⟨s, used, out, progress⟩ := x
  dsimp only at hx hout ⊢
  unfold afterOut
  by_cases h1 : s.stateOutPos < s.zbits.size
  · rw [ite_eq_left h1]
    exact Or.inl ⟨_, rfl, hx, fun _ _ _ h' =>
      absurd (show s.zbits.size ≤ s.stateOutPos from h') (by omega)⟩
  rw [ite_eq_right h1]
  by_cases h2 : (s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h2
    exact Or.inl ⟨_, rfl, hx, fun _ _ _ _ => ⟨fun _ => h2.1.1, fun _ => hout⟩⟩
  rw [ite_eq_right h2]
  simp only [Bool.and_eq_true, mode_beq, beq_iff_eq, not_and] at h2
  obtain ⟨⟨bs, fin, h⟩, hused, hmode, haie, -⟩ := hx
  dsimp only at h hused hmode haie
  have hfin : fin = false := by
    cases fin with
    | false => rfl
    | true =>
      obtain ⟨-, -, ha, hr, hm, -⟩ := h.bitsFin rfl
      rcases hm with hm | hm
      · exact absurd hr (h2 ⟨hm, ha⟩)
      · exact absurd (hmode ▸ hm) (Ne.symm hidle ∘ Eq.symm)
  subst hfin
  have h' := sInv_prepare h hout (by omega)
  have hx' : LInv wf lv input P0 O0 m0 (s.prepareNewBlock, used, out, progress) :=
    ⟨⟨_, _, h'⟩, hused, hmode, haie, fun _ => by
      show 0 < Blocks.nblockMax lv
      have := h.levelOk
      unfold Blocks.nblockMax
      omega⟩
  by_cases h3 : (s.prepareNewBlock.mode == .flushing && s.prepareNewBlock.availInExpect == 0 &&
      s.prepareNewBlock.rlEmpty) = true
  · rw [ite_eq_left h3]
    simp only [Bool.and_eq_true, mode_beq, beq_iff_eq] at h3
    refine Or.inl ⟨_, rfl, hx', fun _ _ _ _ => ?_⟩
    simp only [State.prepareNewBlock] at h3 ⊢
    rw [h3.1.1]
    simp
  rw [ite_eq_right h3]
  simp only [Bool.and_eq_true, mode_beq, beq_iff_eq, not_and] at h3
  rcases inputPhase_spec hidle _ hx' rfl with hd | ⟨y, hy, hl, ho, hm⟩
  · exact Or.inl hd
  · right
    refine ⟨y, hy, hl, ?_⟩
    have hyu := hl.used
    unfold measure
    simp only [ho, hout, ite_true, Nat.add_zero]
    dsimp only at hm
    rcases hm with hm | ⟨hu, he, hrun, ha⟩
    · split <;> split <;> omega
    · have hne : s.rlEmpty = false := by
        have hr' : s.prepareNewBlock.rlEmpty = s.rlEmpty := rfl
        cases hm' : s.mode with
        | idle => exact absurd (hmode ▸ hm') (Ne.symm hidle ∘ Eq.symm)
        | running => exact absurd hm' hrun
        | flushing =>
          have := h3 ⟨hm', ha⟩
          rw [hr'] at this
          simpa using this
        | finishing =>
          have := h2 ⟨hm', ha⟩
          simpa using this
      rw [hu, he, hne]
      simp

/-- One pass of the loop of `handle_compress` keeps `LInv`: it stops with what `ExitOk` says,
or goes on with a smaller measure. -/
theorem hcBody_spec {wf lv : Nat} {input : ByteArray} {P0 O0 : List UInt8} {m0 : Mode}
    (hidle : m0 ≠ .idle) (availOut : Nat) (x : LS) (hx : LInv wf lv input P0 O0 m0 x) :
    (∃ y, hcBody input availOut () x = pure (.done y) ∧
        LInv wf lv input P0 O0 m0 y ∧ ExitOk y.1) ∨
      (∃ y, hcBody input availOut () x = pure (.yield y) ∧
        LInv wf lv input P0 O0 m0 y ∧ measure input y < measure input x) := by
  unfold hcBody
  by_cases hout : x.1.outputting = true
  · rw [ite_eq_left hout]
    by_cases hn : 0 < min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos)
    · rw [ite_eq_left hn]
      obtain ⟨⟨bs, fin, h⟩, hused, hmode, haie, hnf⟩ := hx
      have h' := sInv_copyOut h (min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos))
        (Nat.min_le_right _ _)
      rw [List.append_assoc, ← Array.toList_append, ← ByteArray.data_append] at h'
      exact afterOut_spec hidle (_, x.2.1, _, true) ⟨⟨_, _, h'⟩, hused, hmode, haie,
        fun h'' => absurd hout (by simp only at h''; simp [h''])⟩ hout
    · rw [ite_eq_right hn]
      exact afterOut_spec hidle x hx hout
  · rw [ite_eq_right hout]
    have hout' : x.1.outputting = false := by simpa using hout
    rcases inputPhase_spec hidle x hx hout' with hd | ⟨y, hy, hl, ho, hm⟩
    · exact Or.inl hd
    · right
      refine ⟨y, hy, hl, ?_⟩
      have hyu := hl.used
      unfold measure
      simp only [ho, hout', ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      rcases hm with hm | ⟨hu, -⟩
      · split <;> split <;> omega
      · rw [hu]
        split <;> split <;> omega

/-- The loop of `handle_compress` ends with `LInv` and `ExitOk`. -/
theorem loop_spec {wf lv : Nat} {input : ByteArray} {P0 O0 : List UInt8} {m0 : Mode}
    (hidle : m0 ≠ .idle) (availOut : Nat) :
    ∀ n (x : LS), measure input x = n → LInv wf lv input P0 O0 m0 x →
      LInv wf lv input P0 O0 m0 (forIn (m := Id) Lean.Loop.mk x (hcBody input availOut)) ∧
        ExitOk (forIn (m := Id) Lean.Loop.mk x (hcBody input availOut)).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
    rcases hcBody_spec hidle availOut x hx with ⟨y, hy, hl, he⟩ | ⟨y, hy, hl, hm⟩
    · rw [hy]
      exact ⟨hl, he⟩
    · rw [hy]
      exact ih _ (by omega) y rfl hl

/-- `handle_compress` in a call of a mode that is not idle, from a state of the invariant whose
block is not full while input is taken, and (in the modes that are not running) with
`avail_in_expect` the size of the input: it consumes bytes of the input and reports bytes, and
ends in a state of the invariant for the input consumed and the bytes reported grown by them,
in the same mode, with what `ExitOk` says. -/
theorem handle_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (hidle : s.mode ≠ .idle) (input : ByteArray)
    (availOut : Nat) (haie : s.mode ≠ .running → s.availInExpect = input.size)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) :
    LInv wf lv input P O s.mode
        ((s.handleCompress input availOut).2.2.2, (s.handleCompress input availOut).2.1,
          (s.handleCompress input availOut).2.2.1, (s.handleCompress input availOut).1) ∧
      ExitOk (s.handleCompress input availOut).2.2.2 := by
  have hx : LInv wf lv input P O s.mode (s, 0, ByteArray.empty, false) :=
    ⟨⟨bs, fin, by simpa using h⟩, Nat.zero_le _, rfl, fun hm => by simpa using haie hm, hnf⟩
  have := loop_spec hidle availOut _ _ rfl hx
  rw [handleCompress_eq]
  exact this

end Bzip2.Proofs.StreamInvariance.Roundtrip.Handle
