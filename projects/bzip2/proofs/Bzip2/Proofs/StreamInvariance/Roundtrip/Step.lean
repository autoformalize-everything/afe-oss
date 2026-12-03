import Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

/-!
# Stream invariance, roundtrip: one call of `BZ2_bzCompress`

`step_spec`: a call of `BZ2_bzCompress` (`bzlib.c:407-464`) keeps the invariant `Inv.SInv`, with
the input consumed grown by the bytes of the call's input it consumed and the bytes reported by
those it reported, whatever its status; and a call that returns `BZ_STREAM_END` leaves a finished
stream with everything copied out. The status is decided after `handle_compress` from what
`Handle.ExitOk` says of the state it stops in: a flush is done (`bzlib.c:446-449`) when the
stream has made its new block, a finish is done (`bzlib.c:458-461`) when the last block is out.
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.Step

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress
  Bzip2.Proofs.StreamInvariance.Roundtrip.Inv Bzip2.Proofs.StreamInvariance.Roundtrip.Ops
  Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

/-- What a call made of the state, for the call's input `input`, the input consumed before it
`P` and the bytes reported before it `O`: the status, the bytes consumed, the bytes reported and
the state after it. It consumed bytes of its input, and the state after it satisfies the
invariant for the input consumed and the bytes reported grown by those of the call, with the
block not full while input is taken; after `BZ_STREAM_END` the stream is finished and all
copied out. -/
def CallOk (wf lv : Nat) (P O : List UInt8) (input : ByteArray)
    (r : Status × Nat × ByteArray × State) : Prop :=
  r.2.1 ≤ input.size ∧ ∃ bs fin,
    SInv wf lv r.2.2.2 bs (P ++ input.data.toList.take r.2.1) (O ++ r.2.2.1.data.toList) fin ∧
    (r.2.2.2.outputting = false → r.2.2.2.rl.block.size < Blocks.nblockMax lv) ∧
    (r.1 = .streamEnd → fin = true ∧ pend r.2.2.2 = [])

/-- The derived `!=` of actions is disequality. -/
theorem action_bne (a b : Action) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- A call that changes nothing. -/
theorem callOk_same {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) (input : ByteArray)
    (st : Status) (hst : st ≠ .streamEnd) :
    CallOk wf lv P O input (st, 0, .empty, s) :=
  ⟨Nat.zero_le _, bs, fin, by simpa using h, hnf, fun h' => absurd h' hst⟩

/-- The end of `handle_compress`, for the statuses that do not end the stream. -/
theorem callOk_handle {wf lv : Nat} {input : ByteArray} {P O : List UInt8} {m0 : Mode}
    (x : LS) (hx : LInv wf lv input P O m0 x) (st : Status) (hst : st ≠ .streamEnd) :
    CallOk wf lv P O input (st, x.2.1, x.2.2.1, x.1) := by
  obtain ⟨bs, fin, h⟩ := hx.sinv
  exact ⟨hx.used, bs, fin, h, hx.notFull, fun h' => absurd h' hst⟩

/-- A call while flushing (`bzlib.c:442-450`): `BZ_FLUSH` with the input promised runs
`handle_compress`; the flush is done when the new block is made, and the stream runs again. -/
theorem flushing_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (hm : s.mode = .flushing)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) (action : Action)
    (input : ByteArray) (availOut : Nat) :
    CallOk wf lv P O input (s.flushing action input availOut) := by
  unfold State.flushing
  split
  · exact callOk_same h hnf input _ (by decide)
  rename_i hc
  simp only [Bool.or_eq_true, action_bne, bne_iff_ne, ne_eq, not_or, not_not] at hc
  have hs := handle_spec h (by rw [hm]; decide) input availOut (fun _ => hc.2) hnf
  generalize s.handleCompress input availOut = r at hs ⊢
  obtain ⟨progress, used, out, s'⟩ := r
  obtain ⟨hl, he⟩ := hs
  dsimp only at hl he ⊢
  split
  · exact callOk_handle _ hl _ (by decide)
  rename_i hc'
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
    Bool.not_eq_false] at hc'
  obtain ⟨⟨ha0, hre⟩, hdone⟩ := hc'
  obtain ⟨⟨bs', fin', h'⟩, hused, hmode, -, hnf'⟩ := hl
  dsimp only at h' hused hmode hnf'
  have hout : s'.outputting = false := by
    have := (he (by rw [hmode, hm]; decide) (by omega) hre hdone).not.mpr
      (by rw [hmode, hm]; decide)
    simpa using this
  have hfin : fin' = false := fin_false h' hout
  subst hfin
  refine ⟨hused, bs', false, sInv_setMode h' .running s'.availInExpect
    (fun h'' => absurd h'' (by simp [hout])) (fun h'' => absurd h'' (by decide))
    (fun h'' => absurd h'' (by decide)), hnf', fun h'' => absurd h'' (by simp)⟩

/-- A call while finishing (`bzlib.c:452-461`): `BZ_FINISH` with the input promised runs
`handle_compress`; the finish is done when the last block is all out, and the stream is idle. -/
theorem finishing_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (hm : s.mode = .finishing)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) (action : Action)
    (input : ByteArray) (availOut : Nat) :
    CallOk wf lv P O input (s.finishing action input availOut) := by
  unfold State.finishing
  split
  · exact callOk_same h hnf input _ (by decide)
  rename_i hc
  simp only [Bool.or_eq_true, action_bne, bne_iff_ne, ne_eq, not_or, not_not] at hc
  have hs := handle_spec h (by rw [hm]; decide) input availOut (fun _ => hc.2) hnf
  generalize s.handleCompress input availOut = r at hs ⊢
  obtain ⟨progress, used, out, s'⟩ := r
  obtain ⟨hl, he⟩ := hs
  dsimp only at hl he ⊢
  split
  · exact callOk_handle _ hl _ (by decide)
  split
  · exact callOk_handle _ hl _ (by decide)
  rename_i hc'
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
    Bool.not_eq_false] at hc'
  obtain ⟨⟨ha0, hre⟩, hdone⟩ := hc'
  obtain ⟨⟨bs', fin', h'⟩, hused, hmode, -, hnf'⟩ := hl
  dsimp only at h' hused hmode hnf'
  have hout : s'.outputting = true :=
    (he (by rw [hmode, hm]; decide) (by omega) hre hdone).mpr (by rw [hmode, hm])
  have hfin : fin' = true := by
    cases fin' with
    | true => rfl
    | false =>
      have := (h'.flushing hout hre rfl).1
      rw [hmode, hm] at this
      exact absurd this (by decide)
  subst hfin
  have haie : s'.availInExpect = 0 := by omega
  refine ⟨hused, bs', true, sInv_setMode h' .idle s'.availInExpect
    (fun _ _ h'' => absurd h'' (by decide)) (fun _ => rfl) (fun _ => ⟨haie, Or.inr rfl⟩), hnf',
    fun _ => ⟨rfl, ?_⟩⟩
  exact List.drop_eq_nil_of_le (by rw [Rle.Split.length_data]; exact hdone)

/-- What a call of `BZ2_bzCompress` (`bzlib.c:407-464`) does to the state: the status, the input
consumed, the bytes reported and the state, as `step` computes them before it packs them. -/
def callOf (s : State) (action : Action) (input : ByteArray) (availOut : Nat) :
    Status × Nat × ByteArray × State :=
  match s.mode with
  | .idle => (.sequenceError, 0, .empty, s)
  | .flushing => s.flushing action input availOut
  | .finishing => s.finishing action input availOut
  | .running =>
    match action with
    | .run =>
      let (progress, used, out, s) := s.handleCompress input availOut
      (if progress then .runOk else .paramError, used, out, s)
    | .flush =>
      { s with availInExpect := input.size, mode := .flushing }.flushing action input availOut
    | .finish =>
      { s with availInExpect := input.size, mode := .finishing }.finishing action input availOut
    | .invalid => (.paramError, 0, .empty, s)

/-- `step` packs what `callOf` computes. -/
theorem step_eq (s : State) (action : Action) (input : ByteArray) (availOut : Nat)
    (alloc : Alloc) :
    ((step s action input availOut alloc).1.status, (step s action input availOut alloc).1.consumed,
      (step s action input availOut alloc).1.produced, (step s action input availOut alloc).2.1) =
      callOf s action input availOut := by
  rfl

/-- What a call of `BZ2_bzCompress` does keeps the invariant; after `BZ_STREAM_END` the stream
is finished and all copied out. -/
theorem callOf_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) (action : Action)
    (input : ByteArray) (availOut : Nat) :
    CallOk wf lv P O input (callOf s action input availOut) := by
  unfold callOf
  split
  · exact callOk_same h hnf input .sequenceError (by decide)
  · rename_i hm
    exact flushing_spec h hm hnf action input availOut
  · rename_i hm
    exact finishing_spec h hm hnf action input availOut
  · rename_i hm
    have hfin : fin = false := by
      cases fin with
      | false => rfl
      | true =>
        obtain ⟨-, -, -, -, hm', -⟩ := h.bitsFin rfl
        rw [hm] at hm'
        exact absurd hm' (by decide)
    subst hfin
    have hflush : ∀ (m : Mode) (n : Nat),
        s.outputting = true → s.rlEmpty = true → false = false → m = .flushing ∧ n = 0 :=
      fun _ _ ho hr _ => absurd (h.flushing ho hr rfl).1 (by rw [hm]; decide)
    split
    · have hs := handle_spec h (by rw [hm]; decide) input availOut
        (fun h' => absurd hm h') hnf
      generalize s.handleCompress input availOut = r at hs ⊢
      obtain ⟨progress, used, out, s'⟩ := r
      exact callOk_handle _ hs.1 (if progress then .runOk else .paramError) (by split <;> decide)
    · exact flushing_spec (sInv_setMode h .flushing input.size (hflush _ _)
        (fun h' => absurd h' (by decide)) (fun h' => absurd h' (by decide))) rfl hnf _ _ _
    · exact finishing_spec (sInv_setMode h .finishing input.size (hflush _ _)
        (fun h' => absurd h' (by decide)) (fun h' => absurd h' (by decide))) rfl hnf _ _ _
    · exact callOk_same h hnf input .paramError (by decide)

/-- One call of `BZ2_bzCompress` (`bzlib.c:407-464`) keeps the invariant; after
`BZ_STREAM_END` the stream is finished and all copied out. -/
theorem step_spec {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv) (action : Action)
    (input : ByteArray) (availOut : Nat) (alloc : Alloc) :
    CallOk wf lv P O input ((step s action input availOut alloc).1.status,
      (step s action input availOut alloc).1.consumed,
      (step s action input availOut alloc).1.produced,
      (step s action input availOut alloc).2.1) := by
  rw [step_eq]
  exact callOf_spec h hnf action input availOut

end Bzip2.Proofs.StreamInvariance.Roundtrip.Step
