import Bzip2.Proofs.Stdio.Write
import fn.BZ2_compressBlock.StateInv
import fn.handle_compress.Pass

/-!
# `BZ2_bzWrite`: the Oracle's loop

No memory and no lifted code: what one pass of `Stdio.writeLoop` (`bzlib.c:987-1004`) does.

* `next`, `left`: the compressor and the input after a pass.
* `writeLoop_status`, `writeLoop_error`, `writeLoop_written`: the ways a pass
  ends.
* `Runs`: the compressor is between two calls of the stdio layer. `Runs.after`: a pass keeps it.
* `Runs.measure`, the measure: a pass that goes on fills the buffer and lowers `potRun` by as much.
  `Runs.enough`: `passes` of them are enough for every `len`.
* `writeLoop_number`: the block number never goes down.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Oracle.Stdio
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Proofs.Stdio.Write (Ready Closing step_run)
open Bzip2.Proofs.Stdio.Potential (potRun)
open Bzip2.Proofs.StreamInvariance.Roundtrip.Step (callOf step_eq)

/-- The answer of the compressor in a pass (`bzlib.c:990`). -/
abbrev pass (s : State) (input : ByteArray) (a : Alloc) :
    Bzip2.Oracle.Stream.Step × State × Alloc :=
  Bzip2.Oracle.Stream.Compress.step s .run input maxUnused a

/-- The compressor after it. -/
def next (w : Writer) (input : ByteArray) (a : Alloc) : Writer :=
  { state := (pass w.state input a).2.1
    totalIn := w.totalIn + (pass w.state input a).1.consumed
    totalOut := w.totalOut + (pass w.state input a).1.produced.size }

/-- The input that is left. -/
def left (w : Writer) (input : ByteArray) (a : Alloc) : ByteArray :=
  input.extract (pass w.state input a).1.consumed input.size

variable {w : Writer} {input : ByteArray} {F : File} {a : Alloc} {n : Nat}

/-- The compressor refuses (`bzlib.c:991-992`). -/
theorem writeLoop_status (h : (pass w.state input a).1.status ≠ .runOk) :
    writeLoop (n + 1) w input F a =
      (.stream (pass w.state input a).1.status, next w input a, left w input a, F) := by
  have h' : ((pass w.state input a).1.status != Status.runOk) = true := by
    revert h
    cases (pass w.state input a).1.status <;> simp <;> rfl
  simp only [writeLoop, next, left]
  simp only [pass] at h' ⊢
  simp only [h', ↓reduceIte]

/-- `fwrite` is short or the error indicator is set (`bzlib.c:998-999`). -/
theorem writeLoop_error (h : (pass w.state input a).1.status = .runOk)
    (e : (F.fwrite (pass w.state input a).1.produced).1 ≠ (pass w.state input a).1.produced.size ∨
      (F.fwrite (pass w.state input a).1.produced).2.ferror = true) :
    writeLoop (n + 1) w input F a = (.ioError, next w input a, left w input a,
      (F.fwrite (pass w.state input a).1.produced).2) := by
  have h' : ((pass w.state input a).1.status != Status.runOk) = false := by rw [h]; rfl
  have e' : ((F.fwrite (pass w.state input a).1.produced).1 !=
      (pass w.state input a).1.produced.size ||
        (F.fwrite (pass w.state input a).1.produced).2.ferror) = true := by
    rcases e with e | e
    · rw [bne_iff_ne.mpr e]; rfl
    · rw [e, Bool.or_true]
  simp only [writeLoop, next, left]
  simp only [pass] at h' e' ⊢
  simp only [h', e', Bool.false_eq_true, ↓reduceIte]

/-- All is written, and the input is used up (`bzlib.c:1002-1003`) or not. -/
theorem writeLoop_written (h : (pass w.state input a).1.status = .runOk)
    (e1 : (F.fwrite (pass w.state input a).1.produced).1 = (pass w.state input a).1.produced.size)
    (e2 : (F.fwrite (pass w.state input a).1.produced).2.ferror = false) :
    writeLoop (n + 1) w input F a =
      if (left w input a).size = 0 then
        (.ok, next w input a, left w input a, (F.fwrite (pass w.state input a).1.produced).2)
      else writeLoop n (next w input a) (left w input a)
        (F.fwrite (pass w.state input a).1.produced).2 a := by
  have h' : ((pass w.state input a).1.status != Status.runOk) = false := by rw [h]; rfl
  have e' : ((F.fwrite (pass w.state input a).1.produced).1 !=
      (pass w.state input a).1.produced.size ||
        (F.fwrite (pass w.state input a).1.produced).2.ferror) = false := by
    rw [e1, e2]; simp
  have i : (left w input a).isEmpty = decide ((left w input a).size = 0) := by
    simp only [ByteArray.isEmpty, beq_eq_decide]
  by_cases z : (left w input a).size = 0
  · rw [ite_eq_left z]
    simp only [z, decide_true] at i
    simp only [writeLoop, next, left] at i ⊢
    simp only [pass] at h' e' i ⊢
    simp only [h', e', i, Bool.false_eq_true, ↓reduceIte]
  · rw [ite_eq_right z]
    simp only [z, decide_false] at i
    simp only [writeLoop, next, left] at i ⊢
    simp only [pass] at h' e' i ⊢
    simp only [h', e', i, Bool.false_eq_true, ↓reduceIte]

/-- An empty `fwrite`, which the C does not make (`bzlib.c:994`), changes nothing. -/
theorem fwrite_empty (F : File) {b : ByteArray} (h : b.size = 0) : F.fwrite b = (0, F) := by
  unfold File.fwrite
  rw [show b.isEmpty = true by simp [ByteArray.isEmpty, h]]
  rfl

/-! ## The compressor between two calls -/

/-- **The compressor is between two calls of the stdio layer.** Unless it is idle, its state is what
the bytes `P` it was given and the bytes `O` it has put out make of it, while it runs or while a
`BZ2_bzWriteClose64` that failed half way was finishing it. No call of the layer flushes. -/
structure Runs (s : State) : Prop where
  history : s.mode ≠ .idle → ∃ wf lv P O, Closing wf lv s P O
  /-- While input is taken, the block is not full (`bzlib.c:298`, `bzlib.c:314`). -/
  room : s.outputting = false →
    s.rl.block.size < Bzip2.Oracle.Compress.Blocks.nblockMax s.level

theorem Runs.ready {s : State} (h : Runs s) (hm : s.mode = .running) :
    ∃ wf lv P O, Ready wf lv s P O := by
  obtain ⟨wf, lv, P, O, c⟩ := h.history (by rw [hm]; decide)
  exact ⟨wf, lv, P, O, c.sinv, hm, c.notFull, c.bnd⟩

theorem _root_.Bzip2.Proofs.Stdio.Write.Ready.runs {wf lv : Nat} {s : State} {P O : List UInt8}
    (h : Ready wf lv s P O) : Runs s := by
  obtain ⟨bs, fin, i⟩ := h.sinv
  exact ⟨fun _ => ⟨wf, lv, P, O, h.sinv, .inl h.mode, h.notFull, h.bnd⟩,
    fun ho => by rw [i.level]; exact h.notFull ho⟩

/-- A compressor that is not running refuses and stays as it is (`bzlib.c:419-420`,
`bzlib.c:442-443`, `bzlib.c:452-453`). -/
theorem pass_refused {s : State} (h : Runs s) (hm : s.mode ≠ .running) (input : ByteArray)
    (a : Alloc) : (pass s input a).1.status = .sequenceError ∧ (pass s input a).1.consumed = 0 ∧
      (pass s input a).1.produced = .empty ∧ (pass s input a).2.1 = s := by
  have e := step_eq s .run input maxUnused a
  have c : callOf s .run input maxUnused = (.sequenceError, 0, .empty, s) := by
    unfold callOf
    cases hs : s.mode with
    | idle => rfl
    | running => exact absurd hs hm
    | flushing =>
      obtain ⟨_, _, _, _, c⟩ := h.history (by rw [hs]; decide)
      rcases c.mode with m | ⟨m, -⟩ <;> rw [hs] at m <;> cases m
    | finishing => rfl
  rw [c] at e
  simp only [Prod.mk.injEq] at e
  exact e

/-- **A pass keeps the compressor in this state.** -/
theorem Runs.after (h : Runs w.state) (input : ByteArray) (a : Alloc) :
    Runs (next w input a).state := by
  by_cases hm : w.state.mode = .running
  · obtain ⟨wf, lv, P, O, r⟩ := h.ready hm
    exact (step_run r input a).1.runs
  · show Runs (pass w.state input a).2.1
    rw [(pass_refused h hm input a).2.2.2]
    exact h

theorem left_size (w : Writer) (input : ByteArray) (a : Alloc) :
    (left w input a).size = input.size - (pass w.state input a).1.consumed := by
  unfold left
  rw [ByteArray.size_extract, Nat.min_self]

/-- **The measure.** With input left to take, a running compressor answers `BZ_RUN_OK`, and either
it takes all of it or it fills the buffer; the potential falls by the bytes put out. -/
theorem Runs.measure (h : Runs w.state) (hm : w.state.mode = .running) (hi : 0 < input.size)
    (a : Alloc) : (pass w.state input a).1.status = .runOk ∧
      (next w input a).state.mode = .running ∧
      potRun (next w input a).state (left w input a).size + (pass w.state input a).1.produced.size ≤
        potRun w.state input.size ∧
      ((left w input a).size = 0 ∨ (pass w.state input a).1.produced.size = maxUnused) := by
  obtain ⟨wf, lv, P, O, r⟩ := h.ready hm
  obtain ⟨r', -, -, p⟩ := step_run r input a
  obtain ⟨p1, p2, p3⟩ := p hi
  rw [left_size]
  refine ⟨p1, r'.mode, p2, p3.imp_left fun e => ?_⟩
  show input.size - (Bzip2.Oracle.Stream.Compress.step _ _ _ _ _).1.consumed = 0
  rw [e, Nat.sub_self]

/-- Enough passes for every `int` of input. -/
def passes : Nat := 2 ^ 28

theorem Runs.enough (h : Runs w.state) (hm : w.state.mode = .running) (hi : input.size < 2 ^ 31) :
    potRun w.state input.size < passes * maxUnused := by
  obtain ⟨wf, lv, P, O, r⟩ := h.ready hm
  have := Bzip2.Proofs.Stdio.Write.potRun_le r input.size
  unfold Bzip2.Proofs.Stdio.Bound.zmax at this
  unfold passes maxUnused
  omega

/-! ## The block number -/

theorem handleCompress_number {s : State} (h : Runs s) (hm : s.mode = .running)
    (input : ByteArray) (A : Nat) : s.blockNo ≤ (s.handleCompress input A).2.2.2.blockNo := by
  obtain ⟨wf, lv, P, O, r⟩ := h.ready hm
  obtain ⟨bs, fin, i⟩ := r.sinv
  have t : handle_compress.Tame input (s, 0, ByteArray.empty, false) :=
    ⟨Nat.zero_le _, by rw [hm]; decide, by show 1 ≤ s.level; rw [i.level]; exact i.levelOk.1,
      h.room⟩
  rw [Bzip2.Proofs.StreamInvariance.Roundtrip.Handle.handleCompress_eq]
  exact (handle_compress.loop_tame A _ _ rfl t).2

/-- A pass never lowers the block number. -/
theorem next_number (h : Runs w.state) (input : ByteArray) (a : Alloc) :
    w.state.blockNo ≤ (next w input a).state.blockNo := by
  by_cases hm : w.state.mode = .running
  · have e := step_eq w.state .run input maxUnused a
    unfold callOf at e
    rw [hm] at e
    simp only [Prod.mk.injEq] at e
    show _ ≤ (Bzip2.Oracle.Stream.Compress.step w.state .run input maxUnused a).2.1.blockNo
    rw [e.2.2.2]
    exact handleCompress_number h hm _ _
  · show _ ≤ (pass w.state input a).2.1.blockNo
    rw [(pass_refused h hm input a).2.2.2]

/-- Nor does the loop. -/
theorem writeLoop_number : ∀ (n : Nat) (w : Writer) (input : ByteArray) (F : File) (a : Alloc),
    Runs w.state → w.state.blockNo ≤ (writeLoop n w input F a).2.1.state.blockNo := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ => Nat.le_refl _
  | succ n ih =>
    intro w input F a h
    have one := next_number h input a
    by_cases hs : (pass w.state input a).1.status = .runOk
    · by_cases e : (F.fwrite (pass w.state input a).1.produced).1 ≠
        (pass w.state input a).1.produced.size ∨
          (F.fwrite (pass w.state input a).1.produced).2.ferror = true
      · rw [writeLoop_error hs e]
        exact one
      · push Not at e
        rw [writeLoop_written hs e.1 (Bool.eq_false_iff.mpr e.2)]
        split
        · exact one
        · exact one.trans (ih _ _ _ _ (h.after input a))
    · rw [writeLoop_status hs]
      exact one

/-- The block number after the first pass is at most the one at the end. -/
theorem next_le (h : Runs w.state) (N : Nat) (input : ByteArray) (F : File) (a : Alloc) :
    (next w input a).state.blockNo ≤ (writeLoop (N + 1) w input F a).2.1.state.blockNo := by
  by_cases hs : (pass w.state input a).1.status = .runOk
  · by_cases e : (F.fwrite (pass w.state input a).1.produced).1 ≠
      (pass w.state input a).1.produced.size ∨
        (F.fwrite (pass w.state input a).1.produced).2.ferror = true
    · rw [writeLoop_error hs e]
    · push Not at e
      rw [writeLoop_written hs e.1 (Bool.eq_false_iff.mpr e.2)]
      split
      · exact le_rfl
      · exact writeLoop_number _ _ _ _ _ (h.after input a)
  · rw [writeLoop_status hs]

end Bzip2.Bridge.Fn.BZ2_bzWrite
