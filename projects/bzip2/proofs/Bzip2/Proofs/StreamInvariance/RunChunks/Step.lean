import Bzip2.Proofs.StreamInvariance.RunChunks.Handle

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: `BZ2_bzCompress`

`step` is `BZ2_bzCompress` (`bzlib.c:407-464`). `G level s P O` says what the stream `s` of a
stream of level `level` and work factor 30 holds between two calls, when the calls are `BZ_RUN`s
and `BZ_FINISH`s with no input, having consumed the bytes `P` and handed out the bytes `O`:

* it runs (`BZ_M_RUNNING`) and no last block is closed yet (`Core.Inv`), or
* it finishes (`BZ_M_FINISHING`) with all the input promised taken (`avail_in_expect = 0`,
  `bzlib.c:435`), before its last closing or after it (`Handle.Fin`), or
* it has ended (`BZ_M_IDLE`, `bzlib.c:460`), and nothing more is claimed.

`step_g` is the one call: it keeps `G`, takes a prefix of the input it is given, and when it
returns `BZ_STREAM_END` what has been handed out is `Compress.Stream.compress` of the bytes
consumed. `BZ_RUN` is `Handle.handle_running` (`bzlib.c:422-426`), `BZ_FINISH` while running sets
the mode and goes on as in the mode that follows (`bzlib.c:434-438`; `finishing_fin` for what
follows, `bzlib.c:452-461`), and a `BZ_RUN` while finishing, or any call after the end, is
`BZ_SEQUENCE_ERROR` (`bzlib.c:420`, `bzlib.c:453`) and changes nothing.
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Step

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Compress
  Bzip2.Proofs.StreamInvariance.RunChunks.Core Bzip2.Proofs.StreamInvariance.RunChunks.Handle

/-- What the stream `s` of a stream of level `level` and work factor 30 holds between two calls
of `compress_run_chunks`, having consumed `P` and handed out `O`. -/
def G (level : Nat) (s : State) (P : List UInt8) (O : ByteArray) : Prop :=
  (s.mode = .running ∧ Inv level s P O) ∨ Handle.Fin level s P O ∨ s.mode = .idle

/-- `BZ_FINISH` with no input, on a stream that finishes with all the input promised taken
(`bzlib.c:452-461`): it consumes nothing, and the stream finishes still, or has ended, in which
case what it has handed out is `Compress.Stream.compress` of the bytes consumed. -/
theorem finishing_fin {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Handle.Fin level s P O) (inp : ByteArray) (hinp : inp.size = 0) (availOut : Nat)
    (status : Status) (used : Nat) (out : ByteArray) (s' : State)
    (hr : s.finishing .finish inp availOut = (status, used, out, s')) :
    used = 0 ∧ G level s' P (O ++ out) ∧
      (status = .streamEnd → O ++ out = Compress.Stream.compress level ⟨⟨P⟩⟩) := by
  have ha : s.availInExpect = 0 := h.2.1
  obtain ⟨hu, hF, hout⟩ := handle_finishing h inp hinp availOut
  unfold State.finishing at hr
  rw [ite_eq_right (by simp [ha, hinp]; rfl)] at hr
  generalize s.handleCompress inp availOut = r at hr hu hF hout
  obtain ⟨progress, u, o, s₁⟩ := r
  simp only at hr hu hF hout
  by_cases hp : progress = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false] at hr
    by_cases hc : (0 < s₁.availInExpect || !s₁.rlEmpty ||
        decide (s₁.stateOutPos < s₁.zbits.size)) = true
    · simp only [hc, ite_true] at hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      exact ⟨hu, Or.inr (Or.inl hF), fun h' => by cases h'⟩
    · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_lt] at hc
      obtain ⟨⟨hc1, hc2⟩, hc3⟩ := hc
      have hc' : (0 < s₁.availInExpect || !s₁.rlEmpty ||
          decide (s₁.stateOutPos < s₁.zbits.size)) = false := by
        simp [hc2, hc3]
        omega
      simp only [hc', Bool.false_eq_true, ite_false] at hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      refine ⟨hu, Or.inr (Or.inr rfl), fun _ => ?_⟩
      obtain ⟨hm1, ha1, hc1'⟩ := hF
      rcases hc1' with hI | hL
      · exact absurd hc2 (by rw [hI.rlEmpty hout]; simp)
      · have hp0 : pending s₁ = .empty := by
          simp only [pending, ByteArray.extract_eq_empty_iff]
          omega
        have := hL.2.2.2
        rw [hp0] at this
        simpa using this
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.not_false, ite_true] at hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨hu, Or.inr (Or.inl hF), fun h' => by cases h'⟩

/-- One call of `BZ2_bzCompress` (`bzlib.c:407-464`), a `BZ_RUN` or a `BZ_FINISH` with no input,
on a stream between calls: it consumes a prefix of the input it is given, the stream goes on
between calls, and when the call returns `BZ_STREAM_END` all that has been handed out is
`Compress.Stream.compress` of the bytes consumed. -/
theorem step_g {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (hG : G level s P O) {action : Action} {inp : ByteArray}
    (hact : action = .run ∨ (action = .finish ∧ inp.size = 0)) (availOut : Nat) (alloc : Alloc)
    (r : Step) (s' : State) (alloc' : Alloc)
    (hr : step s action inp availOut alloc = (r, s', alloc')) :
    r.consumed ≤ inp.size ∧ G level s' (P ++ inp.data.toList.take r.consumed) (O ++ r.produced) ∧
      (r.status = .streamEnd →
        O ++ r.produced =
          Compress.Stream.compress level ⟨⟨P ++ inp.data.toList.take r.consumed⟩⟩) := by
  unfold step at hr
  rcases hG with ⟨hm, hI⟩ | hF | hm
  · simp only [hm] at hr
    rcases hact with rfl | ⟨rfl, hinp⟩
    · obtain ⟨h1, h2, h3⟩ := handle_running hI hm inp availOut
      simp only at hr
      generalize s.handleCompress inp availOut = x at hr h1 h2 h3
      obtain ⟨progress, used, out, s₁⟩ := x
      simp only at hr h1 h2 h3
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      refine ⟨h1, Or.inl ⟨h2, h3⟩, fun h' => ?_⟩
      cases progress <;> simp at h'
    · have hF : Handle.Fin level { s with availInExpect := inp.size, mode := .finishing } P O :=
        ⟨rfl, hinp, Or.inl (hI.mode _ _)⟩
      simp only at hr
      rcases hx : ({ s with availInExpect := inp.size, mode := Mode.finishing } : State).finishing
        .finish inp availOut with ⟨status, used, out, s₃⟩
      obtain ⟨hu, hG', hend⟩ := finishing_fin hF inp hinp availOut status used out s₃ hx
      rw [hx] at hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      subst hu
      simp only [List.take_zero, List.append_nil]
      exact ⟨Nat.zero_le _, hG', hend⟩
  · have hm := hF.1
    simp only [hm] at hr
    rcases hact with rfl | ⟨rfl, hinp⟩
    · have : s.finishing .run inp availOut = (.sequenceError, 0, .empty, s) := by
        unfold State.finishing
        rw [ite_eq_left (by simp only [show (Action.run != Action.finish) = true from rfl,
          Bool.true_or])]
      rw [this] at hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      simp only [List.take_zero, List.append_nil, ByteArray.append_empty]
      exact ⟨Nat.zero_le _, Or.inr (Or.inl hF), fun h' => by cases h'⟩
    · rcases hx : s.finishing .finish inp availOut with ⟨status, used, out, s₃⟩
      obtain ⟨hu, hG', hend⟩ := finishing_fin hF inp hinp availOut status used out s₃ hx
      rw [hx] at hr
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      subst hu
      simp only [List.take_zero, List.append_nil]
      exact ⟨Nat.zero_le _, hG', hend⟩
  · simp only [hm] at hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    simp only [List.take_zero, List.append_nil, ByteArray.append_empty]
    exact ⟨Nat.zero_le _, Or.inr (Or.inr hm), fun h' => by cases h'⟩

end Bzip2.Proofs.StreamInvariance.RunChunks.Step
