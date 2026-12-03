import Bzip2.Proofs.StreamInvariance.Chunks.Loop

/-!
# Stream invariance: one call of the chunked decompressor against the one that has all the input

A call of `BZ2_bzDecompress` (`Decompress.stepAt`) installs the window of the call on the parser,
runs the loop, and takes the window off again, leaving the parser's position as the bytes it
consumed. `call_sim` puts `Loop.loop_sim` in those terms: a call from a decompressor `c` that is
related to one that has all the input (`Relation.Rel`) leaves a decompressor `c₂` between calls
and a report (`Step`); if the call ends the stream, the other decompressor ends it with the same
bytes and position, and if it ends with `BZ_OK`, then whatever it is known of the rest of the run
from `c₂` holds of the run from the other decompressor, with the bytes of the call first.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Call

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Pass
  Bzip2.Proofs.StreamInvariance.Chunks.Loop

/-- The relation only reads the parser's window and allocator through `norm`, so it holds of a
decompressor that has another window and allocator on its parser. -/
theorem Rel.window {input : ByteArray} {pos : Nat} {c w cw : State} (h : Rel input pos c w)
    (hs : cw.stage = c.stage) (ho : cw.out = c.out) (hc : cw.combinedCrc = c.combinedCrc)
    (hp : ∃ (i : ByteArray) (p e : Nat) (a : Alloc),
      cw.parser = { c.parser with inp := i, pos := p, inEnd := e, alloc := a }) :
    Rel input pos cw w := by
  obtain ⟨i, p, e, a, hp⟩ := hp
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · refine Or.inl ⟨hs.trans h1, h2, ?_, hc.trans h4⟩
    rw [hp]
    exact ⟨h3.ok, h3.eq, h3.failIn⟩
  · refine Or.inr ⟨hs.trans h1, h2, ?_, ho.trans h4, hc.trans h5⟩
    rw [hp]
    exact ⟨h3.ok, h3.eq, h3.failIn⟩

/-- A loop that ends the stream leaves the decompressor idle. -/
theorem loop_streamEnd_stage (F : Nat) :
    ∀ (s : State) (avail : Nat) (p : ByteArray) (s' : State) (p' : ByteArray),
      (∀ status, s.stage ≠ .halted status) →
      loop F s avail p = (.streamEnd, s', p') → s'.stage = .idle := by
  induction F with
  | zero =>
    intro s avail p s' p' _ h
    simp [loop] at h
  | succ F ih =>
    intro ⟨stage, parser, out, cc⟩ avail p s' p' hnh h
    cases stage with
    | halted status => exact absurd rfl (hnh status)
    | idle => simp only [loop, Prod.mk.injEq] at h; cases h.1
    | parsing =>
      rcases hr : Parser.run parser with ⟨ret, m'⟩
      cases ret with
      | needInput => rw [loop_parse_need hr] at h; simp at h
      | block o =>
        rw [loop_parse_block hr] at h
        exact ih _ _ _ _ _ (fun status => by simp) h
      | streamEnd =>
        by_cases hc : (cc != m'.storedCombinedCRC) = true
        · rw [loop_parse_endBad hr hc] at h; simp at h
        · have hc' : (cc != m'.storedCombinedCRC) = false := by simpa using hc
          rw [loop_parse_end hr hc'] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          rfl
      | dataError => rw [loop_parse_dataError hr] at h; simp at h
      | dataErrorMagic => rw [loop_parse_dataErrorMagic hr] at h; simp at h
      | memError => rw [loop_parse_memError hr] at h; simp at h
    | output =>
      by_cases hc : (Output.run parser.small out avail).corrupt = true
      · rw [loop_out_corrupt hc] at h; simp at h
      have hc' : (Output.run parser.small out avail).corrupt = false := by simpa using hc
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · by_cases hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
            (Output.run parser.small out avail).state.storedCrc) = true
        · rw [loop_out_crc hc' hf hq] at h; simp at h
        · have hq' : (Crc.finalise (Output.run parser.small out avail).state.crc !=
              (Output.run parser.small out avail).state.storedCrc) = false := by simpa using hq
          rw [loop_out_finish hc' hf hq'] at h
          exact ih _ _ _ _ _ (fun status => by simp) h
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        rw [loop_out_partial hc' hf'] at h; simp at h

/-- One call of the chunked decompressor `c` (parsing or writing a block) on the window
`[pos, pos + n)` of `input`, with `Relation.Rel` to the decompressor `w` that has all the input:
* the window the call stops at is within the input, and no allocation is to fail;
* if the call ends the stream, the decompressor it leaves is idle, and `w` ends the stream with
  the bytes the call reports, at the byte the call stopped at;
* if it ends with `BZ_OK`, and all that follows from the decompressor `c₂` it leaves ends the
  stream with the bytes `P₂` at byte `pe` (`Relation.Goal`), then `w` ends it with the bytes of the
  call and then `P₂`. -/
theorem call_sim {input : ByteArray} {pos n availOut : Nat} {a : Alloc} {c w : State}
    (hrel : Rel input pos c w) (hpos : pos ≤ input.size) (hn : n ≤ input.size - pos)
    (ha : a.failIn = none) {st : Step} {c₂ : State} {a₂ : Alloc}
    (hstep : stepAt c input pos n availOut a = (st, c₂, a₂)) :
    pos + st.consumed ≤ input.size ∧ a₂.failIn = none ∧
      (st.status = .streamEnd → c₂.stage = .idle) ∧
      (st.status = .streamEnd → Fut w st.produced (pos + st.consumed)) ∧
      (st.status ≠ .streamEnd → st.status.stopsDecompress = false →
        ∀ (P₂ : ByteArray) (pe : Nat), Goal input c₂ (pos + st.consumed) P₂ pe →
          Fut w (st.produced ++ P₂) pe) := by
  have hstage : c.stage = .parsing ∨ c.stage = .output := by
    rcases hrel with h | h
    · exact Or.inl h.stageC
    · exact Or.inr h.stageC
  obtain ⟨stage, parser, out, cc⟩ := c
  have he : min (pos + n) input.size = pos + n := Nat.min_eq_left (by omega)
  have hnh : ∀ x : Stage, (x = .parsing ∨ x = .output) → ∀ y : Stage, y = x →
      ∀ status, y ≠ .halted status := by
    intro x hx y hy status h
    subst hy
    rcases hx with rfl | rfl <;> cases h
  simp only at hstage
  rcases hl : loop (2 * (min (pos + n) input.size - pos) + 4)
    ⟨stage, { parser with inp := input, pos := pos, inEnd := min (pos + n) input.size, alloc := a },
      out, cc⟩ availOut ByteArray.empty with ⟨status, s₂, produced⟩
  have hstep' : (Step.mk status (s₂.parser.pos - pos) produced s₂.parser.alloc.live,
      State.mk s₂.stage
        { s₂.parser with inp := .empty, pos := 0, inEnd := 0, alloc := {} } s₂.out
        s₂.combinedCrc, s₂.parser.alloc) = (st, c₂, a₂) := by
    rw [← hstep]
    rcases hstage with h | h <;> subst h <;> simp only [stepAt, hl]
  simp only [Prod.mk.injEq] at hstep'
  obtain ⟨rfl, rfl, rfl⟩ := hstep'
  rw [he] at hl
  have hfr := loop_frame _ _ _ _ _ _ _ hl (by simp only; omega) (by simpa using ha)
  simp only at hfr
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfr
  have hrel' : Rel input pos
      ⟨stage, { parser with inp := input, pos := pos, inEnd := pos + n, alloc := a }, out, cc⟩ w :=
    Rel.window hrel rfl rfl rfl ⟨input, pos, pos + n, a, rfl⟩
  have hsz : pos + (s₂.parser.pos - pos) = s₂.parser.pos := by omega
  refine ⟨by simp only; omega, f5, ?_, ?_, ?_⟩
  · intro hse
    simp only at hse
    subst hse
    exact loop_streamEnd_stage _ _ _ _ s₂ _ (fun status => hnh stage hstage stage rfl status) hl
  · intro hse
    simp only at hse
    subst hse
    have := loop_sim input (pos + n) (by omega) _ _ w pos availOut hrel' rfl rfl rfl (by omega)
      (by simpa using ha) _ _ _ ByteArray.empty s₂.parser.pos hl (Or.inl ⟨rfl, rfl, rfl⟩)
    simpa [ByteArray.append_empty, hsz] using this
  · intro hne hstop P₂ pe hgoal
    simp only at hne hstop
    have := loop_sim input (pos + n) (by omega) _ _ w pos availOut hrel' rfl rfl rfl (by omega)
      (by simpa using ha) _ _ _ P₂ pe hl (Or.inr ⟨hne, hstop, ?_⟩)
    · simpa using this
    · intro w₂ hw₂
      refine hgoal w₂ ?_
      simp only at hsz ⊢
      rw [hsz]
      exact Rel.window hw₂ rfl rfl rfl ⟨ByteArray.empty, 0, 0, {}, rfl⟩

end Bzip2.Proofs.StreamInvariance.Chunks.Call
