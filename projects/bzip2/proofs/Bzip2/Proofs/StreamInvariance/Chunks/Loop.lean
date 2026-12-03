import Bzip2.Proofs.StreamInvariance.Chunks.Pass

/-!
# Stream invariance: a call of the chunked decompressor against the one that has all the input

A call of `BZ2_bzDecompress` is the loop `Decompress.loop` on the decompressor, with the window
of the call installed. `loop_frame` is what the loop leaves of the window. `loop_sim` is the
heart of the comparison with the decompressor that has all the input: if a decompressor `c` that
the decompressor `w` is related to (`Relation.Rel`) makes a call that ends the stream, or ends
with `BZ_OK` in a state `c₂` that is known to lead to the end of the stream (`Tail`), then `w`
ends the stream, reporting the bytes of the call and then those of what follows.

The proof follows the passes of the call, by induction on the fuel of its loop. A pass that
parses is one pass of the other decompressor (`Pass.parse_done`), unless it runs out of input,
which ends the call (`Pass.parse_need`); a pass that writes a block either writes it out, as a
pass of the other does (`Pass.fut_out_finish`), or leaves it unfinished and ends the call, and the
other goes on from the state the pass left (`Pass.fut_out_partial`).
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Loop

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Pass

/-- What a loop leaves of its parser's window: the buffer and the end are kept, the position has
moved forward and not past the end, and no allocation is to fail. -/
theorem loop_frame (F : Nat) :
    ∀ (s : State) (avail : Nat) (p : ByteArray) (st : Status) (s' : State) (p' : ByteArray),
      loop F s avail p = (st, s', p') → s.parser.pos ≤ s.parser.inEnd →
      s.parser.alloc.failIn = none →
      s'.parser.inp = s.parser.inp ∧ s'.parser.inEnd = s.parser.inEnd ∧
        s.parser.pos ≤ s'.parser.pos ∧ s'.parser.pos ≤ s'.parser.inEnd ∧
        s'.parser.alloc.failIn = none := by
  induction F with
  | zero =>
    intro s avail p st s' p' h h1 h2
    simp only [loop, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨rfl, rfl, le_rfl, h1, h2⟩
  | succ F ih =>
    intro ⟨stage, parser, out, cc⟩ avail p st s' p' h h1 h2
    simp only at h1 h2
    cases stage with
    | halted status =>
      simp only [loop, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨rfl, rfl, le_rfl, h1, h2⟩
    | idle =>
      simp only [loop, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨rfl, rfl, le_rfl, h1, h2⟩
    | parsing =>
      rcases hr : Parser.run parser with ⟨ret, m'⟩
      have hfr := Chunks.Frame.run_frame parser h1
      rw [hr] at hfr
      dsimp only at hfr
      obtain ⟨f1, f2, f3, f4⟩ := hfr
      have hf' := (run_core (m₁ := parser) (m₂ := parser) rfl h2 h2 hr hr).2.2.1
      cases ret with
      | needInput =>
        rw [loop_parse_need hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨f1, f2, f3, f4, hf'⟩
      | block o =>
        rw [loop_parse_block hr] at h
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ _ _ _ _ _ h f4 hf'
        exact ⟨a1.trans f1, a2.trans f2, f3.trans a3, a4, a5⟩
      | streamEnd =>
        by_cases hc : (cc != m'.storedCombinedCRC) = true
        · rw [loop_parse_endBad hr hc] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact ⟨f1, f2, f3, f4, hf'⟩
        · have hc' : (cc != m'.storedCombinedCRC) = false := by simpa using hc
          rw [loop_parse_end hr hc'] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact ⟨f1, f2, f3, f4, hf'⟩
      | dataError =>
        rw [loop_parse_dataError hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨f1, f2, f3, f4, hf'⟩
      | dataErrorMagic =>
        rw [loop_parse_dataErrorMagic hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨f1, f2, f3, f4, hf'⟩
      | memError =>
        rw [loop_parse_memError hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨f1, f2, f3, f4, hf'⟩
    | output =>
      by_cases hc : (Output.run parser.small out avail).corrupt = true
      · rw [loop_out_corrupt hc] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl, le_rfl, h1, h2⟩
      have hc' : (Output.run parser.small out avail).corrupt = false := by simpa using hc
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · by_cases hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
            (Output.run parser.small out avail).state.storedCrc) = true
        · rw [loop_out_crc hc' hf hq] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          exact ⟨rfl, rfl, le_rfl, h1, h2⟩
        · have hq' : (Crc.finalise (Output.run parser.small out avail).state.crc !=
              (Output.run parser.small out avail).state.storedCrc) = false := by simpa using hq
          rw [loop_out_finish hc' hf hq'] at h
          have := ih ⟨.parsing, { parser with pc := .blkhdr1 }, _, _⟩ _ _ _ _ _ h h1 h2
          exact this
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        rw [loop_out_partial hc' hf'] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨rfl, rfl, le_rfl, h1, h2⟩

/-- What a call that ends in `st` and leaves `c₂` needs of what follows, for a decompressor that
has all the input to end the stream with the bytes `P₂` and its parser at byte `pe`: if the call
ends the stream, nothing follows; else the call ended with `BZ_OK` (it is not an error) and `c₂`,
which the call leaves, is such that every decompressor it is related to ends the stream so. -/
def Tail (input : ByteArray) (st : Status) (c₂ : State) (P₂ : ByteArray) (pe : Nat) : Prop :=
  (st = .streamEnd ∧ P₂ = ByteArray.empty ∧ pe = c₂.parser.pos) ∨
    (st ≠ .streamEnd ∧ st.stopsDecompress = false ∧ Goal input c₂ c₂.parser.pos P₂ pe)

/-- A call of the chunked decompressor, in the window `[pos, e)` of `input`, that ends in `st` and
leaves `c₂`, as the decompressor that has all the input would run: if `c₂` is such that all that
follows (`Tail`) ends the stream with the bytes `P₂` and the parser at byte `pe`, any decompressor
that has all the input and that `c` is related to ends the stream with the bytes of the call and
then `P₂`. -/
theorem loop_sim (input : ByteArray) (e : Nat) (he : e ≤ input.size) (F : Nat) :
    ∀ (c w : State) (pos avail : Nat), Rel input pos c w → c.parser.inp = input →
      c.parser.pos = pos → c.parser.inEnd = e → pos ≤ e → c.parser.alloc.failIn = none →
      ∀ (st : Status) (c₂ : State) (X P₂ : ByteArray) (pe : Nat),
        loop F c avail ByteArray.empty = (st, c₂, X) → Tail input st c₂ P₂ pe →
          Fut w (X ++ P₂) pe := by
  induction F with
  | zero =>
    intro c w pos avail hrel hinp hpos hend hpe hfail st c₂ X P₂ pe hloop htail
    simp only [loop, Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl, rfl⟩ := hloop
    rcases htail with ⟨h, -⟩ | ⟨-, -, hgoal⟩
    · cases h
    · have := hgoal w (hpos ▸ hrel)
      simpa [ByteArray.empty_append] using this
  | succ F ih =>
    intro c w pos avail hrel hinp hpos hend hpe hfail st c₂ X P₂ pe hloop htail
    rcases hrel with hP | hO
    · obtain ⟨stage, parser, out, cc⟩ := c
      obtain ⟨wstage, wp, wout, wcc⟩ := w
      obtain ⟨hsc, hsw, hpi, hcrc⟩ := hP
      simp only at hsc hsw hpi hcrc hinp hpos hend hfail
      subst hsc hsw
      rcases hr : Parser.run parser with ⟨ret, m'⟩
      cases ret with
      | needInput =>
        obtain ⟨hi', he', hp', hf', hpi'⟩ := parse_need hpi hinp hpos hend hpe he hfail hr
        rw [loop_parse_need hr] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, -, hgoal⟩
        · cases h
        · have := hgoal ⟨.parsing, wp, wout, wcc⟩ (Or.inl ⟨rfl, rfl, hpi', hcrc⟩)
          simpa using this
      | block o =>
        obtain ⟨hi', he', hp1, hp2, hf', hok', mw, hrw, hcore, hfw⟩ :=
          parse_done hpi hinp hpos hend hpe he hfail hr id
        rw [loop_parse_block hr] at hloop
        have hrel' : Rel input m'.pos ⟨.output, m', o, cc⟩ ⟨.output, mw, o, wcc⟩ :=
          Or.inr ⟨rfl, rfl, pinv_blkhdr1 hok' hi' hf' hcore hfw, rfl, hcrc⟩
        exact fut_parse_block hrw (ih _ _ m'.pos avail hrel' hi' rfl he' hp2 hf' st c₂ X P₂ pe
          hloop htail)
      | streamEnd =>
        obtain ⟨hi', he', hp1, hp2, hf', hok', mw, hrw, hcore, hfw⟩ :=
          parse_done hpi hinp hpos hend hpe he hfail hr id
        by_cases hc : (cc != m'.storedCombinedCRC) = true
        · rw [loop_parse_endBad hr hc] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl, rfl⟩ := hloop
          rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
          · cases h
          · simp [Status.stopsDecompress] at h
        · have hc' : (cc != m'.storedCombinedCRC) = false := by simpa using hc
          rw [loop_parse_end hr hc'] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl, rfl⟩ := hloop
          rcases htail with ⟨-, rfl, hpe'⟩ | ⟨h, -, -⟩
          · have hsc : mw.storedCombinedCRC = m'.storedCombinedCRC := by
              have := congrArg Machine.State.storedCombinedCRC hcore
              simpa [core] using this
            have hmp : mw.pos = m'.pos := by
              have := congrArg Machine.State.pos hcore
              simpa [core] using this
            have hcw : (wcc != mw.storedCombinedCRC) = false := by
              rw [hsc, ← hcrc]; exact hc'
            have := fut_parse_end (out := wout) hrw hcw (pe := pe) (by rw [hpe']; exact hmp)
            simpa using this
          · exact absurd rfl h
      | dataError =>
        rw [loop_parse_dataError hr] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
        · cases h
        · simp [Status.stopsDecompress] at h
      | dataErrorMagic =>
        rw [loop_parse_dataErrorMagic hr] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
        · cases h
        · simp [Status.stopsDecompress] at h
      | memError =>
        rw [loop_parse_memError hr] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
        · cases h
        · simp [Status.stopsDecompress] at h
    · obtain ⟨stage, parser, out, cc⟩ := c
      obtain ⟨wstage, wp, wout, wcc⟩ := w
      obtain ⟨hsc, hsw, hpi, hout, hcrc⟩ := hO
      simp only at hsc hsw hpi hout hcrc hinp hpos hend hfail
      subst hsc hsw hout hcrc hpos
      by_cases hc : (Output.run parser.small out avail).corrupt = true
      · rw [loop_out_corrupt hc] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
        · cases h
        · simp [Status.stopsDecompress] at h
      have hc' : (Output.run parser.small out avail).corrupt = false := by simpa using hc
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · by_cases hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
            (Output.run parser.small out avail).state.storedCrc) = true
        · rw [loop_out_crc hc' hf hq] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl, rfl⟩ := hloop
          rcases htail with ⟨h, -⟩ | ⟨-, h, -⟩
          · cases h
          · simp [Status.stopsDecompress] at h
        · have hq' : (Crc.finalise (Output.run parser.small out avail).state.crc !=
              (Output.run parser.small out avail).state.storedCrc) = false := by simpa using hq
          rw [loop_out_finish hc' hf hq'] at hloop
          obtain ⟨st₃, c₃, X₃, h1, h2⟩ := loop_acc F ⟨.parsing, { parser with pc := .blkhdr1 },
            (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
            (Output.run parser.small out avail).avail
            (ByteArray.empty ++ (Output.run parser.small out avail).bytes)
          rw [h2] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl, rfl⟩ := hloop
          have hrel' : Rel input parser.pos ⟨.parsing, { parser with pc := .blkhdr1 },
              (Output.run parser.small out avail).state,
              Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
              ⟨.parsing, { wp with pc := .blkhdr1 }, out,
                Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩ :=
            Or.inl ⟨rfl, rfl, hpi, rfl⟩
          have h3 := ih _ _ parser.pos _ hrel' hinp rfl hend hpe hfail _ _ _ P₂ pe h1 htail
          have h4 := fut_out_finish (mw := wp) (sc := parser.small) (availC := avail) hc' hf hq' h3
          simpa [ByteArray.empty_append, ByteArray.append_assoc] using h4
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        rw [loop_out_partial hc' hf'] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        rcases htail with ⟨h, -⟩ | ⟨-, -, hgoal⟩
        · cases h
        · have h3 := hgoal ⟨.output, wp, (Output.run parser.small out avail).state, cc⟩
            (Or.inr ⟨rfl, rfl, hpi, rfl, rfl⟩)
          exact fut_out_partial hc' h3

end Bzip2.Proofs.StreamInvariance.Chunks.Loop
