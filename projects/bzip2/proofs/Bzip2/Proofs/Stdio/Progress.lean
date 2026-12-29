import Bzip2.Proofs.Stdio.Accept.Run
import Bzip2.Proofs.Stdio.Leftover
import Bzip2.Proofs.Stdio.Read

/-!
# Stdio proofs: reading a valid stream does not stop short

`Bzip2.Proofs.Stdio.Read` says what a call of `BZ2_bzRead` has done when it answers `BZ_OK` or
`BZ_STREAM_END`. Here: while the whole input holds a stream, it answers one of the two, and
`BZ_OK` only with all the bytes asked for (`bzlib.c:1214-1215`).

`Live` means that a decompressor with all the input ends the stream from here. A call of
the decompressor keeps this invariant (`loop_live`, `stepAt_live`), never reports an error,
and ends with `BZ_OK` only when it has filled its room with more to write, or used all its
input with more input to offer. This converse of
`Bzip2.Proofs.StreamInvariance.Chunks.Call.call_sim` keeps the loop of `BZ2_bzRead` from
stopping short at the end of the file (`readLoop_live`, `read_live`). A stream that
`Bzip2.Oracle.decompressStream` reads is `Live` at the start (`live_start`).
-/

namespace Bzip2.Proofs.Stdio.Progress

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stdio
  Bzip2.Proofs.StreamInvariance Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Resume
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Pass
  Bzip2.Proofs.StreamInvariance.Chunks.Loop Bzip2.Proofs.StreamInvariance.Chunks.Call
  Bzip2.Proofs.Stdio.Read

/-! ### The invariant -/

/-- The chunked decompressor `c`, which goes on at byte `pos` of `input`, has the stream still to
end with the bytes `P` at byte `pe`: some decompressor with all the input that `c` is related to
does so. Fewer than 8 bits are held over in it, and in `c` while it writes a block, which is
when the next parse starts at a block's magic. -/
def Live (input : ByteArray) (pos : Nat) (c : Decompress.State) (P : ByteArray) (pe : Nat) :
    Prop :=
  ∃ w, Rel input pos c w ∧ Fut w P pe ∧ w.parser.bsLive < 8 ∧
    (c.stage = .output → c.parser.bsLive < 8)

/-- `fuel` passes of `Decompress.loop` are enough for a call of `c` with `left` bytes of input:
two for each byte, and what the pass it starts with needs. -/
def Enough (fuel : Nat) (c : Decompress.State) (left : Nat) : Prop :=
  2 * left + 4 ≤ fuel ∨ (c.stage = .output ∧ 2 * left + 3 ≤ fuel) ∨
    (c.stage = .parsing ∧ c.parser.pc = .blkhdr1 ∧ c.parser.bsLive < 8 ∧ 2 * left + 2 ≤ fuel)

/-! ### The passes of the decompressor with all the input -/

/-- A decompressor with all the input that ends the stream from a parse: the parse gives a block,
or the right end of the stream. -/
theorem fut_parse {wp : Machine.State} {out : Output.State} {cc : UInt32} {P : ByteArray}
    {pe : Nat} (h : Fut ⟨.parsing, wp, out, cc⟩ P pe) :
    (∃ o mw, Parser.run wp = (.block o, mw) ∧ Fut ⟨.output, mw, o, cc⟩ P pe) ∨
      (∃ mw, Parser.run wp = (.streamEnd, mw) ∧ (cc != mw.storedCombinedCRC) = false ∧
        P = ByteArray.empty ∧ mw.pos = pe) := by
  obtain ⟨fuel, room, s', h, hp⟩ := h
  cases fuel with
  | zero => simp [loop] at h
  | succ k =>
    rcases hr : Parser.run wp with ⟨ret, mw⟩
    cases ret with
    | needInput => rw [loop_parse_need hr] at h; simp at h
    | block o =>
      rw [loop_parse_block hr] at h
      exact Or.inl ⟨o, mw, rfl, k, room, s', h, hp⟩
    | streamEnd =>
      by_cases hc : (cc != mw.storedCombinedCRC) = true
      · rw [loop_parse_endBad hr hc] at h; simp at h
      have hc' : (cc != mw.storedCombinedCRC) = false := by simpa using hc
      rw [loop_parse_end hr hc'] at h
      simp only [Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨mw, rfl, hc', rfl, hp⟩
    | dataError => rw [loop_parse_dataError hr] at h; simp at h
    | dataErrorMagic => rw [loop_parse_dataErrorMagic hr] at h; simp at h
    | memError => rw [loop_parse_memError hr] at h; simp at h

/-- A pass of the output stage in any room, in either mode, on a block that the decompressor with
all the input ends the stream from: the block is not corrupt. If the pass writes it out, its CRC
is right and the decompressor goes on to the next block. Otherwise the pass has filled its room
with bytes still to write, and the decompressor ends the stream from the state the pass left. -/
theorem fut_out {mw : Machine.State} {o : Output.State} {cc : UInt32} {P : ByteArray} {pe : Nat}
    (h : Fut ⟨.output, mw, o, cc⟩ P pe) (sc : Bool) (avail : Nat) :
    let r := Output.run sc o avail
    r.corrupt = false ∧ r.bytes.size + r.avail = avail ∧
      (r.state.finished = true →
        (Crc.finalise r.state.crc != r.state.storedCrc) = false ∧
          ∃ P', P = r.bytes ++ P' ∧
            Fut ⟨.parsing, { mw with pc := .blkhdr1 }, r.state,
              Crc.combine cc (Crc.finalise r.state.crc)⟩ P' pe) ∧
      (r.state.finished = false →
        r.bytes.size = avail ∧ avail < P.size ∧
          ∃ P', P = r.bytes ++ P' ∧ Fut ⟨.output, mw, r.state, cc⟩ P' pe) := by
  intro r
  obtain ⟨fuel, room, s', h, hp⟩ := h
  cases fuel with
  | zero => simp [loop] at h
  | succ k =>
  obtain ⟨hwc, hwf, hwq, hk⟩ := out_inv h
  obtain ⟨w1, w2, w3, w4, -, -, -, w8⟩ := Output.run_spec mw.small o room hwc
  rw [Output.finished_iff, w2] at hwf
  obtain ⟨hwd, hflag⟩ := Prod.mk.inj hwf
  have hlen : (Output.rem o).1.length ≤ room := List.drop_eq_nil_iff.mp hwd
  have htake : (Output.rem o).1.take room = (Output.rem o).1 := List.take_of_length_le hlen
  rw [htake] at w1 w3
  have hmin : min room (Output.rem o).1.length = (Output.rem o).1.length := by omega
  rw [hmin] at w4
  have hc : r.corrupt = false := Output.corrupt_false_of_flag sc o avail hflag
  obtain ⟨r1, r2, r3, r4, -, -, -, r8⟩ := Output.run_spec sc o avail hc
  change r.bytes.toList = _ at r1
  change Output.rem r.state = _ at r2
  change r.state.crc = _ at r3
  change r.avail = _ at r4
  change r.state.storedCrc = _ at r8
  have hsize : ∀ b : ByteArray, b.size = b.toList.length := fun b => by
    rw [Bzip2.Proofs.Rle.Split.toList_eq]
    simp [← ByteArray.size_data]
  have hrsize : r.bytes.size = min avail (Output.rem o).1.length := by
    rw [hsize, r1, List.length_take]
  obtain ⟨X, hX, hP⟩ := loop_strip hk
  rw [ByteArray.empty_append] at hP
  refine ⟨hc, by omega, fun hfin => ?_, fun hfin => ?_⟩
  · rw [Output.finished_iff, r2] at hfin
    have hle : (Output.rem o).1.length ≤ avail :=
      List.drop_eq_nil_iff.mp (Prod.mk.inj hfin).1
    have hbytes : r.bytes = (Output.run mw.small o room).bytes :=
      Single.byteArray_eq (by rw [r1, w1, List.take_of_length_le hle])
    have hcrc : r.state.crc = (Output.run mw.small o room).state.crc := by
      rw [r3, w3, List.take_of_length_le hle]
    have hst : r.state.storedCrc = (Output.run mw.small o room).state.storedCrc := by
      rw [r8, w8]
    refine ⟨by rw [hcrc, hst]; exact hwq, X, by rw [hbytes]; exact hP, ?_⟩
    obtain ⟨s'', h'', hpar⟩ := loop_cont (o₂ := r.state) hX ByteArray.empty
    rw [ByteArray.empty_append] at h''
    exact ⟨k, _, s'', by rw [hcrc]; exact h'', by rw [hpar]; exact hp⟩
  · have hne : (Output.rem o).1.drop avail ≠ [] := by
      intro hd
      have : r.state.finished = true := by
        rw [Output.finished_iff, r2, hd, hflag]
      rw [hfin] at this
      cases this
    have hlt : avail < (Output.rem o).1.length := by
      rw [ne_eq, List.drop_eq_nil_iff] at hne
      omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hP, ByteArray.size_append, hsize, w1]
      exact Nat.lt_add_right _ hlt
    -- the rest of the block, in the room that leaves what the whole block left
    have hflag₂ : (Output.rem r.state).2 = false := by rw [r2]; exact hflag
    have hc₂ := Output.corrupt_false_of_flag mw.small r.state
      (((Output.rem o).1.length - avail) + (Output.run mw.small o room).avail) hflag₂
    obtain ⟨g1, g2, g3, g4, -, -, -, g8⟩ := Output.run_spec mw.small r.state
      (((Output.rem o).1.length - avail) + (Output.run mw.small o room).avail) hc₂
    have hrem : (Output.rem r.state).1 = (Output.rem o).1.drop avail := by rw [r2]
    have hdl : ((Output.rem o).1.drop avail).length = (Output.rem o).1.length - avail :=
      List.length_drop
    have htake₂ : ((Output.rem o).1.drop avail).take
        (((Output.rem o).1.length - avail) + (Output.run mw.small o room).avail) =
        (Output.rem o).1.drop avail := List.take_of_length_le (by omega)
    rw [hrem, htake₂] at g1 g3
    have hf₂ : (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).state.finished = true := by
      rw [Output.finished_iff, g2, hrem, List.drop_eq_nil_of_le (by omega), hflag₂]
    have hcrc₂ : (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).state.crc =
        (Output.run mw.small o room).state.crc := by
      rw [g3, r3, w3, ← List.foldl_append, List.take_append_drop]
    have hst₂ : (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).state.storedCrc =
        (Output.run mw.small o room).state.storedCrc := by
      rw [g8, r8, w8]
    have havail₂ : (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).avail = (Output.run mw.small o room).avail := by
      rw [g4, hrem, hdl]
      omega
    obtain ⟨s'', h'', hpar⟩ := loop_cont
      (o₂ := (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).state) hX
      (ByteArray.empty ++ (Output.run mw.small r.state (((Output.rem o).1.length - avail) +
        (Output.run mw.small o room).avail)).bytes)
    refine ⟨(Output.run mw.small r.state (((Output.rem o).1.length - avail) +
      (Output.run mw.small o room).avail)).bytes ++ X, ?_, k + 1,
      ((Output.rem o).1.length - avail) + (Output.run mw.small o room).avail, s'', ?_,
      by rw [hpar]; exact hp⟩
    · rw [hP, ← ByteArray.append_assoc]
      congr 1
      refine Single.byteArray_eq ?_
      rw [w1, toList_append, r1, g1, List.take_append_drop]
    · rw [loop_out_finish hc₂ hf₂ (by rw [hcrc₂, hst₂]; exact hwq), hcrc₂, havail₂]
      rw [ByteArray.empty_append] at h'' ⊢
      exact h''

/-! ### One call of the decompressor -/

/-- What the loop of a `BZ2_bzDecompress` call leaves of a stream that is still to end with the
bytes `P` at byte `pe`, in a call with the input up to byte `e` and `avail` bytes of room. -/
def Keeps (input : ByteArray) (e avail : Nat) (P : ByteArray) (pe : Nat) (st : Status)
    (c' : Decompress.State) (X : ByteArray) : Prop :=
  (st = .streamEnd ∧ P = X ∧ c'.parser.pos = pe) ∨
    (st = .ok ∧ X.size ≤ avail ∧
      (X.size = avail ∧ avail < P.size ∨ c'.parser.pos = e ∧ e < input.size) ∧
      ∃ P', P = X ++ P' ∧ Live input c'.parser.pos c' P' pe)

/-- The loop of a call keeps `Live` and reports no error (`bzlib.c:808-858`). -/
theorem loop_live (input : ByteArray) (e : Nat) (he : e ≤ input.size) (F : Nat) :
    ∀ (c : Decompress.State) (pos avail : Nat) (P : ByteArray) (pe : Nat),
      Live input pos c P pe → c.parser.inp = input → c.parser.pos = pos → c.parser.inEnd = e →
      pos ≤ e → c.parser.alloc.failIn = none → Enough F c (e - pos) →
      ∀ (st : Status) (c' : Decompress.State) (X : ByteArray),
        loop F c avail ByteArray.empty = (st, c', X) → Keeps input e avail P pe st c' X := by
  induction F with
  | zero =>
    intro c pos avail P pe _ _ _ _ _ _ hF
    rcases hF with h | ⟨-, h⟩ | ⟨-, -, -, h⟩ <;> omega
  | succ F ih =>
    intro c pos avail P pe hlive hinp hpos hend hpe hfail hF st c' X hloop
    obtain ⟨w, hrel, hfut, hwb, hcb⟩ := hlive
    rcases hrel with hR | hR
    · obtain ⟨stage, parser, out, cc⟩ := c
      obtain ⟨wstage, wp, wout, wcc⟩ := w
      obtain ⟨hsc, hsw, hpi, hcrc⟩ := hR
      simp only at hsc hsw hpi hcrc hinp hpos hend hfail hwb
      subst hsc hsw
      rcases hr : Parser.run parser with ⟨ret, m'⟩
      by_cases hneed : ret = .needInput
      · subst hneed
        obtain ⟨hi', he', hp', hf', hpi'⟩ := parse_need hpi hinp hpos hend hpe he hfail hr
        rw [loop_parse_need hr] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        -- with no input left the parse with all of it would run out too
        have hlt : e < input.size := by
          refine Nat.lt_of_le_of_ne he fun heq => ?_
          have hok := install_ok hpi hinp hpos hend
          have hwin := win_self hinp hpos hend
          obtain ⟨-, -, hv⟩ := run_resume (input := input) (p := pos) (e := e) (e' := e)
            (m := parser) hok hpe le_rfl (m' := m') (by rw [hwin]; exact hr)
          rw [hwin, hr, ← he'] at hv
          have hv' : view (norm input m'.pos m') = view m' :=
            view_of_core (by simp [core, norm, win, hi', he', heq]) rfl hf'
          have hw := hpi'.eq
          rw [hv'] at hw
          have hm : (Parser.run m').1 = .needInput := by
            rw [show ({ m' with inEnd := m'.inEnd } : Machine.State) = m' from rfl] at hv
            rw [← hv]
          have hwneed : (Parser.run wp).1 = .needInput := by
            have := congrArg Prod.fst hw
            simp only [view] at this
            rw [← this, hm]
          rcases fut_parse hfut with ⟨o, mw, hmw, -⟩ | ⟨mw, hmw, -⟩ <;>
            · rw [hmw] at hwneed
              cases hwneed
        refine Or.inr ⟨rfl, Nat.zero_le _, Or.inr ⟨hp', hlt⟩, P, ByteArray.empty_append.symm, _,
          Or.inl ⟨rfl, rfl, hpi', hcrc⟩, hfut, hwb, fun h => by cases h⟩
      · have hnn : ¬ ret.IsNeed := fun h => by
          cases ret <;> first | exact hneed rfl | exact h
        obtain ⟨hi', he', hp1, hp2, hf', hok', mw, hrw, hcore, hfw⟩ :=
          parse_done hpi hinp hpos hend hpe he hfail hr hnn
        have hmwb : mw.bsLive < 8 := by
          have := Leftover.run_leftover wp hwb (by rw [hrw]; exact hneed)
          rwa [hrw] at this
        have hmb : m'.bsLive < 8 := by
          have := congrArg Machine.State.bsLive hcore
          simp only [core] at this
          omega
        have hmpos := congrArg Machine.State.pos hcore
        simp only [core] at hmpos
        rcases fut_parse hfut with ⟨o, mw₂, hmw, hfo⟩ | ⟨mw₂, hmw, hcc, hPe, hpe'⟩
        · rw [hrw] at hmw
          simp only [Prod.mk.injEq] at hmw
          obtain ⟨rfl, rfl⟩ := hmw
          rw [loop_parse_block hr] at hloop
          have hF' : Enough F ⟨.output, m', o, cc⟩ (e - m'.pos) := by
            refine Or.inr (Or.inl ⟨rfl, ?_⟩)
            rcases hF with h | ⟨h, -⟩ | ⟨-, hpc, hb, h⟩
            · omega
            · cases h
            · have hadv := Leftover.run_advances parser hpc hb (by rw [hr]; simp)
              rw [hr] at hadv
              simp only at hadv h
              omega
          have hrel' : Rel input m'.pos ⟨.output, m', o, cc⟩ ⟨.output, mw, o, wcc⟩ :=
            Or.inr ⟨rfl, rfl, pinv_blkhdr1 hok' hi' hf' hcore hfw, rfl, hcrc⟩
          have := ih _ m'.pos avail P pe ⟨_, hrel', hfo, hmwb, fun _ => hmb⟩ hi' rfl he' hp2
            hf' hF' st c' X hloop
          exact this
        · rw [hrw] at hmw
          simp only [Prod.mk.injEq] at hmw
          obtain ⟨rfl, rfl⟩ := hmw
          have hcc' : (cc != m'.storedCombinedCRC) = false := by
            have h2 := congrArg Machine.State.storedCombinedCRC hcore
            simp only [core] at h2
            rw [hcrc, ← h2]
            exact hcc
          rw [loop_parse_end hr hcc'] at hloop
          simp only [Prod.mk.injEq] at hloop
          obtain ⟨rfl, rfl, rfl⟩ := hloop
          exact Or.inl ⟨rfl, hPe, hmpos.symm.trans hpe'⟩
    · obtain ⟨stage, parser, out, cc⟩ := c
      obtain ⟨wstage, wp, wout, wcc⟩ := w
      obtain ⟨hsc, hsw, hpi, hout, hcrc⟩ := hR
      simp only at hsc hsw hpi hout hcrc hinp hpos hend hfail hwb hcb
      subst hsc hsw hout hcrc
      have hb : parser.bsLive < 8 := hcb rfl
      obtain ⟨hc, hsum, hfin, hpart⟩ := fut_out hfut parser.small avail
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · obtain ⟨hq, P', hP, hfut'⟩ := hfin hf
        rw [loop_out_finish hc hf hq] at hloop
        obtain ⟨st', s'', Y, h1, h2⟩ := loop_acc F
          ⟨.parsing, { parser with pc := .blkhdr1 }, (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
          (Output.run parser.small out avail).avail
          (ByteArray.empty ++ (Output.run parser.small out avail).bytes)
        rw [h2, ByteArray.empty_append] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        have hF' : Enough F ⟨.parsing, { parser with pc := .blkhdr1 },
            (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
            (e - pos) := by
          refine Or.inr (Or.inr ⟨rfl, rfl, hb, ?_⟩)
          rcases hF with h | ⟨-, h⟩ | ⟨h, -⟩
          · omega
          · omega
          · cases h
        have := ih ⟨.parsing, { parser with pc := .blkhdr1 },
            (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
          pos (Output.run parser.small out avail).avail P' pe
          ⟨⟨.parsing, { wp with pc := .blkhdr1 }, (Output.run parser.small out avail).state,
              Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩,
            Or.inl ⟨rfl, rfl, hpi, rfl⟩, hfut', hwb, fun h => by cases h⟩ hinp hpos hend hpe
          hfail hF' _ _ _ h1
        rcases this with ⟨hs, hPY, hpp⟩ | ⟨hs, hle, hfull, P'', hPY, hl⟩
        · exact Or.inl ⟨hs, by rw [hP, hPY], hpp⟩
        · refine Or.inr ⟨hs, by rw [ByteArray.size_append]; omega, ?_, P'',
            by rw [hP, hPY, ByteArray.append_assoc], hl⟩
          rcases hfull with ⟨h, hlt⟩ | h
          · left
            rw [hP, ByteArray.size_append, ByteArray.size_append]
            omega
          · exact Or.inr h
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        obtain ⟨hfull, hlt, P', hP, hfut'⟩ := hpart hf'
        rw [loop_out_partial hc hf', ByteArray.empty_append] at hloop
        simp only [Prod.mk.injEq] at hloop
        obtain ⟨rfl, rfl, rfl⟩ := hloop
        refine Or.inr ⟨rfl, hfull.le, Or.inl ⟨hfull, hlt⟩, P', hP, ?_⟩
        refine ⟨⟨.output, wp, (Output.run parser.small out avail).state, cc⟩,
          Or.inr ⟨rfl, rfl, ?_, rfl, rfl⟩, hfut', hwb, fun _ => hb⟩
        subst hpos
        exact hpi

/-- A `BZ2_bzDecompress` call on a live stream ends it with the remaining bytes or answers
`BZ_OK` and keeps `Live`. In the latter case it has filled its room with more to write or
consumed all the offered input with more input to offer. -/
theorem stepAt_live {input : ByteArray} {pos n availOut : Nat} {a : Alloc}
    {c : Decompress.State} {P : ByteArray} {pe : Nat} (hl : Live input pos c P pe)
    (hn : pos + n ≤ input.size) (ha : a.failIn = none) {st : Step}
    {c' : Decompress.State} {a' : Alloc} (h : stepAt c input pos n availOut a = (st, c', a')) :
    (st.status = .streamEnd ∧ st.produced = P) ∨
      (st.status = .ok ∧ st.produced.size ≤ availOut ∧
        (st.produced.size = availOut ∧ availOut < P.size ∨
          st.consumed = n ∧ pos + n < input.size) ∧
        ∃ P', P = st.produced ++ P' ∧ Live input (pos + st.consumed) c' P' pe) := by
  obtain ⟨w, hrel, hfut, hwb, hcb⟩ := hl
  have hstage : c.stage = .parsing ∨ c.stage = .output := by
    rcases hrel with h | h
    · exact Or.inl h.stageC
    · exact Or.inr h.stageC
  obtain ⟨stage, parser, out, cc⟩ := c
  have he : min (pos + n) input.size = pos + n := Nat.min_eq_left hn
  simp only at hstage hcb
  rcases hlp : loop (2 * (min (pos + n) input.size - pos) + 4)
    ⟨stage, { parser with inp := input, pos := pos, inEnd := min (pos + n) input.size, alloc := a },
      out, cc⟩ availOut ByteArray.empty with ⟨status, s₂, produced⟩
  have hstep' : (Step.mk status (s₂.parser.pos - pos) produced s₂.parser.alloc.live,
      State.mk s₂.stage
        { s₂.parser with inp := .empty, pos := 0, inEnd := 0, alloc := {} } s₂.out
        s₂.combinedCrc, s₂.parser.alloc) = (st, c', a') := by
    rw [← h]
    rcases hstage with h | h <;> subst h <;> simp only [stepAt, hlp]
  simp only [Prod.mk.injEq] at hstep'
  obtain ⟨rfl, rfl, rfl⟩ := hstep'
  rw [he] at hlp
  have hfr := loop_frame _ _ _ _ _ _ _ hlp (by simp only; omega) (by simpa using ha)
  simp only at hfr
  obtain ⟨-, -, h3, -, -⟩ := hfr
  have hrel' : Rel input pos
      ⟨stage, { parser with inp := input, pos := pos, inEnd := pos + n, alloc := a }, out, cc⟩ w :=
    Rel.window hrel rfl rfl rfl ⟨input, pos, pos + n, a, rfl⟩
  have hsz : pos + (s₂.parser.pos - pos) = s₂.parser.pos := by omega
  have := loop_live input (pos + n) hn (2 * (pos + n - pos) + 4) _ pos availOut P pe
    ⟨w, hrel', hfut, hwb, hcb⟩ rfl rfl rfl (by omega) (by simpa using ha)
    (Or.inl (by omega)) _ _ _ hlp
  rcases this with ⟨hs, hP, -⟩ | ⟨hs, hle, hfull, P', hP, hl'⟩
  · exact Or.inl ⟨hs, hP.symm⟩
  · refine Or.inr ⟨hs, hle, ?_, P', hP, ?_⟩
    · rcases hfull with h | ⟨h, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨by simp only; omega, hlt⟩
    · simp only [hsz]
      obtain ⟨w', hr', hf', hb', hc'⟩ := hl'
      exact ⟨w', Rel.window hr' rfl rfl rfl ⟨ByteArray.empty, 0, 0, {}, rfl⟩, hf', hb', hc'⟩

/-- `stepAt_live` for the call `BZ2_bzRead` makes on its buffer (`bzlib.c:1202`). -/
theorem step_live {input buf : ByteArray} {pos availOut : Nat} {a : Alloc}
    {c : Decompress.State} {P : ByteArray} {pe : Nat} (hl : Live input pos c P pe)
    (hpos : pos ≤ input.size) {tail : List UInt8}
    (hbuf : buf.data.toList ++ tail = input.data.toList.drop pos) (ha : a.failIn = none)
    {st : Step} {c' : Decompress.State} {a' : Alloc}
    (h : Decompress.step c buf availOut a = (st, c', a')) :
    st.status = .streamEnd ∨
      (st.status = .ok ∧ st.produced.size ≤ availOut ∧
        (st.produced.size = availOut ∨ st.consumed = buf.size ∧ pos + buf.size < input.size) ∧
        ∃ P', P = st.produced ++ P' ∧ Live input (pos + st.consumed) c' P' pe) := by
  have hlen : buf.size ≤ input.size - pos := by
    have := congrArg List.length hbuf
    simp only [List.length_append, List.length_drop, Array.length_toList,
      ByteArray.size_data] at this
    omega
  have hext : input.extract pos (pos + buf.size) = buf := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left, ← hbuf]
    exact List.take_left' (by simp)
  have hstep : stepAt c input pos buf.size availOut a = (st, c', a') := by
    rw [← Window.step_extract c input pos buf.size availOut a (by omega), hext]
    exact h
  rcases stepAt_live hl (by omega) ha hstep with ⟨hs, -⟩ | ⟨hs, hle, hfull, hrest⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hs, hle, hfull.imp_left And.left, hrest⟩

/-! ### `BZ2_bzRead` -/

/-- With no read failure and the stream still to end, the loop of `BZ2_bzRead` ends the stream,
or answers `BZ_OK` with the buffer full (`bzlib.c:1187-1217`). The passes it is given are enough:
each one after the first reads at least a byte of the file. -/
theorem readLoop_live (input data : ByteArray) (len pe : Nat) :
    ∀ (fuel : Nat) (s : ReadState) (pos : Nat) (P : ByteArray),
      At input data pos s.unused s.file → s.alloc.failIn = none → Live input pos s.state P pe →
      s.out.size < len →
      data.size - s.file.pos + (if s.unused.isEmpty then 1 else 2) ≤ fuel →
      (readLoop len fuel s).code = .streamEnd ∨
        ((readLoop len fuel s).code = .ok ∧ (readLoop len fuel s).out.size = len ∧
          ∃ pos' X P', (readLoop len fuel s).out = s.out ++ X ∧ P = X ++ P' ∧
            Live input pos' (readLoop len fuel s).state P' pe ∧
            At input data pos' (readLoop len fuel s).unused (readLoop len fuel s).file) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s pos P _ _ _ _ hfuel
    split at hfuel <;> omega
  | succ fuel ih =>
    intro s pos P hat ha hlive hlt hfuel
    have herr : s.file.ferror = false := hat.error
    obtain ⟨buf, f₁, hrefill, hd, hfa, herr₁, hp, hrest⟩ :=
      refill_spec s.unused s.file hat.failAt hat.error hat.filePos
    have hbuf : buf.data.toList ++ s.file.data.data.toList.drop f₁.pos =
        input.data.toList.drop pos := hrest.trans hat.rest
    -- the pass has read from the file unless it had a buffer already
    have hread : data.size - f₁.pos + 1 ≤ fuel ∨ s.file.data.size ≤ s.file.pos := by
      by_cases hu : s.unused.isEmpty = true
      · rw [ite_eq_left hu] at hfuel
        by_cases hend : s.file.pos < s.file.data.size
        · left
          have hgt : s.file.pos < f₁.pos := by
            have h2 := atEof_preserves_file s.file hat.failAt hat.filePos
            have h3 : (s.file.atEof).1 = false := by
              simp [File.atEof, File.fgetc, File.readLimit, hat.failAt, hend]
            have h4 : refill s.unused s.file =
                (some (s.file.fread maxUnused).1, (s.file.fread maxUnused).2) := by
              rcases hae : s.file.atEof with ⟨eof, f₂⟩
              rw [hae] at h2 h3
              simp only at h2 h3
              subst h2 h3
              have hno : (s.file.fread maxUnused).2.ferror = false := by
                rw [File.ferror, (fread_partition s.file hat.failAt hat.filePos).2.2.1]
                exact hat.error
              simp only [refill, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hae, hno]
            rw [hrefill] at h4
            simp only [Prod.mk.injEq] at h4
            rw [h4.2]
            simp only [File.fread, File.readLimit, hat.failAt, ByteArray.size_extract, maxUnused]
            omega
          rw [hat.data_eq] at hend hp
          omega
        · exact Or.inr (by omega)
      · rw [ite_eq_right hu] at hfuel
        have h4 : refill s.unused s.file = (some s.unused, s.file) := by
          simp [refill, hu]
        rw [hrefill] at h4
        simp only [Prod.mk.injEq] at h4
        left
        rw [h4.2]
        omega
    rcases hst : Decompress.step s.state buf (len - s.out.size) s.alloc with ⟨r, state, alloc⟩
    obtain ⟨hcons, hpos', halloc, -, -⟩ := step_buf hat.pos_le hbuf ha hst
    have hat' : At input data (pos + r.consumed) (buf.extract r.consumed buf.size) f₁ := by
      refine ⟨hd.trans hat.data_eq, hfa, herr₁, by rw [hd]; exact hp, hpos', ?_⟩
      have hx : (buf.extract r.consumed buf.size).data.toList =
          buf.data.toList.drop r.consumed := by
        rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
        exact List.take_of_length_le (by simp)
      rw [hx, hd, ← List.drop_drop, ← hbuf,
        List.drop_append_of_le_length (by simpa using hcons)]
    have heof : (f₁.atEof).2 = f₁ := atEof_preserves_file f₁ hfa (by rw [hd]; exact hp)
    simp only [readLoop, herr, Bool.false_eq_true, ↓reduceIte, hrefill, hst]
    rcases step_live hlive hat.pos_le hbuf ha hst with hs | ⟨hs, hle, hfull, P', hP, hlive'⟩
    · have h1 : (r.status == .ok) = false := by rw [hs]; rfl
      have h2 : (r.status == .streamEnd) = true := by rw [hs]; rfl
      have h3 : (r.status != .ok && r.status != .streamEnd) = false := by rw [hs]; rfl
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact Or.inl (congrArg Code.stream hs)
    · have h1 : (r.status == .ok) = true := by rw [hs]; rfl
      have h2 : (r.status == .streamEnd) = false := by rw [hs]; rfl
      have h3 : (r.status != .ok && r.status != .streamEnd) = false := by rw [hs]; rfl
      have h4 : (if (r.status == .ok) = true then f₁.atEof else (false, f₁)) =
          ((f₁.atEof).1, f₁) := by
        rw [ite_eq_left h1]
        exact Prod.ext rfl heof
      simp only [h3, h4, h2, Bool.false_eq_true, ↓reduceIte]
      -- short of a full buffer, all of it is used and there is more in the file
      have hshort : (s.out ++ r.produced).size < len →
          (buf.extract r.consumed buf.size).isEmpty = true ∧ (f₁.atEof).1 = false ∧
            data.size - f₁.pos + 1 ≤ fuel := by
        intro hsh
        rw [ByteArray.size_append] at hsh
        rcases hfull with h | ⟨hall, hmore⟩
        · omega
        have hu : (buf.extract r.consumed buf.size).isEmpty = true := by
          rw [hall]
          simp [ByteArray.isEmpty]
        have hne : f₁.pos < f₁.data.size := by
          refine Nat.lt_of_not_le fun hge => ?_
          have := congrArg List.length hbuf
          rw [List.length_append, List.length_drop, List.length_drop, ← hd] at this
          simp only [Array.length_toList, ByteArray.size_data] at this
          omega
        refine ⟨hu, by simp [File.atEof, File.fgetc, File.readLimit, hfa, hne], ?_⟩
        rcases hread with h | h
        · exact h
        · have := congrArg List.length hrest
          rw [List.length_append, List.length_append, List.length_drop, List.length_drop] at this
          simp only [Array.length_toList, ByteArray.size_data] at this
          rw [hd] at hne
          rcases hfa' : s.unused.isEmpty with _ | _
          · have h5 : refill s.unused s.file = (some s.unused, s.file) := by simp [refill, hfa']
            rw [hrefill] at h5
            simp only [Prod.mk.injEq] at h5
            rw [h5.2] at hne
            omega
          · have : s.unused.size = 0 := by simpa [ByteArray.isEmpty] using hfa'
            omega
      have hsize : (s.out ++ r.produced).size ≤ len := by
        rw [ByteArray.size_append]
        omega
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨heofv, -⟩, hsh⟩ := hcond
        rw [(hshort hsh).2.1] at heofv
        cases heofv
      split
      · rename_i hfulllen
        rw [beq_iff_eq] at hfulllen
        refine Or.inr ⟨by rw [hs]; rfl, hfulllen, _, r.produced, P', rfl, hP, hlive', hat'⟩
      · rename_i hnotfull
        rw [beq_iff_eq] at hnotfull
        have hsh : (s.out ++ r.produced).size < len := Nat.lt_of_le_of_ne hsize hnotfull
        obtain ⟨hu, -, hfuel'⟩ := hshort hsh
        have := ih (ReadState.mk (.stream r.status) state (buf.extract r.consumed buf.size) f₁
          (s.out ++ r.produced) alloc) _ P' hat' halloc hlive' hsh (by
            rw [ite_eq_left hu]
            exact hfuel')
        rcases this with h | ⟨hok, hsz, pos', X, P'', hout, hP', hl, hat''⟩
        · exact Or.inl h
        · refine Or.inr ⟨hok, hsz, pos', r.produced ++ X, P'', ?_, ?_, hl, hat''⟩
          · rw [hout, ByteArray.append_assoc]
          · rw [hP, hP', ByteArray.append_assoc]

/-- With no read failure and the stream still to end, a `BZ2_bzRead` of a positive size answers
`BZ_STREAM_END`, or `BZ_OK` with that many bytes (`bzlib.c:1214-1215`) and a handle that has
the rest of the stream still to end. -/
theorem read_live {input data : ByteArray} {pos pe len : Nat} {h : Handle}
    {c : Decompress.State} {P : ByteArray} (hr : Reading input data pos h c)
    (hl : Live input pos c P pe) (hlen : 0 < len) {alloc : Alloc} (ha : alloc.failIn = none) :
    let r := Stdio.read (some h) true len alloc
    (r.code = some .streamEnd ∧ ∃ h', r.handle = some h') ∨
      (r.code = some .ok ∧ r.value.size = len ∧ r.alloc.failIn = none ∧
        ∃ h' c' pos' P', r.handle = some h' ∧ Reading input data pos' h' c' ∧
          Live input pos' c' P' pe ∧ P = r.value ++ P') := by
  have hcond : (!true || decide ((len : Int) < 0)) = false := by simp
  have h0 : ((len : Int) == 0) = false := by
    rw [beq_eq_false_iff_ne]
    omega
  have hat := hr.here
  have hfuel : data.size - h.file.pos + (if h.unused.isEmpty then 1 else 2) ≤
      h.file.data.size - h.file.pos + 2 := by
    rw [hat.data_eq]
    split <;> omega
  have hrun := readLoop_live input data len pe (h.file.data.size - h.file.pos + 2)
    { code := .ok, state := c, unused := h.unused, file := h.file, out := .empty, alloc }
    pos P hat ha hl hlen hfuel
  have hspec := readLoop_spec input data len (h.file.data.size - h.file.pos + 2)
    { code := .ok, state := c, unused := h.unused, file := h.file, out := .empty, alloc }
    pos hat ha
  dsimp only
  unfold Stdio.read
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hr.strm, h0, Int.toNat_natCast, setErr,
    Option.map_some, Option.some.injEq]
  generalize readLoop len (h.file.data.size - h.file.pos + 2)
    { code := .ok, state := c, unused := h.unused, file := h.file, out := .empty, alloc } = s
    at hrun hspec ⊢
  rcases hrun with hc | ⟨hc, hsize, pos', X, P', hout, hP, hl', hat'⟩
  · exact Or.inl ⟨hc, _, rfl⟩
  · have hv : (s.code == .ok || s.code == .streamEnd) = true := by rw [hc]; rfl
    have hX : s.out = X := by rw [hout, ByteArray.empty_append]
    obtain ⟨-, -, -, -, ha', -⟩ := hspec.ok hc
    simp only [hv, ↓reduceIte]
    refine Or.inr ⟨hc, hsize, ha', _, s.state, pos', P', rfl, ⟨rfl, hat'⟩, hl', ?_⟩
    rw [hX]
    exact hP

/-! ### The start -/

/-- A stream that the one-shot decoder reads is still to end, for the decompressor that Init
makes, at the start of the input. -/
theorem live_start (small : Bool) (input out : ByteArray) (used : Nat)
    (h : decompressStream input = .ok (out, used)) :
    Live input 0 ⟨.parsing, Machine.State.init small, Output.State.empty, 0⟩ out used :=
  ⟨_, Bzip2.Proofs.StreamInvariance.Chunks.Run.rel_init small input,
    Accept.Run.whole_ends small input out used h, Nat.zero_lt_succ _, fun hs => by cases hs⟩

end Bzip2.Proofs.Stdio.Progress
