import Bzip2.Proofs.StreamInvariance.Chunks.Relation
import Bzip2.Proofs.StreamInvariance.Chunks.Frame
import Bzip2.Proofs.Rle.Split

/-!
# Stream invariance: a parse pass of a chunked call, against the one that has all the input

A pass of the loop that parses, in a call that is offered the window `[pos, e)` of `input`, is
compared with the pass the decompressor that has all the input makes from a state that the
parse is cut at (`Relation.PInv`):
* if it runs out of input (`parse_need`), the call is over, and the next call goes on from the
  state it left, which `PInv` relates to the same state of the other decompressor
  (`Resume.run_resume`);
* if it ends any other way (`parse_done`), the parse with all the input ends the same way, in a
  state that differs from the call's only in what a parse does not read, and in the end of the
  window (`Resume.run_extend`, `Resume.run_core`).
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Pass

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume
  Bzip2.Proofs.StreamInvariance.Chunks.Relation

/-- The parser of a call, with the window of the call installed, is `cp` with the window and the
allocator of the call, so a state `ParserOk` at its label is `ParserOk` as the call has it. -/
theorem install_ok {input : ByteArray} {pos e : Nat} {ci wp : Machine.State}
    (hI : PInv input pos ci wp) (hinp : ci.inp = input) (hpos : ci.pos = pos)
    (hend : ci.inEnd = e) : ParserOk ci ci.pc := by
  have h := parserOk_win hI.ok input pos e ci.alloc
  have heq : ({ win (norm input pos ci) input pos e with alloc := ci.alloc } : Machine.State) =
      ci := by
    cases ci
    simp only [norm, win] at *
    subst hinp hpos hend
    rfl
  rw [heq] at h
  exact h

/-- A state that has the window of the call installed is that window installed on it. -/
theorem win_self {input : ByteArray} {pos e : Nat} {ci : Machine.State} (hinp : ci.inp = input)
    (hpos : ci.pos = pos) (hend : ci.inEnd = e) : win ci input pos e = ci := by
  cases ci
  simp only [win] at *
  subst hinp hpos hend
  rfl

/-- The state of the parser that a call leaves, as `norm` sees it, with the window moved to `pos`
and no allocator, and its core are what `norm` makes of it. -/
theorem core_norm {input : ByteArray} {x : Machine.State} (hx : x.inp = input) :
    core (norm input x.pos x) = core { x with inEnd := input.size } := by
  simp only [core, norm, win, hx]

/-- The parser a call leaves is related to the other decompressor's parser, when the parse from
it with all the input ends as the other's does. -/
theorem pinv_of_view {input : ByteArray} {m' wp : Machine.State} (hok : ParserOk m' m'.pc)
    (hin : m'.inp = input) (hf : m'.alloc.failIn = none)
    (hv : view { m' with inEnd := input.size } = view wp) (hw : wp.alloc.failIn = none) :
    PInv input m'.pos m' wp := by
  refine ⟨parserOk_win hok input m'.pos input.size {}, ?_, hw⟩
  rw [← hv]
  exact view_of_core (core_norm hin) rfl hf

/-- A parse pass of a call that runs out of input leaves a parser from which the parse with all
the input ends as it did from the parser it started from. -/
theorem parse_need {input : ByteArray} {pos e : Nat} {ci wp : Machine.State}
    (hI : PInv input pos ci wp) (hinp : ci.inp = input) (hpos : ci.pos = pos)
    (hend : ci.inEnd = e) (hpe : pos ≤ e) (he : e ≤ input.size)
    (hfail : ci.alloc.failIn = none) {m' : Machine.State}
    (h : Parser.run ci = (.needInput, m')) :
    m'.inp = input ∧ m'.inEnd = e ∧ m'.pos = e ∧ m'.alloc.failIn = none ∧
      PInv input m'.pos m' wp := by
  have hok := install_ok hI hinp hpos hend
  have hwin := win_self hinp hpos hend
  obtain ⟨hp', hend', hv⟩ := run_resume (input := input) (p := pos) (e := e) (e' := input.size)
    (m := ci) hok hpe he le_rfl (m' := m') (by rw [hwin]; exact h)
  have hfr := Chunks.Frame.run_frame ci (by omega)
  rw [h] at hfr
  dsimp only at hfr
  have hok' := parserOk_run hok h
  have hf' := (run_core (m₁ := ci) (m₂ := ci) rfl hfail hfail h h).2.2.1
  refine ⟨hfr.1.trans hinp, hend', hp', hf', pinv_of_view hok' (hfr.1.trans hinp) hf' ?_ hI.failIn⟩
  have h1 : view { m' with inEnd := input.size } = view (win ci input pos input.size) := by
    simp only [view]
    rw [hv]
  have h2 : view (win ci input pos input.size) = view (norm input pos ci) :=
    view_of_core (by simp [core, norm, win]) hfail rfl
  rw [h1, h2]
  exact hI.eq

/-- A parse pass of a call that ends any other way than by running out of input: the parse with
all the input ends in the same way and in a state that differs only in what a parse never reads
and in the end of the window. -/
theorem parse_done {input : ByteArray} {pos e : Nat} {ci wp : Machine.State}
    (hI : PInv input pos ci wp) (hinp : ci.inp = input) (hpos : ci.pos = pos)
    (hend : ci.inEnd = e) (hpe : pos ≤ e) (he : e ≤ input.size)
    (hfail : ci.alloc.failIn = none) {ret : Machine.Ret} {m' : Machine.State}
    (h : Parser.run ci = (ret, m')) (hne : ¬ ret.IsNeed) :
    m'.inp = input ∧ m'.inEnd = e ∧ pos ≤ m'.pos ∧ m'.pos ≤ e ∧ m'.alloc.failIn = none ∧
      ParserOk m' m'.pc ∧ ∃ mw, Parser.run wp = (ret, mw) ∧
        core mw = core { m' with inEnd := input.size } ∧ mw.alloc.failIn = none := by
  have hok := install_ok hI hinp hpos hend
  have hwin := win_self hinp hpos hend
  have hx := run_extend (input := input) (p := pos) (e := e) (e' := input.size) (m := ci) hok hpe
    he le_rfl (m' := m') (by rw [hwin]; exact h) hne
  have hfr := Chunks.Frame.run_frame ci (by omega)
  rw [h] at hfr
  dsimp only at hfr
  obtain ⟨hfi, hfe, hfp, hfq⟩ := hfr
  have hf' := (run_core (m₁ := ci) (m₂ := ci) rfl hfail hfail h h).2.2.1
  have hv : view wp = (ret, core { m' with inEnd := input.size }) := by
    rw [← hI.eq, ← view_of_core (m₁ := win ci input pos input.size)
      (by simp [core, norm, win]) hfail rfl]
    simp only [view, hx]
  rcases hw : Parser.run wp with ⟨retw, mw⟩
  simp only [view, hw, Prod.mk.injEq] at hv
  obtain ⟨hr, hc⟩ := hv
  subst hr
  exact ⟨hfi.trans hinp, hfe.trans hend, by omega, by omega, hf', parserOk_run hok h, mw, rfl, hc,
    (run_core (m₁ := wp) (m₂ := wp) rfl hI.failIn hI.failIn hw hw).2.2.1⟩

/-- After a block, the parser a call leaves and the other decompressor's parser, which are at
the end of the same block, are related at the label the next block's magic is read at. -/
theorem pinv_blkhdr1 {input : ByteArray} {m' mw : Machine.State} (hok : ParserOk m' m'.pc)
    (hin : m'.inp = input) (hf : m'.alloc.failIn = none)
    (hc : core mw = core { m' with inEnd := input.size }) (hw : mw.alloc.failIn = none) :
    PInv input m'.pos { m' with pc := .blkhdr1 } { mw with pc := .blkhdr1 } := by
  refine pinv_of_view (parserOk_blkhdr1 hok) hin hf ?_ hw
  exact view_of_core (congrArg (fun x : Machine.State => { x with pc := Machine.Pc.blkhdr1 }) hc.symm)
    hf hw

/-! ### The output stage -/

/-- The bytes of two byte arrays appended are the bytes of the first, then those of the
second. -/
theorem toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  rw [Bzip2.Proofs.Rle.Split.toList_eq, Bzip2.Proofs.Rle.Split.toList_eq,
    Bzip2.Proofs.Rle.Split.toList_eq, ByteArray.data_append, Array.toList_append]

/-- A pass of the output stage that writes the block out, in any room that is enough for it, in
either mode, reports what a pass in any other room that writes it out does, and leaves the CRC
the same. -/
theorem out_finish {o : Output.State} {sc sw : Bool} {availC room : Nat}
    (hc : (Output.run sc o availC).corrupt = false)
    (hf : (Output.run sc o availC).state.finished = true)
    (hroom : (Output.rem o).1.length ≤ room) :
    (Output.run sw o room).corrupt = false ∧ (Output.run sw o room).state.finished = true ∧
      (Output.run sw o room).bytes = (Output.run sc o availC).bytes ∧
      (Output.run sw o room).state.crc = (Output.run sc o availC).state.crc ∧
      (Output.run sw o room).state.storedCrc = (Output.run sc o availC).state.storedCrc ∧
      (Output.run sw o room).avail = room - (Output.rem o).1.length := by
  obtain ⟨h1, h2, h3, -, -, -, -, h8⟩ := Output.run_spec sc o availC hc
  rw [Output.finished_iff, h2] at hf
  obtain ⟨hd, hflag⟩ := Prod.mk.inj hf
  have hcw := Output.corrupt_false_of_flag sw o room hflag
  obtain ⟨g1, g2, g3, g4, -, -, -, g8⟩ := Output.run_spec sw o room hcw
  have htake : (Output.rem o).1.take availC = (Output.rem o).1 :=
    List.take_of_length_le (List.drop_eq_nil_iff.mp hd)
  have htakew : (Output.rem o).1.take room = (Output.rem o).1 := List.take_of_length_le hroom
  refine ⟨hcw, ?_, Single.byteArray_eq ?_, ?_, ?_, ?_⟩
  · rw [Output.finished_iff, g2]
    exact Prod.ext (List.drop_eq_nil_of_le hroom) hflag
  · rw [g1, h1, htake, htakew]
  · rw [g3, h3, htake, htakew]
  · rw [g8, h8]
  · rw [g4]
    omega

/-- A pass of the output stage in a room that is enough to write out what a pass of any other
room has left, after that pass, is the first pass and the other, in the sum of their rooms: it
reports the bytes of both, finishes the block if the second does, and leaves the same CRC and
room. -/
theorem out_transfer {o : Output.State} {sc sw sw₂ : Bool} {availC room₂ : Nat}
    {r₁ r₂ : Output.Result} (h₁ : r₁ = Output.run sc o availC)
    (h₂ : r₂ = Output.run sw₂ r₁.state room₂) (hc₁ : r₁.corrupt = false)
    (hc₂ : r₂.corrupt = false) (hf₂ : r₂.state.finished = true) :
    (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).corrupt = false ∧
      (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).state.finished = true ∧
      (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).bytes =
        r₁.bytes ++ r₂.bytes ∧
      (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).state.crc = r₂.state.crc ∧
      (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).state.storedCrc =
        r₂.state.storedCrc ∧
      (Output.run sw o (room₂ + min availC (Output.rem o).1.length)).avail = r₂.avail := by
  subst h₁
  obtain ⟨a1, a2, a3, -, -, -, -, a8⟩ := Output.run_spec sc o availC hc₁
  subst h₂
  obtain ⟨b1, b2, b3, b4, -, -, -, b8⟩ := Output.run_spec sw₂ _ room₂ hc₂
  rw [a2] at b1 b2 b3 b4
  rw [Output.finished_iff, b2] at hf₂
  obtain ⟨hd, hflag⟩ := Prod.mk.inj hf₂
  simp only at hd hflag
  have hcw := Output.corrupt_false_of_flag sw o (room₂ + min availC (Output.rem o).1.length) hflag
  obtain ⟨c1, c2, c3, c4, -, -, -, c8⟩ := Output.run_spec sw o _ hcw
  have hF1 : (Output.rem o).1.take (room₂ + min availC (Output.rem o).1.length) =
      (Output.rem o).1.take availC ++ ((Output.rem o).1.drop availC).take room₂ := by
    by_cases hl : availC ≤ (Output.rem o).1.length
    · rw [Nat.min_eq_left hl, Nat.add_comm, List.take_add]
    · have hl' : (Output.rem o).1.length ≤ availC := by omega
      rw [Nat.min_eq_right hl', List.drop_eq_nil_of_le hl', List.take_nil, List.append_nil,
        List.take_of_length_le hl', List.take_of_length_le (by omega)]
  have hF2 : (Output.rem o).1.drop (room₂ + min availC (Output.rem o).1.length) =
      ((Output.rem o).1.drop availC).drop room₂ := by
    by_cases hl : availC ≤ (Output.rem o).1.length
    · rw [Nat.min_eq_left hl, Nat.add_comm, ← List.drop_drop]
    · have hl' : (Output.rem o).1.length ≤ availC := by omega
      rw [Nat.min_eq_right hl', List.drop_eq_nil_of_le hl', List.drop_nil,
        List.drop_eq_nil_of_le (by omega)]
  refine ⟨hcw, ?_, Single.byteArray_eq ?_, ?_, ?_, ?_⟩
  · rw [Output.finished_iff, c2, hF2]
    exact Prod.ext hd hflag
  · rw [c1, hF1, toList_append, a1, b1]
  · rw [c3, hF1, List.foldl_append, b3, a3]
  · rw [c8, b8, a8]
  · rw [c4, b4]
    simp only [List.length_drop]
    omega

/-! ### The loop on a decompressor that parses -/

/-- The block that a parsing decompressor holds is not used by the passes that follow: a loop
that ends the stream still ends it, in a state with the same parser, when the block is
another. -/
theorem loop_cont {k : Nat} {p : Machine.State} {o₁ o₂ : Output.State} {cc : UInt32} {av : Nat}
    {s' : State} {X : ByteArray}
    (h : loop k ⟨.parsing, p, o₁, cc⟩ av ByteArray.empty = (.streamEnd, s', X))
    (B : ByteArray) :
    ∃ s'', loop k ⟨.parsing, p, o₂, cc⟩ av B = (.streamEnd, s'', B ++ X) ∧
      s''.parser = s'.parser := by
  cases k with
  | zero => simp [loop] at h
  | succ k =>
    rcases hr : Parser.run p with ⟨ret, m'⟩
    cases ret with
    | needInput => rw [loop_parse_need hr] at h; simp at h
    | block o =>
      rw [loop_parse_block hr] at h
      obtain ⟨st, s₃, Y, h1, h2⟩ := loop_acc k ⟨.output, m', o, cc⟩ av B
      rw [h] at h1
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl⟩ := h1
      exact ⟨_, by rw [loop_parse_block hr]; exact h2, rfl⟩
    | streamEnd =>
      by_cases hc : (cc != m'.storedCombinedCRC) = true
      · rw [loop_parse_endBad hr hc] at h; simp at h
      · have hc' : (cc != m'.storedCombinedCRC) = false := by simpa using hc
        rw [loop_parse_end hr hc'] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨⟨.idle, m', o₂, cc⟩, by rw [loop_parse_end hr hc', ByteArray.append_empty], rfl⟩
    | dataError => rw [loop_parse_dataError hr] at h; simp at h
    | dataErrorMagic => rw [loop_parse_dataErrorMagic hr] at h; simp at h
    | memError => rw [loop_parse_memError hr] at h; simp at h

/-- A loop that ends the stream in a pass of the output stage had that pass write the block out
without finding it corrupt and with the right CRC, and went on to end the stream. -/
theorem out_inv {k : Nat} {parser : Machine.State} {out : Output.State} {cc : UInt32}
    {avail : Nat} {p : ByteArray} {s' : State} {P : ByteArray}
    (h : loop (k + 1) ⟨.output, parser, out, cc⟩ avail p = (.streamEnd, s', P)) :
    (Output.run parser.small out avail).corrupt = false ∧
      (Output.run parser.small out avail).state.finished = true ∧
      (Crc.finalise (Output.run parser.small out avail).state.crc !=
        (Output.run parser.small out avail).state.storedCrc) = false ∧
      loop k ⟨.parsing, { parser with pc := .blkhdr1 },
          (Output.run parser.small out avail).state,
          Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
        (Output.run parser.small out avail).avail
        (p ++ (Output.run parser.small out avail).bytes) = (.streamEnd, s', P) := by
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
      exact ⟨hc', hf, hq', h⟩
  · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
    rw [loop_out_partial hc' hf'] at h; simp at h

/-! ### What the decompressor that has all the input does -/

/-- The decompressor that has all the input, parsing a block, goes on to write it. -/
theorem fut_parse_block {wp mw : Machine.State} {out o : Output.State} {cc : UInt32}
    {P : ByteArray} {pe : Nat} (hr : Parser.run wp = (.block o, mw))
    (h : Fut ⟨.output, mw, o, cc⟩ P pe) : Fut ⟨.parsing, wp, out, cc⟩ P pe := by
  obtain ⟨fuel, room, s', h, hp⟩ := h
  exact ⟨fuel + 1, room, s', by rw [loop_parse_block hr]; exact h, hp⟩

/-- The decompressor that has all the input, parsing the end of the stream with the right combined
CRC, ends it. -/
theorem fut_parse_end {wp mw : Machine.State} {out : Output.State} {cc : UInt32} {pe : Nat}
    (hr : Parser.run wp = (.streamEnd, mw)) (hc : (cc != mw.storedCombinedCRC) = false)
    (hp : mw.pos = pe) : Fut ⟨.parsing, wp, out, cc⟩ ByteArray.empty pe :=
  ⟨1, 0, _, loop_parse_end (fuel := 0) hr hc, hp⟩

/-- The decompressor that has all the input, writing a block that a pass of the other has
written out, goes on as the other does. -/
theorem fut_out_finish {mw : Machine.State} {o o' : Output.State} {cc : UInt32} {sc : Bool}
    {availC : Nat} {P' : ByteArray} {pe : Nat}
    (hc : (Output.run sc o availC).corrupt = false)
    (hf : (Output.run sc o availC).state.finished = true)
    (hq : (Crc.finalise (Output.run sc o availC).state.crc !=
      (Output.run sc o availC).state.storedCrc) = false)
    (hfut : Fut ⟨.parsing, { mw with pc := .blkhdr1 }, o',
      Crc.combine cc (Crc.finalise (Output.run sc o availC).state.crc)⟩ P' pe) :
    Fut ⟨.output, mw, o, cc⟩ ((Output.run sc o availC).bytes ++ P') pe := by
  obtain ⟨fuel, room₂, s', h, hp⟩ := hfut
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := out_finish (sw := mw.small) (availC := availC)
    (room := room₂ + (Output.rem o).1.length) hc hf (Nat.le_add_left _ _)
  have hq' : (Crc.finalise (Output.run mw.small o (room₂ + (Output.rem o).1.length)).state.crc !=
      (Output.run mw.small o (room₂ + (Output.rem o).1.length)).state.storedCrc) = false := by
    rw [g4, g5]; exact hq
  obtain ⟨s'', h'', hpar⟩ := loop_cont (o₂ := (Output.run mw.small o
    (room₂ + (Output.rem o).1.length)).state) h
    (Output.run mw.small o (room₂ + (Output.rem o).1.length)).bytes
  refine ⟨fuel + 1, room₂ + (Output.rem o).1.length, s'', ?_, by rw [hpar]; exact hp⟩
  rw [loop_out_finish g1 g2 hq', g6, g4, Nat.add_sub_cancel, ByteArray.empty_append, g3]
  rw [g3] at h''
  exact h''

/-- A loop that ends the stream, from any `produced`, is the loop from `ByteArray.empty` with the
bytes it reports after `produced`. -/
theorem loop_strip {k : Nat} {s : State} {av : Nat} {p : ByteArray} {s' : State} {P : ByteArray}
    (h : loop k s av p = (.streamEnd, s', P)) :
    ∃ X, loop k s av ByteArray.empty = (.streamEnd, s', X) ∧ P = p ++ X := by
  obtain ⟨st, s₃, X, h1, h2⟩ := loop_acc k s av p
  rw [h2] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨X, h1, rfl⟩

/-- The decompressor that has all the input, writing a block that a pass of the other has left
unfinished, ends the stream with the bytes of that pass and the rest, if it ends the stream from
the state the pass left. -/
theorem fut_out_partial {mw : Machine.State} {o : Output.State} {cc : UInt32} {sc : Bool}
    {availC : Nat} {P₂ : ByteArray} {pe : Nat}
    (hc : (Output.run sc o availC).corrupt = false)
    (hfut : Fut ⟨.output, mw, (Output.run sc o availC).state, cc⟩ P₂ pe) :
    Fut ⟨.output, mw, o, cc⟩ ((Output.run sc o availC).bytes ++ P₂) pe := by
  obtain ⟨fuel, room₂, s', h, hp⟩ := hfut
  cases fuel with
  | zero => simp [loop] at h
  | succ k =>
    obtain ⟨hc₂, hf₂, hq₂, hk⟩ := out_inv h
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := out_transfer (sc := sc) (sw := mw.small)
      (sw₂ := mw.small) (availC := availC) (room₂ := room₂) rfl rfl hc hc₂ hf₂
    have hq : (Crc.finalise (Output.run mw.small o
        (room₂ + min availC (Output.rem o).1.length)).state.crc !=
        (Output.run mw.small o (room₂ + min availC (Output.rem o).1.length)).state.storedCrc) =
        false := by
      rw [g4, g5]; exact hq₂
    obtain ⟨X, hX, hP⟩ := loop_strip hk
    obtain ⟨s'', h'', hpar⟩ := loop_cont (o₂ := (Output.run mw.small o
      (room₂ + min availC (Output.rem o).1.length)).state) hX
      (ByteArray.empty ++ (Output.run mw.small o
        (room₂ + min availC (Output.rem o).1.length)).bytes)
    refine ⟨k + 1, room₂ + min availC (Output.rem o).1.length, s'', ?_, by rw [hpar]; exact hp⟩
    rw [loop_out_finish g1 g2 hq, g6, g4, h'', hP, g3]
    simp only [ByteArray.empty_append, ByteArray.append_assoc]

end Bzip2.Proofs.StreamInvariance.Chunks.Pass
