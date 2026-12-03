import Bzip2.Proofs.StreamInvariance.Whole
import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.StreamInvariance.Single

/-!
# Stream invariance: a chunked decompressor against one that has all the input (the relation)

The decompressor that has all its input (`Whole.whole`) is one `Decompress.loop` that parses
with the whole of `input` as its window and writes each block with room enough. A chunked
decompressor `c`, between two passes of a call, is at the same point of the stream as such a
decompressor `w`: `Rel`. The parser of `c` and the parser of `w` need not be in the same state,
because `c`'s may have taken only the first bytes of what `w`'s parse is to take, and stopped
there for more input: what is required is that the parse from `c`'s state, offered all the input,
ends as the parse from `w`'s state does (`PInv`, through `view`). The output stages agree on what
is left to write (`RelO`: the same output state, the one that `w` has not begun to write being
moved forward to where `c`'s is, see `Chunks.Pass`).

`Fut w P pe` says that the loop on `w` ends the stream with the bytes `P` and its parser at byte
`pe`; `Goal` says it of every `w` that `c` is related to.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Relation

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume

/-! ### The parsers -/

/-- The parser `cp`, which goes on at byte `pos` of `input`, as a call that is offered all of
`input` from there on has it: the whole buffer, the window to its end, no allocator (which a
parse never reads, `core`). -/
def norm (input : ByteArray) (pos : Nat) (cp : Machine.State) : Machine.State :=
  { win cp input pos input.size with alloc := {} }

/-- How a call of the parser on `m` ends, up to what a parse never reads. -/
def view (m : Machine.State) : Machine.Ret × Machine.State :=
  ((Parser.run m).1, core (Parser.run m).2)

/-- Two parser states that differ only in what a parse never reads, and in neither of which an
allocation is to fail, are called alike. -/
theorem view_of_core {m₁ m₂ : Machine.State} (h : core m₁ = core m₂)
    (a₁ : m₁.alloc.failIn = none) (a₂ : m₂.alloc.failIn = none) : view m₁ = view m₂ := by
  rcases h₁ : Parser.run m₁ with ⟨r₁, n₁⟩
  rcases h₂ : Parser.run m₂ with ⟨r₂, n₂⟩
  obtain ⟨hr, hc, -, -⟩ := run_core h a₁ a₂ h₁ h₂
  simp only [view, h₁, h₂, hr, hc]

/-- What relates the parser `cp` of a chunked decompressor, which goes on at byte `pos` of
`input`, and the parser `wp` of one that has all the input: `cp` is a state the parse is cut
at (`ParserOk`), and a parse with all the input from it ends as the parse from `wp` does. -/
structure PInv (input : ByteArray) (pos : Nat) (cp wp : Machine.State) : Prop where
  /-- `cp` is a state that the parse can resume from. -/
  ok : ParserOk (norm input pos cp) cp.pc
  /-- The parses from `cp` with all the input and from `wp` end alike. -/
  eq : view (norm input pos cp) = view wp
  /-- No allocation of `wp` is to fail. -/
  failIn : wp.alloc.failIn = none

/-! ### The decompressors -/

/-- The chunked decompressor `c`, which goes on at byte `pos` of `input`, and the decompressor
`w` that has all the input, are both parsing, in states that end the parse alike, with the same
combined CRC. -/
structure RelP (input : ByteArray) (pos : Nat) (c w : State) : Prop where
  /-- `c` is parsing. -/
  stageC : c.stage = .parsing
  /-- `w` is parsing. -/
  stageW : w.stage = .parsing
  /-- The parsers. -/
  parser : PInv input pos c.parser w.parser
  /-- The combined CRCs of the blocks written so far. -/
  crc : c.combinedCrc = w.combinedCrc

/-- The chunked decompressor `c`, which goes on at byte `pos` of `input`, and the decompressor
`w` that has all the input, are both writing out the same block, from the same state, and the
parse that follows is the same. -/
structure RelO (input : ByteArray) (pos : Nat) (c w : State) : Prop where
  /-- `c` is writing a block. -/
  stageC : c.stage = .output
  /-- `w` is writing a block. -/
  stageW : w.stage = .output
  /-- The parsers, as `Decompress.loop` leaves them for the next block. -/
  parser : PInv input pos { c.parser with pc := .blkhdr1 } { w.parser with pc := .blkhdr1 }
  /-- The block being written. -/
  out : c.out = w.out
  /-- The combined CRCs of the blocks written so far. -/
  crc : c.combinedCrc = w.combinedCrc

/-- The two decompressors are at the same point of the stream. -/
def Rel (input : ByteArray) (pos : Nat) (c w : State) : Prop :=
  RelP input pos c w ∨ RelO input pos c w

/-- The decompressor `w`, run by `Decompress.loop` with some fuel and some room, ends the stream
with the bytes `P` and its parser at byte `pe`. -/
def Fut (w : State) (P : ByteArray) (pe : Nat) : Prop :=
  ∃ (fuel room : Nat) (s' : State),
    loop fuel w room ByteArray.empty = (.streamEnd, s', P) ∧ s'.parser.pos = pe

/-- Every decompressor that has all the input and that `c` is related to ends the stream with
the bytes `P`, its parser at byte `pe`. -/
def Goal (input : ByteArray) (c : State) (pos : Nat) (P : ByteArray) (pe : Nat) : Prop :=
  ∀ w, Rel input pos c w → Fut w P pe

/-! ### The passes of the loop -/

/-- A parse pass that runs out of input ends the call with `BZ_OK`. -/
theorem loop_parse_need {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.needInput, m')) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p = (.ok, ⟨.parsing, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h]

/-- A parse pass that ends with a block goes on to write it. -/
theorem loop_parse_block {fuel : Nat} {parser m' : Machine.State} {out o : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.block o, m')) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      loop fuel ⟨.output, m', o, cc⟩ avail p := by
  rw [loop.eq_2]
  simp [h]

/-- A parse pass that ends the stream, when the combined CRC is the stored one, ends the call
with `BZ_STREAM_END`. -/
theorem loop_parse_end {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.streamEnd, m'))
    (hc : (cc != m'.storedCombinedCRC) = false) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      (.streamEnd, ⟨.idle, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h, hc]

/-- A parse pass that ends the stream, when the combined CRC is not the stored one, ends the
call with `BZ_DATA_ERROR`. -/
theorem loop_parse_endBad {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.streamEnd, m'))
    (hc : (cc != m'.storedCombinedCRC) = true) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      (.dataError, ⟨.idle, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h, hc]

/-- A parse pass that ends with `BZ_DATA_ERROR` ends the call with it. -/
theorem loop_parse_dataError {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.dataError, m')) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      (.dataError, ⟨.halted .dataError, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h, State.halt]

/-- A parse pass that ends with `BZ_DATA_ERROR_MAGIC` ends the call with it. -/
theorem loop_parse_dataErrorMagic {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.dataErrorMagic, m')) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      (.dataErrorMagic, ⟨.halted .dataErrorMagic, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h, State.halt]

/-- A parse pass that ends with `BZ_MEM_ERROR` ends the call with it. -/
theorem loop_parse_memError {fuel : Nat} {parser m' : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray} (h : Parser.run parser = (.memError, m')) :
    loop (fuel + 1) ⟨.parsing, parser, out, cc⟩ avail p =
      (.memError, ⟨.halted .memError, m', out, cc⟩, p) := by
  rw [loop.eq_2]
  simp [h, State.halt]

/-- An output pass that finds the block corrupt ends the call with `BZ_DATA_ERROR`. -/
theorem loop_out_corrupt {fuel : Nat} {parser : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray}
    (h : (Output.run parser.small out avail).corrupt = true) :
    loop (fuel + 1) ⟨.output, parser, out, cc⟩ avail p =
      (.dataError, ⟨.halted .dataError, parser, (Output.run parser.small out avail).state, cc⟩,
        p ++ (Output.run parser.small out avail).bytes) := by
  rw [loop.eq_2]
  simp [h, State.halt]

/-- An output pass that finishes the block but finds a wrong CRC ends the call with
`BZ_DATA_ERROR`. -/
theorem loop_out_crc {fuel : Nat} {parser : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray}
    (hc : (Output.run parser.small out avail).corrupt = false)
    (hf : (Output.run parser.small out avail).state.finished = true)
    (hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
      (Output.run parser.small out avail).state.storedCrc) = true) :
    loop (fuel + 1) ⟨.output, parser, out, cc⟩ avail p =
      (.dataError, ⟨.halted .dataError, parser, (Output.run parser.small out avail).state, cc⟩,
        p ++ (Output.run parser.small out avail).bytes) := by
  rw [loop.eq_2]
  simp [hc, hf, hq, State.halt]

/-- An output pass that finishes the block, with the right CRC, goes on to parse the next. -/
theorem loop_out_finish {fuel : Nat} {parser : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray}
    (hc : (Output.run parser.small out avail).corrupt = false)
    (hf : (Output.run parser.small out avail).state.finished = true)
    (hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
      (Output.run parser.small out avail).state.storedCrc) = false) :
    loop (fuel + 1) ⟨.output, parser, out, cc⟩ avail p =
      loop fuel
        ⟨.parsing, { parser with pc := .blkhdr1 }, (Output.run parser.small out avail).state,
          Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
        (Output.run parser.small out avail).avail
        (p ++ (Output.run parser.small out avail).bytes) := by
  rw [loop.eq_2]
  simp [hc, hf, hq]

/-- An output pass that leaves the block unfinished ends the call with `BZ_OK`. -/
theorem loop_out_partial {fuel : Nat} {parser : Machine.State} {out : Output.State}
    {cc : UInt32} {avail : Nat} {p : ByteArray}
    (hc : (Output.run parser.small out avail).corrupt = false)
    (hf : (Output.run parser.small out avail).state.finished = false) :
    loop (fuel + 1) ⟨.output, parser, out, cc⟩ avail p =
      (.ok, ⟨.output, parser, (Output.run parser.small out avail).state, cc⟩,
        p ++ (Output.run parser.small out avail).bytes) := by
  rw [loop.eq_2]
  simp [hc, hf]

/-- The bytes a loop reports are those it has reported so far and those it reports from now on:
the loop from `produced = p` is the loop from `ByteArray.empty`, with `p` in front. -/
theorem loop_acc (fuel : Nat) :
    ∀ (s : State) (avail : Nat) (p : ByteArray),
      ∃ (st : Status) (s' : State) (X : ByteArray),
        loop fuel s avail ByteArray.empty = (st, s', X) ∧
          loop fuel s avail p = (st, s', p ++ X) := by
  induction fuel with
  | zero => intro s avail p; exact ⟨.ok, s, ByteArray.empty, rfl, by simp [loop]⟩
  | succ fuel ih =>
    intro ⟨stage, parser, out, cc⟩ avail p
    cases stage with
    | halted status =>
      exact ⟨status, ⟨.halted status, parser, out, cc⟩, ByteArray.empty, by simp [loop],
        by simp [loop]⟩
    | idle =>
      exact ⟨.sequenceError, ⟨.idle, parser, out, cc⟩, ByteArray.empty, by simp [loop],
        by simp [loop]⟩
    | parsing =>
      rcases hr : Parser.run parser with ⟨ret, m'⟩
      cases ret with
      | block o =>
        rw [loop_parse_block hr, loop_parse_block hr]
        exact ih _ avail p
      | needInput =>
        exact ⟨.ok, ⟨.parsing, m', out, cc⟩, ByteArray.empty, loop_parse_need hr,
          by rw [loop_parse_need hr, ByteArray.append_empty]⟩
      | streamEnd =>
        by_cases hc : (cc != m'.storedCombinedCRC) = true
        · exact ⟨.dataError, ⟨.idle, m', out, cc⟩, ByteArray.empty, loop_parse_endBad hr hc,
            by rw [loop_parse_endBad hr hc, ByteArray.append_empty]⟩
        · have hc' : (cc != m'.storedCombinedCRC) = false := by simpa using hc
          exact ⟨.streamEnd, ⟨.idle, m', out, cc⟩, ByteArray.empty, loop_parse_end hr hc',
            by rw [loop_parse_end hr hc', ByteArray.append_empty]⟩
      | dataError =>
        exact ⟨.dataError, ⟨.halted .dataError, m', out, cc⟩, ByteArray.empty,
          loop_parse_dataError hr, by rw [loop_parse_dataError hr, ByteArray.append_empty]⟩
      | dataErrorMagic =>
        exact ⟨.dataErrorMagic, ⟨.halted .dataErrorMagic, m', out, cc⟩, ByteArray.empty,
          loop_parse_dataErrorMagic hr,
          by rw [loop_parse_dataErrorMagic hr, ByteArray.append_empty]⟩
      | memError =>
        exact ⟨.memError, ⟨.halted .memError, m', out, cc⟩, ByteArray.empty,
          loop_parse_memError hr, by rw [loop_parse_memError hr, ByteArray.append_empty]⟩
    | output =>
      by_cases hc : (Output.run parser.small out avail).corrupt = true
      · exact ⟨_, _, _, loop_out_corrupt hc,
          by rw [loop_out_corrupt hc, ByteArray.empty_append]⟩
      have hc' : (Output.run parser.small out avail).corrupt = false := by simpa using hc
      by_cases hf : (Output.run parser.small out avail).state.finished = true
      · by_cases hq : (Crc.finalise (Output.run parser.small out avail).state.crc !=
            (Output.run parser.small out avail).state.storedCrc) = true
        · exact ⟨_, _, _, loop_out_crc hc' hf hq,
            by rw [loop_out_crc hc' hf hq, ByteArray.empty_append]⟩
        · have hq' : (Crc.finalise (Output.run parser.small out avail).state.crc !=
              (Output.run parser.small out avail).state.storedCrc) = false := by simpa using hq
          rw [loop_out_finish hc' hf hq', loop_out_finish hc' hf hq']
          obtain ⟨st, s', X, h1, h2⟩ := ih ⟨.parsing, { parser with pc := .blkhdr1 },
            (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
            (Output.run parser.small out avail).avail
            (ByteArray.empty ++ (Output.run parser.small out avail).bytes)
          obtain ⟨st', s'', X', h1', h2'⟩ := ih ⟨.parsing, { parser with pc := .blkhdr1 },
            (Output.run parser.small out avail).state,
            Crc.combine cc (Crc.finalise (Output.run parser.small out avail).state.crc)⟩
            (Output.run parser.small out avail).avail
            (p ++ (Output.run parser.small out avail).bytes)
          rw [h1] at h1'
          simp only [Prod.mk.injEq] at h1'
          obtain ⟨rfl, rfl, rfl⟩ := h1'
          refine ⟨st, s', _, h2, ?_⟩
          rw [h2', ByteArray.empty_append, ByteArray.append_assoc]
      · have hf' : (Output.run parser.small out avail).state.finished = false := by simpa using hf
        exact ⟨_, _, _, loop_out_partial hc' hf',
          by rw [loop_out_partial hc' hf', ByteArray.empty_append]⟩

end Bzip2.Proofs.StreamInvariance.Chunks.Relation
