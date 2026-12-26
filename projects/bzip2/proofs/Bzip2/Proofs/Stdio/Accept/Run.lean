import Bzip2.Proofs.Stdio.Accept.Block
import Bzip2.Proofs.Stdio.Accept.Symbols
import Bzip2.Proofs.StreamInvariance.Chunks.Run

/-!
# Stdio proofs: a stream that the one-shot decoder reads, the streaming decoder reads

`StreamInvariance.Single.single_ref` says that the loop of `BZ2_bzDecompress` on a decompressor
that has all its input, when it ends in `BZ_STREAM_END`, gives what `decompressStream` gives.
`whole_ends` is the other direction: when `decompressStream` succeeds, that loop does end in
`BZ_STREAM_END`, with the same bytes and the same end. The parser reaches the blocks and the end
of the stream that `decode` reads (`Accept.Ends`, `Accept.Block`, `Accept.Symbols`), and the
output stage writes each block out with the CRC that is stored (`bzlib.c:824-831`).
-/

namespace Bzip2.Proofs.Stdio.Accept.Run

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Stream
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Header
  Bzip2.Proofs.StreamInvariance.Chunks.Relation Bzip2.Proofs.StreamInvariance.Chunks.Pass
  Bzip2.Proofs.Stdio.Accept.Bits Bzip2.Proofs.Stdio.Accept.Ends
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)
open Bzip2.Proofs.StreamInvariance.Resume.Ok (ParserOk)

/-! ### Arms run by a call of the parser -/

/-- Arms from a state that the parser can resume from take that many of the passes of `go`, each
at least a bit of the input. -/
theorem go_of_steps {pc pc' : Pc} {m m' : Machine.State} (hP : ParserOk m pc)
    (h : Steps pc m pc' m') :
    ParserOk m' pc' ∧ ∃ k, bits m' + k ≤ bits m ∧
      ∀ f, (Parser.go (f + k) pc).run.run m = (Parser.go f pc').run.run m' := by
  induction h with
  | refl => exact ⟨hP, 0, le_refl _, fun _ => rfl⟩
  | tail _ ha ih =>
    obtain ⟨hP₁, k, hk, hgo⟩ := ih
    obtain ⟨hP₂, hb⟩ := Bzip2.Proofs.StreamInvariance.Resume.Run.arm_step hP₁ ha
    refine ⟨hP₂, k + 1, by omega, fun f => ?_⟩
    rw [show f + (k + 1) = f + 1 + k by omega, hgo,
      Bzip2.Proofs.StreamInvariance.Resume.Run.go_succ]
    rw [show (Parser.arm _).run.run _ = _ from ha]

/-- A call of the parser whose arms reach one that ends it, ends so. -/
theorem run_of_steps {pc : Pc} {m m₁ m' : Machine.State} {ret : Ret} (hP : ParserOk m m.pc)
    (h : Steps m.pc m pc m₁) (hh : Halts pc m₁ ret m') : Parser.run m = (ret, m') := by
  obtain ⟨-, k, hk, hgo⟩ := go_of_steps hP h
  have hbits : bits m = m.bsLive + 8 * (m.inEnd - m.pos) := rfl
  have hg : (Parser.go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).run.run m =
      (.error ret, m') := by
    rw [show m.bsLive + 8 * (m.inEnd - m.pos) + 2 = (bits m - k + 1) + 1 + k by omega, hgo,
      Bzip2.Proofs.StreamInvariance.Resume.Run.go_succ,
      show (Parser.arm pc).run.run m₁ = _ from hh]
  unfold Parser.run
  dsimp only
  rw [hg]

/-! ### The output stage -/

/-- `unRLE` succeeds only on a walk that does not end in a cut-off run, and then writes what the
walk gives. -/
theorem unRLE_inv (tt : Array UInt32) (rnd : Bool) (nb : Nat) :
    ∀ (fuel : Nat) (w : Bzip2.Oracle.Decompress.Block.Walk) (k0 : UInt8) (out : ByteArray)
      (crc : UInt32) (x : ByteArray × UInt32),
      Bzip2.Oracle.Decompress.Block.unRLE tt rnd nb w k0 out crc fuel = .ok x →
      (Bzip2.Proofs.StreamInvariance.Output.tail tt rnd nb w k0).2 = false := by
  intro fuel
  induction fuel with
  | zero => intro w k0 out crc x h; cases h
  | succ fuel ih =>
    intro w k0 out crc x h
    rcases Nat.lt_trichotomy w.used (nb + 1) with hlt | heq | hgt
    · obtain ⟨k', hrun, ht⟩ := Bzip2.Proofs.StreamInvariance.Output.unRLE_pass tt rnd nb fuel w
        k0 out crc (by omega)
      rw [hrun] at h
      have := ih _ _ _ _ _ h
      rw [Bzip2.Proofs.StreamInvariance.Output.tail_of_le _ (by omega), ← ht]
      exact this
    · rw [Bzip2.Proofs.StreamInvariance.Output.tail_of_eq _ heq]
    · rw [Bzip2.Oracle.Decompress.Block.unRLE, ite_eq_right (by simp only [beq_iff_eq]; omega),
        ite_eq_left hgt] at h
      cases h

/-- A block that `Block.output` accepts, the output stage writes out: from `outInit`'s state, some
room takes the whole of it, and the CRC of what is written is the stored one. -/
theorem output_run {hdr : Bzip2.Oracle.Decompress.Header.Header}
    {b : Bzip2.Oracle.Decompress.Symbols.Block} {blk : Bzip2.Oracle.Decompress.Block.Output}
    (h : Bzip2.Oracle.Decompress.Block.output hdr b = .ok blk) (small : Bool) :
    ∃ o, Bzip2.Proofs.StreamInvariance.Symbols.outInit hdr b = .ok o ∧ ∃ avail,
      (Output.run small o avail).corrupt = false ∧
      (Output.run small o avail).state.finished = true ∧
      Crc.finalise (Output.run small o avail).state.crc =
        (Output.run small o avail).state.storedCrc ∧
      Crc.finalise (Output.run small o avail).state.crc = blk.blockCRC := by
  unfold Bzip2.Oracle.Decompress.Block.output at h
  obtain ⟨hp, h⟩ := Bzip2.Proofs.Stdio.Accept.Block.ite_inv h (by intro h; cases h)
  obtain ⟨c, hc, h⟩ := ok_inv h
  obtain ⟨⟨bytes, crc⟩, hun, h⟩ := ok_inv h
  obtain ⟨hcrc, h⟩ := Bzip2.Proofs.Stdio.Accept.Block.ite_inv h (by intro h; cases h)
  have hblk : blk.blockCRC = Crc.finalise crc := by
    cases h
    rfl
  have hstored : Crc.finalise crc = hdr.storedBlockCRC := by simpa using hcrc
  obtain ⟨o, ho⟩ : ∃ o, Bzip2.Proofs.StreamInvariance.Symbols.outInit hdr b = .ok o := by
    rw [Bzip2.Proofs.StreamInvariance.Symbols.outInit_eq, ite_eq_right hp, hc]
    exact ⟨_, rfl⟩
  refine ⟨o, ho, ?_⟩
  rw [Bzip2.Proofs.StreamInvariance.Symbols.outInit_eq, ite_eq_right hp, hc] at ho
  simp only [Except.ok.injEq] at ho
  dsimp only at hun
  have hflag := unRLE_inv _ _ _ _ _ _ _ _ _ hun
  have hrem : (Bzip2.Proofs.StreamInvariance.Output.rem o).2 = false := by
    rw [← ho]
    exact hflag
  have hocrc : o.crc = Crc.init := by rw [← ho]; rfl
  have hosto : o.storedCrc = hdr.storedBlockCRC := by rw [← ho]; rfl
  have hw : ∀ w : Bzip2.Oracle.Decompress.Block.Walk, w.used = 0 →
      1 ≤ (w.next (Bzip2.Oracle.Decompress.Block.links b.tt c) hdr.blockRandomised).2.used := by
    intro w hw
    rw [Bzip2.Proofs.Rle.Output.next_used, hw]
  obtain ⟨out, -, hun'⟩ := Bzip2.Proofs.StreamInvariance.Output.unRLE_of_rem_of_one_le _ _ _ _ _
    hdr.storedBlockCRC (Bzip2.Proofs.StreamInvariance.Output.rem o).1 (hw _ rfl)
    (by rw [ho]; exact Prod.ext rfl hrem)
  have hcrcfold : crc = (Bzip2.Proofs.StreamInvariance.Output.rem o).1.foldl Crc.updateByte
      Crc.init := by
    have := hun.symm.trans hun'
    rw [Except.ok.injEq, Prod.mk.injEq] at this
    exact this.2
  refine ⟨(Bzip2.Proofs.StreamInvariance.Output.rem o).1.length, ?_⟩
  have hc' := Bzip2.Proofs.StreamInvariance.Output.corrupt_false_of_flag small o
    (Bzip2.Proofs.StreamInvariance.Output.rem o).1.length hrem
  obtain ⟨-, h2, h3, -, -, -, -, h8⟩ := Bzip2.Proofs.StreamInvariance.Output.run_spec small o
    (Bzip2.Proofs.StreamInvariance.Output.rem o).1.length hc'
  have hfin : (Output.run small o
      (Bzip2.Proofs.StreamInvariance.Output.rem o).1.length).state.finished = true := by
    rw [Bzip2.Proofs.StreamInvariance.Output.finished_iff, h2, hrem,
      List.drop_eq_nil_of_le (le_refl _)]
  have hc3 : (Output.run small o
      (Bzip2.Proofs.StreamInvariance.Output.rem o).1.length).state.crc = crc := by
    rw [h3, List.take_of_length_le (le_refl _), hocrc, hcrcfold]
  refine ⟨hc', hfin, ?_, by rw [hc3, hblk]⟩
  rw [hc3, h8, hosto, hstored]

/-! ### The blocks -/

/-- The decompressor that has all the input ends the stream. -/
def Ends (w : Decompress.State) : Prop := ∃ P pe, Fut w P pe

/-- From a state of the parser whose arms reach a block boundary where the reader is `r`, when
`blocks` reads the rest of the stream from `r`, the decompressor ends the stream. -/
theorem blocks_ends {level : Nat} (hl : 1 ≤ level ∧ level ≤ 9) :
    ∀ (F : Nat) (r rz : BitReader) (out outz : ByteArray) (cc : UInt32),
      blocks level r out cc F = .ok (outz, rz) → ∀ (m₀ m : Machine.State) (o : Output.State),
      ParserOk m₀ m₀.pc → Steps m₀.pc m₀ .blkhdr1 m → Reads m r → m.blockSize100k = level →
      m.inUse16.size = 16 → Ends ⟨.parsing, m₀, o, cc⟩ := by
  intro F
  induction F with
  | zero => intro r rz out outz cc h; cases h
  | succ F ih =>
    intro r rz out outz cc h m₀ m o hP hs hR hlev hI
    rw [Bzip2.Proofs.Decompress.Stream.blocks_succ] at h
    obtain ⟨⟨first, r₁⟩, hfirst, h⟩ := ok_inv h
    dsimp only at h
    by_cases h17 : (first == 0x17) = true
    · rw [ite_eq_left h17] at h
      have h17' : first = 0x17 := by simpa using h17
      subst h17'
      obtain ⟨r₂, hend, h⟩ := ok_inv h
      obtain ⟨⟨stored, r₃⟩, hst, h⟩ := ok_inv h
      dsimp only at h
      obtain ⟨hcc, -⟩ := Bzip2.Proofs.Stdio.Accept.Block.ite_inv h (by intro h; cases h)
      have hcc' : stored = cc := by simpa using hcc
      obtain ⟨m₁, m₂, hs₁, hh⟩ := trailer_steps hR hfirst hend hst
      obtain ⟨_, r₂', _, stored', e₁, e₂, e₃, e₄, -⟩ := trailer r m m₁ m₂ hR hs₁ hh
      rw [hfirst, Except.ok.injEq, Prod.mk.injEq] at e₁
      rw [← e₁.2, hend, Except.ok.injEq] at e₂
      rw [← e₂, hst, Except.ok.injEq, Prod.mk.injEq] at e₃
      have hrun := run_of_steps hP (Steps.trans hs hs₁) hh
      refine ⟨_, _, fut_parse_end hrun ?_ rfl⟩
      rw [e₄, ← e₃.1, hcc']
      simp
    rw [ite_eq_right h17] at h
    obtain ⟨h31, h⟩ := Bzip2.Proofs.Stdio.Accept.Block.ite_inv h (by intro h; cases h)
    have h31' : first = 0x31 := by simpa using h31
    subst h31'
    obtain ⟨ra, hmagic, h⟩ := ok_inv h
    obtain ⟨⟨blk, r'⟩, hdec, h⟩ := ok_inv h
    dsimp only at h
    unfold Bzip2.Oracle.Decompress.Block.decodeBlock at hdec
    obtain ⟨⟨hdr, rh⟩, hparse, hdec⟩ := ok_inv hdec
    obtain ⟨⟨b, rb⟩, hsym, hdec⟩ := ok_inv hdec
    obtain ⟨blk', hout, hdec⟩ := ok_inv hdec
    obtain ⟨rfl, rfl⟩ : blk' = blk ∧ rb = r' := by
      have : (Except.ok (blk', rb) : Except Error _) = .ok (blk, r') := hdec
      simpa using this
    -- the header
    obtain ⟨m₁, hs₁⟩ :=
      Bzip2.Proofs.Stdio.Accept.Block.block_steps hR hlev hI hfirst hmagic hparse
    obtain ⟨_, _, _, hdr', e₁, e₂, e₃, hS⟩ := block_header level hl r m m₁ hR hlev hI hs₁
    rw [hfirst, Except.ok.injEq, Prod.mk.injEq] at e₁
    rw [← e₁.2, hmagic, Except.ok.injEq] at e₂
    rw [← e₂, hparse, Except.ok.injEq, Prod.mk.injEq] at e₃
    obtain ⟨rfl, rfl⟩ := e₃
    -- the symbols
    obtain ⟨o', ho, avail, hc, hf, hq, hcrc⟩ := output_run hout m₀.small
    have hP₁ := (go_of_steps hP (Steps.trans hs hs₁)).1
    obtain ⟨pc₂, m₂, o'', m₃, hs₂, hh⟩ :=
      Bzip2.Proofs.Stdio.Accept.Symbols.symbols_steps hS ⟨b, rb, o', hsym, ho⟩ hP₁
    obtain ⟨b', r'', f₁, f₂, f₃, f₄⟩ :=
      Bzip2.Proofs.StreamInvariance.Symbols.symbols_phase level hdr rh m₁ hS hs₂ hh
    rw [hsym, Except.ok.injEq, Prod.mk.injEq] at f₁
    obtain ⟨rfl, rfl⟩ := f₁
    rw [ho, Except.ok.injEq] at f₂
    subst f₂
    have hrun := run_of_steps hP (Steps.trans hs (Steps.trans hs₁ hs₂)) hh
    have hI₃ : m₃.inUse16.size = 16 := by
      rw [Bzip2.Proofs.StreamInvariance.Header.Block.Size.inUse16_size_of_halts hh,
        Bzip2.Proofs.StreamInvariance.Header.Block.Size.inUse16_size_of_steps hs₂,
        Bzip2.Proofs.StreamInvariance.Header.Block.Size.inUse16_size_of_steps hs₁]
      exact hI
    have hP₃ : ParserOk { m₃ with pc := .blkhdr1 } .blkhdr1 :=
      Bzip2.Proofs.StreamInvariance.Resume.parserOk_blkhdr1
        (Bzip2.Proofs.StreamInvariance.Resume.parserOk_run hP hrun)
    -- the output, in the mode of the parser that has read the block
    obtain ⟨o₄, ho₄, avail₄, hc₄, hf₄, hq₄, hcrc₄⟩ := output_run hout m₃.small
    rw [ho, Except.ok.injEq] at ho₄
    subst ho₄
    obtain ⟨P, pe, hfut⟩ := ih rb rz _ _ _ h { m₃ with pc := .blkhdr1 } { m₃ with pc := .blkhdr1 }
      (Output.run m₃.small o' avail₄).state hP₃ (.refl _ _)
      (f₃.congr rfl rfl rfl rfl rfl) (f₄.trans (hS.blockSize)) hI₃
    have hne : (Crc.finalise (Output.run m₃.small o' avail₄).state.crc !=
        (Output.run m₃.small o' avail₄).state.storedCrc) = false := by
      rw [hq₄]
      simp
    rw [← hcrc₄] at hfut
    exact ⟨_, pe, fut_parse_block hrun (fut_out_finish (mw := m₃) (sc := m₃.small)
      (availC := avail₄) hc₄ hf₄ hne hfut)⟩

/-- When `decompressStream` succeeds, the decompressor that has all the input ends the stream,
with the same bytes and the same end. -/
theorem whole_ends (small : Bool) (input out : ByteArray) (used : Nat)
    (h : decompressStream input = .ok (out, used)) :
    Fut (Bzip2.Proofs.StreamInvariance.Whole.whole small input) out used := by
  have h' : Bzip2.Oracle.Decompress.Stream.decode input 0 = .ok (out, used) := h
  unfold Bzip2.Oracle.Decompress.Stream.decode at h'
  obtain ⟨⟨level, r⟩, hhead, h'⟩ := ok_inv h'
  obtain ⟨⟨outz, rz⟩, hblocks, -⟩ := ok_inv h'
  simp only [Nat.zero_mul] at hhead
  have hR : Reads (Bzip2.Proofs.StreamInvariance.Whole.whole small input).parser
      { data := input, pos := 0 } := by
    refine ⟨rfl, rfl, Nat.zero_le _, (by decide : 0 < 8), rfl, ?_⟩
    rfl
  have hP : ParserOk (Bzip2.Proofs.StreamInvariance.Whole.whole small input).parser .magic1 :=
    Bzip2.Proofs.StreamInvariance.Resume.parserOk_win
      (Bzip2.Proofs.StreamInvariance.Resume.parserOk_init small) input 0 input.size {}
  obtain ⟨m, hs, -⟩ := header_steps hR rfl hhead
  obtain ⟨level', r₁, e, hR₁, hlev, hl1, hl9⟩ := stream_header _ _ _ hR hs
  rw [hhead, Except.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hI : m.inUse16.size = 16 := by
    rw [Bzip2.Proofs.StreamInvariance.Header.Block.Size.inUse16_size_of_steps hs]
    simp [Bzip2.Proofs.StreamInvariance.Whole.whole, Machine.State.init]
  obtain ⟨P, pe, hfut⟩ := blocks_ends (And.intro hl1 hl9) _ _ _ _ _ _ hblocks _ m
    Output.State.empty hP hs hR₁ hlev hI
  obtain ⟨fuel, room, s', hloop, hpos⟩ := hfut
  have hsingle := Bzip2.Proofs.StreamInvariance.Single.single_ref small input fuel room s' P hloop
  rw [h, Except.ok.injEq, Prod.mk.injEq] at hsingle
  exact ⟨fuel, room, s', hsingle.1 ▸ hloop, hsingle.2.symm⟩

end Bzip2.Proofs.Stdio.Accept.Run
