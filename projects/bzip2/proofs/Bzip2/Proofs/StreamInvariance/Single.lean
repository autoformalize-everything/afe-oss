import Bzip2.Proofs.StreamInvariance.Whole
import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Header
import Bzip2.Proofs.StreamInvariance.Header.Block.Size
import Bzip2.Proofs.StreamInvariance.Symbols
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.Decompress.Stream
import Bzip2.Proofs.Rle.Split
import Bzip2.Oracle.Decompress

/-!
# Stream invariance: one call with all the input decodes as the one-shot decoder does

The loop `Decompress.loop` on the decompressor that has all its input (`Whole.whole`), when it
ends in `BZ_STREAM_END`, has reported the bytes of `decompressStream input` and taken the bytes
that it takes. The parser's arms are read as the oracle's `readHeader`, `Header.parse`,
`Symbols.decode` and `blocks` read (`Header`, `Symbols`), the output stage's passes as `unRLE`
writes (`Output`).

The proof follows the loop pass by pass. In a run that ends in `BZ_STREAM_END` every parse pass
ends with a block or the end of the stream (`ret_of_loop`): on `needInput` and on the errors the
call ends with another status. The first pass reads the stream header as `readHeader` does; from
then on the loop is at a block boundary (`boundary`), with the parser reading the reader `blocks`
is at. A block's parse pass is `Header.block_header` and `Symbols.symbols_phase`. Its output pass
has to write the whole block at once (a pass that leaves bytes ends the call with `BZ_OK`,
`bzlib.c:837-839`) and to find the stored CRC (`bzlib.c:830-831`), so it reports the bytes of
`Block.output` (`output_pass`), and one pass of `blocks` decodes the same block and folds the
same CRC in. The pass that ends the stream is `Header.trailer`, and the loop's check of the
combined CRC (`bzlib.c:847-848`) is the check `blocks` makes.

The fuel of `blocks`, `remaining / 48 + 1`, is enough: every block takes its 48 bits of magic, so
a reader with fewer than `48 * F` bits left needs at most `F` passes. The bytes the decompressor
has taken are the bits read rounded up to bytes, as `bytePos` counts them, because the parser
keeps fewer than 8 bits live (`bytePos_of_reads`).
-/

namespace Bzip2.Proofs.StreamInvariance.Single

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Whole
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.Huffman.Bits
  Bzip2.Oracle.Decompress.Stream Bzip2.Proofs.StreamInvariance.Header.Block.Size

/-! ### What the one-shot reads take -/

/-- A read of `0 < n ≤ 32` bits that succeeds moves the reader `n` bits on, within its data. -/
theorem readBits_some {r r' : BitReader} {n : Nat} {v : UInt32} (hn0 : 0 < n) (hn : n ≤ 32)
    (h : r.readBits n = .ok (v, r')) : r'.data = r.data ∧ r'.remaining + n = r.remaining := by
  by_cases hr : n ≤ r.remaining
  · obtain ⟨v', hv, _⟩ := readBits_ok r n hn0 hn hr
    rw [hv] at h
    cases h
    refine ⟨rfl, ?_⟩
    simp only [BitReader.remaining] at hr ⊢
    omega
  · rw [readBits_eof r n hn (by omega)] at h
    cases h

/-- A byte read that succeeds moves the reader 8 bits on, within its data. -/
theorem readByte_some {r r' : BitReader} {c : UInt8} (h : r.readByte = .ok (c, r')) :
    r'.data = r.data ∧ r'.remaining + 8 = r.remaining := by
  unfold BitReader.readByte at h
  cases hb : r.readBits 8 with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    exact readBits_some (by decide) (by decide) hb

/-- Checking the bytes `l` one at a time, when it succeeds, moves the reader `8` bits on per
byte, within its data. -/
theorem expectWith_some (e : Error) :
    ∀ (l : List UInt8) (r r' : BitReader),
      Bzip2.Proofs.Decompress.Stream.expectWith e l r = .ok r' →
        r'.data = r.data ∧ r'.remaining + 8 * l.length = r.remaining := by
  intro l
  induction l with
  | nil =>
    intro r r' h
    rw [Bzip2.Proofs.Decompress.Stream.expectWith_nil] at h
    cases h
    simp
  | cons b l ih =>
    intro r r' h
    rw [Bzip2.Proofs.Decompress.Stream.expectWith_cons] at h
    cases hb : r.readByte with
    | error e' => rw [hb] at h; cases h
    | ok x =>
      rw [hb] at h
      obtain ⟨c, r₁⟩ := x
      obtain ⟨hd₁, hl₁⟩ := readByte_some hb
      by_cases hc : (c != b) = true
      · simp only [bind, Except.bind, hc, ↓reduceIte] at h
        cases h
      · simp only [bind, Except.bind, hc] at h
        obtain ⟨hd, hl⟩ := ih r₁ r' h
        simp only [List.length_cons]
        exact ⟨hd.trans hd₁, by omega⟩

/-- `expectBytes`, when it succeeds, moves the reader `8` bits on per byte, within its data. -/
theorem expectBytes_some {l : Array UInt8} {r r' : BitReader} (h : expectBytes l r = .ok r') :
    r'.data = r.data ∧ r'.remaining + 8 * l.size = r.remaining := by
  rw [Bzip2.Proofs.Decompress.Stream.expectBytes_eq] at h
  have := expectWith_some _ _ r r' h
  simpa using this

/-- A block that decodes takes no bit back: the reader after it is within the same data, no
further back. -/
theorem decodeBlock_some {level : Nat} (hl : 1 ≤ level ∧ level ≤ 9) {r r' : BitReader}
    {blk : Bzip2.Oracle.Decompress.Block.Output}
    (h : Bzip2.Oracle.Decompress.Block.decodeBlock level r = .ok (blk, r')) :
    r'.data = r.data ∧ r'.remaining ≤ r.remaining := by
  have hs := Bzip2.Proofs.Decompress.Consume.sim_consumes
    (Bzip2.Proofs.Decompress.Block.sim_decodeBlock level hl r r.data rfl)
    (Bzip2.Proofs.Decompress.Consume.consumes_readBlock level)
  rw [h] at hs
  cases hp : Spec.Format.readBlock .upstream level (bits r) with
  | error e => rw [hp] at hs; exact hs.elim
  | ok x =>
    rw [hp] at hs
    obtain ⟨⟨_, hl⟩, hd, _⟩ := hs
    rw [bits_length, bits_length] at hl
    exact ⟨hd, hl⟩

/-! ### One pass of `blocks` -/

/-- A pass of `blocks` that reads a block magic and a block goes on with the next pass. -/
theorem blocks_block {level : Nat} {r r₁ ra r' : BitReader} {out : ByteArray} {c : UInt32}
    {blk : Bzip2.Oracle.Decompress.Block.Output} (F : Nat) (h₁ : r.readByte = .ok (0x31, r₁))
    (h₂ : expectBytes blockMagic r₁ = .ok ra)
    (h₃ : Bzip2.Oracle.Decompress.Block.decodeBlock level ra = .ok (blk, r')) :
    blocks level r out c (F + 1) =
      blocks level r' (out ++ blk.bytes) (Crc.combine c blk.blockCRC) F := by
  rw [Bzip2.Proofs.Decompress.Stream.blocks_succ, h₁]
  simp only [bind, Except.bind]
  simp [h₂, h₃]

/-- A pass of `blocks` that reads the end-of-stream magic and the combined CRC it has computed
ends the stream. -/
theorem blocks_end {level : Nat} {r r₁ r₂ r₃ : BitReader} {out : ByteArray} {c : UInt32}
    (F : Nat) (h₁ : r.readByte = .ok (0x17, r₁)) (h₂ : expectBytes endMagic r₁ = .ok r₂)
    (h₃ : r₂.readBits 32 = .ok (c, r₃)) :
    blocks level r out c (F + 1) = .ok (out, r₃) := by
  rw [Bzip2.Proofs.Decompress.Stream.blocks_succ, h₁]
  simp only [bind, Except.bind]
  simp [h₂, h₃]
  rfl

/-! ### The output stage of a block -/

/-- The state `outInit` hands over has a fresh CRC and the header's stored CRC. -/
theorem outInit_crc {hdr : Bzip2.Oracle.Decompress.Header.Header}
    {b : Bzip2.Oracle.Decompress.Symbols.Block} {o : Output.State}
    (h : Symbols.outInit hdr b = .ok o) :
    o.crc = Crc.init ∧ o.storedCrc = hdr.storedBlockCRC := by
  unfold Symbols.outInit at h
  by_cases hp : hdr.origPtr ≥ b.tt.size
  · simp only [hp, ↓reduceIte] at h
    cases h
  · simp only [hp, ↓reduceIte] at h
    cases hc : Bzip2.Oracle.Decompress.Block.cftab b.unzftab b.tt.size with
    | error e => rw [hc] at h; cases h
    | ok c =>
      rw [hc] at h
      cases h
      exact ⟨rfl, rfl⟩

/-- Two byte arrays with the same bytes are equal. -/
theorem byteArray_eq {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [Bzip2.Proofs.Rle.Split.toList_eq, Bzip2.Proofs.Rle.Split.toList_eq] at h
  exact ByteArray.ext (Array.toList_inj.mp h)

/-- The output pass of a block, in a call that goes on: when it is not corrupt, finishes the
block and finds its CRC, `Block.output` gives the bytes it reports, with that CRC. -/
theorem output_pass {hdr : Bzip2.Oracle.Decompress.Header.Header}
    {b : Bzip2.Oracle.Decompress.Symbols.Block} {o : Output.State} (small : Bool) (avail : Nat)
    (ho : Symbols.outInit hdr b = .ok o) (hc : (Output.run small o avail).corrupt = false)
    (hf : (Output.run small o avail).state.finished = true)
    (hcrc : Crc.finalise (Output.run small o avail).state.crc =
      (Output.run small o avail).state.storedCrc) :
    ∃ out : Bzip2.Oracle.Decompress.Block.Output,
      Bzip2.Oracle.Decompress.Block.output hdr b = .ok out ∧
        (Output.run small o avail).bytes = out.bytes ∧
        Crc.finalise (Output.run small o avail).state.crc = out.blockCRC := by
  obtain ⟨h1, h2, h3, -, -, -, -, h8⟩ := Output.run_spec small o avail hc
  obtain ⟨hoc, hos⟩ := outInit_crc ho
  rw [Output.finished_iff, h2] at hf
  obtain ⟨hd, hflag⟩ := Prod.mk.inj hf
  have htake : (Output.rem o).1.take avail = (Output.rem o).1 :=
    List.take_of_length_le (List.drop_eq_nil_iff.mp hd)
  rw [htake] at h1 h3
  have hrem : Output.rem o = ((Output.rem o).1, false) := by
    rw [← hflag]
  rw [h3, h8, hoc, hos] at hcrc
  obtain ⟨out, hout, hbytes, hblk⟩ :=
    Symbols.block_output_of_outInit ho (Output.rem o).1 hrem hcrc
  refine ⟨out, hout, byteArray_eq (h1.trans hbytes.symm), ?_⟩
  rw [h3, hoc, hcrc, hblk]

/-! ### The passes of the loop -/

/-- A parse pass of a loop that ends in `BZ_STREAM_END` ends with a block or the end of the
stream. -/
theorem ret_of_loop {fuel : Nat} {parser m' : Machine.State} {out : Output.State} {cc : UInt32}
    {avail : Nat} {produced : ByteArray} {ret : Machine.Ret} {s' : State} {P : ByteArray}
    (hrun : Parser.run parser = (ret, m'))
    (h : loop fuel ⟨.parsing, parser, out, cc⟩ avail produced = (.streamEnd, s', P)) :
    ret = .streamEnd ∨ ∃ o, ret = .block o := by
  cases fuel with
  | zero => simp [loop] at h
  | succ fuel =>
    unfold loop at h
    simp only [hrun] at h
    cases ret with
    | needInput => simp at h
    | block o => exact .inr ⟨o, rfl⟩
    | streamEnd => exact .inl rfl
    | dataError => simp at h
    | dataErrorMagic => simp at h
    | memError => simp at h

/-- The byte the parser is at, when it has fewer than 8 bits live, is the byte the reader that
it reads has touched last. -/
theorem bytePos_of_reads {m : Machine.State} {r : BitReader} (h : Reads m r) :
    r.bytePos = m.pos := by
  obtain ⟨-, -, -, h4, h5, -⟩ := h
  unfold BitReader.bytePos
  omega

/-- From a block boundary, at level `level`, with the parser's call `Parser.run parser` read as
arms from `.blkhdr1` on, at the reader `r`: a loop that ends in `BZ_STREAM_END` with the bytes
`P` has reported what `blocks` gives from `r`, with enough fuel, and its parser is at the byte
`blocks` ends at. -/
theorem boundary (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) (fuel : Nat) :
    ∀ (parser : Machine.State) (out : Output.State) (cc : UInt32) (avail : Nat)
      (produced : ByteArray) (r : BitReader) (ret : Machine.Ret) (m' : Machine.State)
      (s' : State) (P : ByteArray),
      Parser.run parser = (ret, m') →
      (∃ m pc₁ m₁, Reads m r ∧ m.blockSize100k = level ∧ m.inUse16.size = 16 ∧
        Steps .blkhdr1 m pc₁ m₁ ∧ Halts pc₁ m₁ ret m') →
      loop fuel ⟨.parsing, parser, out, cc⟩ avail produced = (.streamEnd, s', P) →
      ∃ rEnd : BitReader, (∀ F, r.remaining < 48 * F →
        blocks level r produced cc F = .ok (P, rEnd)) ∧ rEnd.bytePos = s'.parser.pos := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro parser out cc avail produced r ret m' s' P hrun hst h
  obtain ⟨m, pc₁, m₁, hR, hlev, hI, hs, hh⟩ := hst
  cases fuel with
  | zero => simp [loop] at h
  | succ fuel =>
    unfold loop at h
    simp only [hrun] at h
    cases ret with
    | needInput => simp at h
    | dataError => simp at h
    | dataErrorMagic => simp at h
    | memError => simp at h
    | streamEnd =>
      have hpc := halts_streamEnd hh
      subst hpc
      obtain ⟨r₁, r₂, r₃, stored, h₁, h₂, h₃, hst, hR₃⟩ :=
        Header.trailer r m m₁ m' hR hs hh
      by_cases hcc : cc = m'.storedCombinedCRC
      · simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
          true_and] at h
        obtain ⟨hs', hP⟩ := h
        subst hs' hP
        refine ⟨r₃, fun F hF => ?_, bytePos_of_reads hR₃⟩
        cases F with
        | zero => omega
        | succ F =>
          rw [hcc, hst]
          exact blocks_end F h₁ h₂ h₃
      · simp [hcc] at h
    | block o =>
      simp only at h
      obtain ⟨mb, hs1, hs2⟩ := steps_sym hs (halts_block hh)
      obtain ⟨r₁, ra, r', hdr, h₁, h₂, h₃, hS⟩ :=
        Header.block_header level hl r m mb hR hlev hI hs1
      obtain ⟨b, r'', h₄, ho, hR'', hlev''⟩ := Symbols.symbols_phase level hdr r' mb hS hs2 hh
      cases fuel with
      | zero => simp [loop] at h
      | succ fuel =>
        unfold loop at h
        simp only at h
        by_cases hc : (Output.run m'.small o avail).corrupt = true
        · simp [hc] at h
        have hc' : (Output.run m'.small o avail).corrupt = false := by simpa using hc
        by_cases hf : (Output.run m'.small o avail).state.finished = true
        swap
        · simp [hc, hf] at h
        by_cases hcrc : (Crc.finalise (Output.run m'.small o avail).state.crc !=
            (Output.run m'.small o avail).state.storedCrc) = true
        · simp [hc, hf, hcrc] at h
        simp only [hc, hf, hcrc, Bool.false_eq_true, ↓reduceIte] at h
        have hcrc' : Crc.finalise (Output.run m'.small o avail).state.crc =
            (Output.run m'.small o avail).state.storedCrc := by simpa using hcrc
        obtain ⟨blk, hout, hbytes, hblk⟩ := output_pass m'.small avail ho hc' hf hcrc'
        have hdec : Bzip2.Oracle.Decompress.Block.decodeBlock level ra = .ok (blk, r'') := by
          unfold Bzip2.Oracle.Decompress.Block.decodeBlock
          rw [h₃]
          simp only [bind, Except.bind]
          rw [h₄]
          simp only [hout]
          rfl
        rcases hrun₂ : Parser.run { m' with pc := .blkhdr1 } with ⟨ret₂, m₂⟩
        have hne : ¬ ret₂.IsNeed := by
          rcases ret_of_loop hrun₂ h with rfl | ⟨o₂, rfl⟩ <;> exact id
        obtain ⟨pc₂, m₃, hs₂, hh₂⟩ := run_halts hrun₂ hne
        have hR₂ : Reads { m' with pc := .blkhdr1 } r'' :=
          Reads.congr hR'' rfl rfl rfl rfl rfl
        have hI' : ({ m' with pc := .blkhdr1 } : Machine.State).inUse16.size = 16 := by
          show m'.inUse16.size = 16
          rw [inUse16_size_of_halts hh, inUse16_size_of_steps hs]
          exact hI
        obtain ⟨rEnd, hF, hpos⟩ := ih fuel (by omega) _ _ _ _ _ r'' ret₂ m₂ s' P hrun₂
          ⟨_, pc₂, m₃, hR₂, hlev''.trans hS.blockSize, hI', hs₂, hh₂⟩ h
        refine ⟨rEnd, fun F hF' => ?_, hpos⟩
        obtain ⟨-, hl₁⟩ := readByte_some h₁
        obtain ⟨-, hl₂⟩ := expectBytes_some h₂
        obtain ⟨-, hl₃⟩ := decodeBlock_some hl hdec
        have hsz : blockMagic.size = 5 := rfl
        cases F with
        | zero => omega
        | succ F =>
          rw [blocks_block F h₁ h₂ hdec, ← hbytes, ← hblk]
          exact hF F (by omega)

/-- If the loop on all the input ends in `BZ_STREAM_END`, its bytes and position are what the
one-shot decoder of the first stream returns. -/
theorem single_ref (small : Bool) (input : ByteArray) (fuel room : Nat) (s' : State)
    (produced : ByteArray)
    (h : loop fuel (whole small input) room ByteArray.empty = (.streamEnd, s', produced)) :
    decompressStream input = .ok (produced, s'.parser.pos) := by
  have hR₀ : Reads (whole small input).parser { data := input, pos := 0 } := by
    refine ⟨rfl, rfl, Nat.zero_le _, (by decide : 0 < 8), rfl, ?_⟩
    rfl
  rcases hrun : Parser.run (whole small input).parser with ⟨ret, m'⟩
  have hret := ret_of_loop hrun h
  have hne : ¬ ret.IsNeed := by
    rcases hret with rfl | ⟨o, rfl⟩ <;> exact id
  obtain ⟨pc₁, m₁, hs, hh⟩ := run_halts hrun hne
  have hpc : ¬ IsMagic pc₁ := by
    rcases hret with rfl | ⟨o, rfl⟩
    · rw [halts_streamEnd hh]
      simp [IsMagic]
    · rcases halts_block hh with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsMagic]
  obtain ⟨ma, hsa, hsb⟩ := steps_magic hs hpc
  obtain ⟨level, r₁, hhead, hR₁, hlev, hl1, hl9⟩ := Header.stream_header _ _ _ hR₀ hsa
  have hI : ma.inUse16.size = 16 := by
    rw [inUse16_size_of_steps hsa]
    simp [whole, Machine.State.init]
  obtain ⟨rEnd, hF, hpos⟩ :=
    boundary level ⟨hl1, hl9⟩ fuel _ _ _ _ _ r₁ ret m' s' produced
    hrun ⟨ma, pc₁, m₁, hR₁, hlev, hI, hsb, hh⟩ h
  unfold decompressStream Decompress.Stream.decode
  simp only [Nat.zero_mul, hhead, bind, Except.bind]
  rw [hF _ (by omega)]
  simp only [Nat.sub_zero, ← hpos]
  rfl

end Bzip2.Proofs.StreamInvariance.Single
