import Bzip2.Proofs.StreamInvariance.Header
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Proofs.StreamInvariance.Symbols.OneShot
import Bzip2.Proofs.StreamInvariance.Symbols.Run
import Bzip2.Oracle.Decompress.Block

/-!
# Stream invariance: the parser's symbol arms read what `Symbols.decode` reads

`symbols_phase` is the statement: from the label `.mtf1`, with a block's header read (`SymStart`),
the arms that end the call with a block (`decompress.c:354-584`) have read the symbols as
`Symbols.decode` reads them, from the reader the header left, and have handed over the output
state `outInit` makes of the header and the block (`Parser.finishBlock`,
`decompress.c:497-584`); `block_output_of_outInit` says that if all the bytes that output state
writes can be written, and have the stored CRC, they are the bytes `Block.output` gives.

The proof follows the parser through the loop of the symbols. `Fixed` is what the symbol arms
keep (the header's fields, the tables, the selectors, the bound of the block), `At` and `Inv` say
where the parser is in the one-shot loop `Symbols.OneShot.symLoop` at each label (`symPart`: what
is left of the symbol being read; `cont`: what the loop does after it), and `head_spec`,
`finishBlock_next`, `runDigit_next`, `byteSym_next`, `topOfLoop_next`, `afterSym_next`,
`lookup_next`, `symBits_next` and `symBit_next` are the arms, piece by piece, as `arm_next`
puts them together; `steps_inv` follows arms one after the other, and `inv_start` starts it.
-/

namespace Bzip2.Proofs.StreamInvariance.Symbols

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Header
  Bzip2.Oracle.Decompress.Block Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header

/-- The output state `Parser.finishBlock` hands over (`decompress.c:497-584`): what
`Block.output` computes before its run-length decoding, from the header and the block's symbols,
or the error it gives. -/
def outInit (h : Header) (b : Bzip2.Oracle.Decompress.Symbols.Block) :
    Except Error Output.State := do
  let nblock := b.tt.size
  if h.origPtr ≥ nblock then throw (.data "Block: origPtr not below nblock")
  let c ← cftab b.unzftab nblock
  let tt := links b.tt c
  let w : Walk := { tPos := (tt[h.origPtr]! >>> 8).toNat, used := 0, rand := Rand.init }
  let (k0, w) := w.next tt h.blockRandomised
  return Bzip2.Proofs.StreamInvariance.Output.start tt h.blockRandomised nblock w k0
    h.storedBlockCRC

open Bzip2.Oracle.Decompress.Symbols Bzip2.Oracle.Decompress.Huffman
  Bzip2.Proofs.Huffman.Decode Bzip2.Proofs.StreamInvariance.Symbols.OneShot
  Bzip2.Proofs.StreamInvariance.Symbols.Run Bzip2.Proofs.Huffman.Bits

/-! ### Handing the block over -/

theorem outInit_eq (h : Header) (b : Block) :
    outInit h b =
      if h.origPtr ≥ b.tt.size then .error (.data "Block: origPtr not below nblock")
      else match cftab b.unzftab b.tt.size with
        | .error e => .error e
        | .ok c =>
          let tt := links b.tt c
          let w : Walk := { tPos := (tt[h.origPtr]! >>> 8).toNat, used := 0, rand := Rand.init }
          .ok (Output.start tt h.blockRandomised b.tt.size (w.next tt h.blockRandomised).2
            (w.next tt h.blockRandomised).1 h.storedBlockCRC) := by
  unfold outInit
  by_cases hp : h.origPtr ≥ b.tt.size
  · simp only [hp, ↓reduceIte]
    rfl
  · simp only [hp, ↓reduceIte]
    rcases cftab b.unzftab b.tt.size with e | c
    · rfl
    · rfl

/-- If the whole block can be written, and its bytes have the stored CRC, `Block.output` gives
those bytes: it is `outInit` followed by `unRLE` (`bzlib.c:536-682`, `bzlib.c:824-831`). -/
theorem block_output_of_outInit {h : Header} {b : Bzip2.Oracle.Decompress.Symbols.Block}
    {o : Output.State} (ho : outInit h b = .ok o) (bytes : List UInt8)
    (hrem : Bzip2.Proofs.StreamInvariance.Output.rem o = (bytes, false))
    (hcrc : Crc.finalise (bytes.foldl Crc.updateByte Crc.init) = h.storedBlockCRC) :
    ∃ out : Bzip2.Oracle.Decompress.Block.Output,
      Bzip2.Oracle.Decompress.Block.output h b = .ok out ∧ out.bytes.toList = bytes ∧
        out.blockCRC = h.storedBlockCRC := by
  rw [outInit_eq] at ho
  unfold output
  split at ho
  · cases ho
  rename_i hlt
  rw [ite_eq_right hlt]
  rcases hc : cftab b.unzftab b.tt.size with e | c
  · rw [hc] at ho
    cases ho
  rw [hc] at ho
  simp only [Except.ok.injEq] at ho
  subst ho
  obtain ⟨out, hout, hun⟩ := Output.unRLE_of_rem_of_one_le _ _ _ _ _ _ bytes
    (by rw [Rle.Output.next_used]) hrem
  refine ⟨{ bytes := out, blockCRC := h.storedBlockCRC }, ?_, hout, rfl⟩
  simp only [bind, Except.bind, hun, hcrc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ### Where the parser is in the one-shot loop -/

/-- The fields of the parser's state that the symbol arms keep as the header `hdr` of a stream
of level `level` has them, the table of the current group, and the block within its limit. -/
structure Fixed (level : Nat) (hdr : Header) (m : State) : Prop where
  /-- The stream's level. -/
  blockSize : m.blockSize100k = level
  /-- `storedBlockCRC`. -/
  crc : m.storedBlockCRC = hdr.storedBlockCRC
  /-- `blockRandomised`. -/
  rand : m.blockRandomised = hdr.blockRandomised
  /-- `origPtr`. -/
  origPtr : m.origPtr = hdr.origPtr
  /-- The bytes in use. -/
  used : m.usedBytes = hdr.usedBytes
  /-- The number of selectors. -/
  nSel : m.nSelectors = hdr.selectors.size
  /-- The selectors. -/
  selector : m.selector = hdr.selectors
  /-- The decoding tables. -/
  tables : m.tables = hdr.tables
  /-- `nblockMAX`. -/
  nblockMAX : m.nblockMAX = 100000 * level
  /-- The table of the current group is that of the last selector taken. -/
  gSel : m.gSel = hdr.selectors[m.groupsUsed - 1]!
  /-- The block is within its limit. -/
  ttLe : m.tt.size ≤ m.nblockMAX

/-- What the one-shot decoder has left to do of the symbol the parser is reading at the label
`pc`, from the reader `r`: all of `decodeSym` at the labels of a symbol's first bits, and from
the bit after `zvec` at the others. -/
def symPart (hdr : Header) (pc : Pc) (m : State) (r : BitReader) :
    Except Error (Nat × BitReader) :=
  if pc = .mtf1 ∨ pc = .mtf3 ∨ pc = .mtf5 then decodeSym hdr.tables[m.gSel]! r
  else symFrom hdr.tables[m.gSel]! m.zn m.zvec r

/-- What the one-shot decoder does once it has the symbol `s` and the reader `r` after it, with
`fuel` passes of its loop left: inside a run (`mtf3`, `mtf4`) the run goes on with the length
`es` so far and the place value `2 ^ (e + 1)` of the next digit; elsewhere the loop goes on. -/
def cont (hdr : Header) (pc : Pc) (m : State) (fuel es e : Nat) (s : Nat) (r : BitReader) :
    Except Error (Block × BitReader) :=
  if pc = .mtf3 ∨ pc = .mtf4 then
    runK hdr m.nblockMAX m.tt m.unzftab m.mtf fuel
      (if s < 2 then runLen hdr ⟨r, m.groupsUsed, m.groupPos⟩ s es (e + 1)
        else .ok (es, s, ⟨r, m.groupsUsed, m.groupPos⟩))
  else symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ s m.tt m.unzftab m.mtf fuel

/-- A symbol's decoding `x`, followed by `k`. -/
def bindSym (x : Except Error (Nat × BitReader))
    (k : Nat → BitReader → Except Error (Block × BitReader)) : Except Error (Block × BitReader) :=
  match x with
  | .error e => .error e
  | .ok (s, r) => k s r

/-- The parser at the symbol label `pc` in the state `m` is where the one-shot decoder of the
block, from `r₀`, is with the reader `r`, `fuel` passes left and, in a run, the length `es` so
far and the place value `2 ^ (e + 1)` of the next digit. -/
structure At (level : Nat) (hdr : Header) (r₀ : BitReader) (pc : Pc) (m : State)
    (r : BitReader) (fuel es e : Nat) : Prop where
  /-- A symbol label. -/
  isSym : IsSym pc
  /-- The fields the arms keep. -/
  fixed : Fixed level hdr m
  /-- The parser has taken the bits `r` has. -/
  reads : Reads m r
  /-- What is left of the one-shot decoding. -/
  eq : decode level hdr r₀ = bindSym (symPart hdr pc m r) (cont hdr pc m fuel es e)
  /-- At a symbol's first bits, `zn` is the shortest code length of the table. -/
  zn : (pc = .mtf1 ∨ pc = .mtf3 ∨ pc = .mtf5) → m.zn = (hdr.tables[m.gSel]!).minLen
  /-- In a run: `es`, `N`, and a pass of the loop left for each byte to come. -/
  inRun : (pc = .mtf3 ∨ pc = .mtf4) →
    m.es + 1 = (es : Int) ∧ 1 ≤ es ∧ m.N = 2 ^ (e + 1) ∧ m.nblockMAX ≤ fuel + m.tt.size
  /-- Elsewhere: a pass of the loop left for each byte to come, and one more. -/
  notRun : ¬ (pc = .mtf3 ∨ pc = .mtf4) → m.nblockMAX < fuel + m.tt.size

/-- The parser at the label `pc` in the state `m` is somewhere in the one-shot decoding of the
block from `r₀`. -/
def Inv (level : Nat) (hdr : Header) (r₀ : BitReader) (pc : Pc) (m : State) : Prop :=
  ∃ r fuel es e, At level hdr r₀ pc m r fuel es e

/-- The one-shot decoding of the block from `r₀` gives the block `outInit` hands over as `o`, and
the reader after it, which the parser in the state `m` has taken. -/
def Final (level : Nat) (hdr : Header) (r₀ : BitReader) (o : Output.State) (m : State) : Prop :=
  ∃ b r', decode level hdr r₀ = .ok (b, r') ∧ outInit hdr b = .ok o ∧ Reads m r' ∧
    m.blockSize100k = level

/-- What an arm's outcome says: a next label where `Inv` holds, or a block as `Final` says, or
an error, about which nothing is claimed. -/
def Next (level : Nat) (hdr : Header) (r₀ : BitReader) : Except Ret Pc × State → Prop
  | (.ok pc, m) => Inv level hdr r₀ pc m
  | (.error (.block o), m) => Final level hdr r₀ o m
  | (.error _, _) => True

/-! ### The arms, piece by piece -/

section

variable {level : Nat} {hdr : Header} {r₀ : BitReader}

theorem symPart_first {pc : Pc} {m : State} {r : BitReader}
    (h : pc = .mtf1 ∨ pc = .mtf3 ∨ pc = .mtf5) :
    symPart hdr pc m r = decodeSym hdr.tables[m.gSel]! r := ite_eq_left h

theorem symPart_more {pc : Pc} {m : State} {r : BitReader}
    (h : ¬ (pc = .mtf1 ∨ pc = .mtf3 ∨ pc = .mtf5)) :
    symPart hdr pc m r = symFrom hdr.tables[m.gSel]! m.zn m.zvec r := ite_eq_right h

theorem cont_run {pc : Pc} {m : State} {fuel es e : Nat} (h : pc = .mtf3 ∨ pc = .mtf4) :
    cont hdr pc m fuel es e = fun s r => runK hdr m.nblockMAX m.tt m.unzftab m.mtf fuel
      (if s < 2 then runLen hdr ⟨r, m.groupsUsed, m.groupPos⟩ s es (e + 1)
        else .ok (es, s, ⟨r, m.groupsUsed, m.groupPos⟩)) := by
  funext s r
  exact ite_eq_left h

theorem cont_loop {pc : Pc} {m : State} {fuel es e : Nat} (h : ¬ (pc = .mtf3 ∨ pc = .mtf4)) :
    cont hdr pc m fuel es e = fun s r =>
      symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ s m.tt m.unzftab m.mtf fuel := by
  funext s r
  exact ite_eq_right h

/-- At the end-of-block symbol `Parser.finishBlock` hands over the block the one-shot decoder
returns (`decompress.c:497-584`). -/
theorem finishBlock_next {m : State} {r : BitReader} (hF : Fixed level hdr m) (hR : Reads m r)
    (heq : decode level hdr r₀ = .ok (⟨m.tt, m.unzftab⟩, r)) :
    Next level hdr r₀ (Parser.finishBlock.run.run m) := by
  unfold Parser.finishBlock
  rw [gets_bind_run]
  simp only
  by_cases hp : m.origPtr ≥ m.tt.size
  · simp only [hp, ↓reduceIte, stop_bind_run]
    trivial
  · simp only [hp, ↓reduceIte, gets_bind_run]
    rcases hc : cftab m.unzftab m.tt.size with e | c
    · simp only [stop_run]
      trivial
    · simp only [modifyGet_bind_run, gets_bind_run, stop_run]
      refine ⟨⟨m.tt, m.unzftab⟩, r, heq, ?_, hR, hF.blockSize⟩
      rw [outInit_eq, ← hF.origPtr, ite_eq_right hp]
      simp only [hc, ← hF.rand, ← hF.crc]
      trivial

/-- `head` only moves the group, its table and `zn`. -/
theorem head_fields (m : State) :
    (head m).tt = m.tt ∧ (head m).unzftab = m.unzftab ∧ (head m).mtf = m.mtf ∧
      (head m).es = m.es ∧ (head m).N = m.N ∧ (head m).nblockMAX = m.nblockMAX ∧
      (head m).nextSym = m.nextSym ∧ (head m).inp = m.inp ∧ (head m).pos = m.pos ∧
      (head m).inEnd = m.inEnd ∧ (head m).bsBuff = m.bsBuff ∧ (head m).bsLive = m.bsLive := by
  unfold head
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After `Parser.symHead` the fields the arms keep are kept, `zn` is the shortest code length of
the group's table, and `nextSym` (`decompress.c:76-88`) is that table's `decodeSym`. -/
theorem head_spec {m : State} (hF : Fixed level hdr m)
    (hok : ¬ (m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed)) :
    Fixed level hdr (head m) ∧ (head m).zn = (hdr.tables[(head m).gSel]!).minLen ∧
      ∀ r : BitReader, nextSym hdr ⟨r, m.groupsUsed, m.groupPos⟩ =
        match decodeSym hdr.tables[(head m).gSel]! r with
        | .error e => .error e
        | .ok (s, r') => .ok (s, ⟨r', (head m).groupsUsed, (head m).groupPos⟩) := by
  by_cases h0 : m.groupPos = 0
  · have hs : ¬ m.nSelectors ≤ m.groupsUsed := fun h => hok ⟨h0, h⟩
    have hhd : head m = { m with
        groupsUsed := m.groupsUsed + 1, groupPos := Parser.groupSize - 1,
        gSel := m.selector[m.groupsUsed]!,
        zn := (m.tables[(m.selector[m.groupsUsed]!)]!).minLen } := by
      unfold head
      rw [ite_eq_left h0]
    rw [hhd]
    refine ⟨⟨hF.blockSize, hF.crc, hF.rand, hF.origPtr, hF.used, hF.nSel, hF.selector, hF.tables,
      hF.nblockMAX, ?_, hF.ttLe⟩, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel, hF.selector]
    · simp only [hF.selector, hF.tables]
    · intro r
      unfold nextSym
      have hs' : ¬ hdr.selectors.size ≤ m.groupsUsed := by rw [← hF.nSel]; exact hs
      simp only [h0, beq_self_eq_true, Bool.true_and, ge_iff_le, hs', decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hF.selector]
      rfl
  · have hhd : head m = { m with
        groupPos := m.groupPos - 1, zn := (m.tables[m.gSel]!).minLen } := by
      unfold head
      rw [ite_eq_right h0]
    rw [hhd]
    refine ⟨⟨hF.blockSize, hF.crc, hF.rand, hF.origPtr, hF.used, hF.nSel, hF.selector, hF.tables,
      hF.nblockMAX, hF.gSel, hF.ttLe⟩, ?_, ?_⟩
    · simp only [hF.tables]
    · intro r
      unfold nextSym
      have hc : (m.groupPos == 0) = false := by simpa using h0
      simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ← hF.gSel]
      rfl

/-- `runK` after a symbol's decoding is the decoding followed by `runK`. -/
theorem runK_match (L : Nat) (tt unzftab : Array UInt32) (mtf : ByteArray) (fuel : Nat)
    (x : Except Error (Nat × BitReader)) (g : Nat → BitReader → Except Error (Nat × Nat × Cursor)) :
    runK hdr L tt unzftab mtf fuel (match x with
      | .error e => .error e
      | .ok (s, r) => g s r) =
    bindSym x (fun s r => runK hdr L tt unzftab mtf fuel (g s r)) := by
  rcases x with e | ⟨s, r⟩ <;> rfl

/-- `Parser.symHead` and then the label `L`: unless it stops, `L` and `head`. -/
theorem head_next {m : State} {L : Pc}
    (h : ¬ (m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed) → Inv level hdr r₀ L (head m)) :
    Next level hdr r₀ ((Parser.symHead >>= fun _ => pure L).run.run m) := by
  rw [run_bind, symHead_run]
  split_ifs with hh
  · trivial
  · exact h hh

/-- The parser after a RUNA or RUNB, about to read the next symbol at `mtf3`, is where the
one-shot `runLen` is about to read it. -/
theorem inv_mtf3 {m : State} {r : BitReader} {fuel es e : Nat} (hF : Fixed level hdr m)
    (hR : Reads m r) (hok : ¬ (m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed))
    (hes : m.es + 1 = (es : Int)) (hes1 : 1 ≤ es) (hN : m.N = 2 ^ (e + 1))
    (hfuel : m.nblockMAX ≤ fuel + m.tt.size)
    (heq : decode level hdr r₀ = runK hdr m.nblockMAX m.tt m.unzftab m.mtf fuel
      (match nextSym hdr ⟨r, m.groupsUsed, m.groupPos⟩ with
        | .error e => .error e
        | .ok (s, c) => if s < 2 then runLen hdr c s es (e + 1) else .ok (es, s, c))) :
    Inv level hdr r₀ .mtf3 (head m) := by
  obtain ⟨hF', hzn, hnext⟩ := head_spec hF hok
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := head_fields m
  refine ⟨r, fuel, es, e, ⟨by unfold IsSym; simp, hF', hR.congr h8 h9 h10 h11 h12, ?_,
    fun _ => hzn, fun _ => ⟨h4 ▸ hes, hes1, h5 ▸ hN, h6 ▸ h1 ▸ hfuel⟩,
    fun h => absurd (Or.inl rfl) h⟩⟩
  rw [heq, hnext, symPart_first (by simp), cont_run (by simp)]
  simp only [h1, h2, h3, h6]
  rcases decodeSym hdr.tables[(head m).gSel]! r with err | ⟨s, r'⟩ <;> rfl

/-- The RUNA/RUNB digit `m.nextSym` with place value `m.N = 2 ^ e`, the run so far `es0`:
`Parser.runDigit` (`decompress.c:389-400`) checks `N`, adds the digit and goes on at `mtf3`, where
the one-shot `runLen` reads the next symbol. -/
theorem runDigit_next {m : State} {r : BitReader} {fuel es0 e : Nat} (hF : Fixed level hdr m)
    (hR : Reads m r) (hes : m.es + 1 = (es0 : Int)) (hN : m.N = 2 ^ e)
    (hfuel : m.nblockMAX ≤ fuel + m.tt.size)
    (heq : decode level hdr r₀ = runK hdr m.nblockMAX m.tt m.unzftab m.mtf fuel
      (runLen hdr ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym es0 e)) :
    Next level hdr r₀ (Parser.runDigit.run.run m) := by
  unfold Parser.runDigit
  rw [test_bind_run]
  by_cases hbig : m.N ≥ 2 * 1024 * 1024
  · simp only [hbig, decide_true, ↓reduceIte, stop_bind_run]
    trivial
  simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte, modify_bind_run]
  have he : e < 21 := by
    rw [hN] at hbig
    by_contra hc
    exact hbig (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))
  apply head_next
  intro hok
  refine inv_mtf3 (es := es0 + (m.nextSym + 1) * 2 ^ e) (e := e) { hF with } hR hok ?_ ?_ ?_
    hfuel ?_
  · show m.es + ((m.nextSym + 1) * m.N : Nat) + 1 = ((es0 + (m.nextSym + 1) * 2 ^ e : Nat) : Int)
    rw [hN]
    generalize (m.nextSym + 1) * 2 ^ e = k
    omega
  · have := Nat.mul_pos (Nat.add_one_pos m.nextSym) (Nat.two_pow_pos e)
    omega
  · show m.N * 2 = 2 ^ (e + 1)
    rw [hN, Nat.pow_succ]
  · rw [heq, runLen, ite_eq_right (by omega)]
    rfl

/-- The parser after a byte, about to read the next symbol at `mtf5`, is where the one-shot loop
is about to read it. -/
theorem inv_mtf5 {m : State} {r : BitReader} {fuel : Nat} (hF : Fixed level hdr m)
    (hR : Reads m r) (hok : ¬ (m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed))
    (hfuel : m.nblockMAX < fuel + m.tt.size)
    (heq : decode level hdr r₀ = match nextSym hdr ⟨r, m.groupsUsed, m.groupPos⟩ with
        | .error e => .error e
        | .ok (s, c) => symLoop hdr m.nblockMAX c s m.tt m.unzftab m.mtf fuel) :
    Inv level hdr r₀ .mtf5 (head m) := by
  obtain ⟨hF', hzn, hnext⟩ := head_spec hF hok
  obtain ⟨h1, h2, h3, -, -, h6, -, h8, h9, h10, h11, h12⟩ := head_fields m
  refine ⟨r, fuel, 0, 0, ⟨by unfold IsSym; simp, hF', hR.congr h8 h9 h10 h11 h12, ?_,
    fun _ => hzn, fun h => by simp at h, fun _ => h6 ▸ h1 ▸ hfuel⟩⟩
  rw [heq, hnext, symPart_first (by simp), cont_loop (by simp)]
  simp only [h1, h2, h3, h6]
  rcases decodeSym hdr.tables[(head m).gSel]! r with err | ⟨s, r'⟩ <;> rfl

/-- A symbol that is a byte: `Parser.byteSym` (`decompress.c:427-487`) checks the block size,
moves the byte to the front and stores it as the one-shot loop does, and goes on at `mtf5`. -/
theorem byteSym_next {m : State} {r : BitReader} {fuel : Nat} (hF : Fixed level hdr m)
    (hR : Reads m r) (hfuel : m.nblockMAX < fuel + 1 + m.tt.size)
    (heob : ¬ (m.nextSym + 1 == hdr.alphaSize) = true) (hrun : ¬ m.nextSym < 2)
    (heq : decode level hdr r₀ = symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym
      m.tt m.unzftab m.mtf (fuel + 1)) :
    Next level hdr r₀ (Parser.byteSym.run.run m) := by
  rw [symLoop, ite_eq_right heob, ite_eq_right hrun] at heq
  unfold Parser.byteSym
  rw [gets_bind_run]
  simp only
  by_cases hfull : m.tt.size ≥ m.nblockMAX
  · simp only [hfull, ↓reduceIte, stop_bind_run]
    trivial
  rw [ite_eq_right hfull] at heq
  simp only [hfull, ↓reduceIte, modify_bind_run]
  rcases hmv : Parser.moveToFront m.mtf (m.nextSym - 1) with ⟨i, mtf'⟩
  rw [hmv] at heq
  apply head_next
  intro hok
  refine inv_mtf5 (fuel := fuel) { hF with ttLe := ?_ } hR hok ?_ ?_
  · show (m.tt.push _).size ≤ m.nblockMAX
    rw [Array.size_push]
    omega
  · show m.nblockMAX < fuel + (m.tt.push _).size
    rw [Array.size_push]
    omega
  · rw [heq, ← hF.used]
    rfl

/-- The top of the symbol loop (`decompress.c:381-427`), with the symbol `m.nextSym` read: the
end of the block, the first digit of a run, or a byte, as in the one-shot loop. -/
theorem topOfLoop_next {m : State} {r : BitReader} {fuel : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hF : Fixed level hdr m) (hR : Reads m r)
    (hfuel : m.nblockMAX < fuel + m.tt.size)
    (heq : decode level hdr r₀ = symLoop hdr m.nblockMAX ⟨r, m.groupsUsed, m.groupPos⟩ m.nextSym
      m.tt m.unzftab m.mtf fuel) :
    Next level hdr r₀ (Parser.topOfLoop.run.run m) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by have := hF.ttLe; omega⟩
  unfold Parser.topOfLoop
  rw [gets_bind_run]
  simp only
  have hu := hF.used
  by_cases heob : m.nextSym = m.usedBytes.size + 1
  · simp only [heob, beq_self_eq_true, ↓reduceIte]
    apply finishBlock_next hF hR
    rw [heq, symLoop, ite_eq_left (by simp [halpha, ← hu, heob])]
  have heob' : ¬ (m.nextSym + 1 == hdr.alphaSize) = true := by
    simp only [beq_iff_eq, halpha, ← hu]
    omega
  simp only [beq_iff_eq, heob, ↓reduceIte]
  by_cases hrun : m.nextSym < 2
  · simp only [hrun, ↓reduceIte, modify_bind_run]
    rw [symLoop, ite_eq_right heob', ite_eq_left hrun] at heq
    exact runDigit_next (es0 := 0) (e := 0) { hF with } hR rfl rfl
      (show m.nblockMAX ≤ f + m.tt.size by omega) heq
  · simp only [hrun, ↓reduceIte]
    exact byteSym_next hF hR (by omega) heob' hrun heq

theorem pushRun_size (tt : Array UInt32) (b : UInt32) (n : Nat) :
    (Parser.pushRun tt b n).size = tt.size + n := by
  induction n generalizing tt with
  | zero => rfl
  | succ n ih =>
    rw [Parser.pushRun, ih, Array.size_push]
    omega

/-- `Parser.runEnd` (`decompress.c:404-423`): the run of `es + 1` front bytes is checked
against `nblockMAX` and stored. -/
theorem runEnd_run (m : State) :
    Parser.runEnd.run.run m =
      if m.tt.size + (m.es + 1).toNat > m.nblockMAX then (.error .dataError, m)
      else (.ok (), { m with
        unzftab := m.unzftab.modify (m.usedBytes[(m.mtf.get! 0).toNat]!).toNat
          (· + (m.es + 1).toNat.toUInt32),
        tt := Parser.pushRun m.tt (m.usedBytes[(m.mtf.get! 0).toNat]!).toUInt32
          (m.es + 1).toNat }) := by
  unfold Parser.runEnd
  rw [gets_bind_run]
  simp only
  split_ifs with h
  · rfl
  · rfl

/-- A symbol decoded at the label `L2`: after the first symbol or a byte the loop goes on; in a
run, a digit goes on with the run and anything else ends it (`decompress.c:98-101`,
`decompress.c:404-423`), as in the one-shot loop. -/
theorem afterSym_next {L2 : Pc} {sym : Nat} {m : State} {r : BitReader} {fuel es e : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (hF : Fixed level hdr m) (hR : Reads m r)
    (hrun : (L2 = .mtf3 ∨ L2 = .mtf4) →
      m.es + 1 = (es : Int) ∧ 1 ≤ es ∧ m.N = 2 ^ (e + 1) ∧ m.nblockMAX ≤ fuel + m.tt.size)
    (hnot : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) → m.nblockMAX < fuel + m.tt.size)
    (heq : decode level hdr r₀ = cont hdr L2 m fuel es e sym r) :
    Next level hdr r₀ ((Parser.afterSym L2 sym).run.run m) := by
  unfold Parser.afterSym
  rw [modify_bind_run]
  by_cases h4 : L2 = .mtf4
  · subst h4
    simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨hes, hes1, hN, hfuel⟩ := hrun (Or.inr rfl)
    rw [cont_run (Or.inr rfl)] at heq
    by_cases hs : sym < 2
    · simp only [hs, ↓reduceIte] at heq ⊢
      exact runDigit_next { hF with } hR hes hN hfuel heq
    simp only [hs, ↓reduceIte] at heq ⊢
    have hes' : (m.es + 1).toNat = es := by rw [hes]; rfl
    rw [run_bind, runEnd_run]
    simp only [hes']
    split_ifs with hbig
    · trivial
    unfold runK at heq
    simp only [← hF.used] at heq
    rw [ite_eq_right hbig] at heq
    refine topOfLoop_next halpha { hF with ttLe := ?_ } hR ?_ heq
    · show (Parser.pushRun _ _ _).size ≤ m.nblockMAX
      rw [pushRun_size]
      omega
    · show m.nblockMAX < fuel + (Parser.pushRun _ _ _).size
      rw [pushRun_size]
      omega
  · have h4' : (L2 == .mtf4) = false := by simpa using h4
    simp only [h4', Bool.false_eq_true, ↓reduceIte]
    have hn : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) := by
      rcases hL2 with h | h | h <;> simp_all
    rw [cont_loop hn] at heq
    exact topOfLoop_next halpha { hF with } hR (hnot hn) heq

/-- The loop of `GET_MTF_VAL` once `zvec` has `zn` bits (`decompress.c:90-101`): too long a code
stops, a complete one is the symbol, as in `Decode.finish`; else the parser waits for one more
bit at `L2`, where the one-shot decoder reads it (`symFrom`). -/
theorem lookup_next {L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2) (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (hF : Fixed level hdr m) (hR : Reads m r)
    (hrun : (L2 = .mtf3 ∨ L2 = .mtf4) →
      m.es + 1 = (es : Int) ∧ 1 ≤ es ∧ m.N = 2 ^ (e + 1) ∧ m.nblockMAX ≤ fuel + m.tt.size)
    (hnot : ¬ (L2 = .mtf3 ∨ L2 = .mtf4) → m.nblockMAX < fuel + m.tt.size)
    (heq : decode level hdr r₀ =
      bindSym (finish hdr.tables[m.gSel]! m.zn m.zvec r) (cont hdr L2 m fuel es e)) :
    Next level hdr r₀ ((Parser.lookup L2).run.run m) := by
  unfold Parser.lookup
  rw [gets_bind_run]
  simp only [hF.tables]
  by_cases hz : m.zn > longestCode
  · simp only [hz, ↓reduceIte, stop_run]
    trivial
  have hz' : ¬ m.zn > 20 := hz
  simp only [hz, ↓reduceIte]
  by_cases hl : (m.zvec : Int) ≤ (hdr.tables[m.gSel]!).limit[m.zn]!
  · simp only [hl, ↓reduceIte]
    unfold finish at heq
    rw [extend_stop _ _ _ _ hz' hl] at heq
    simp only at heq
    split_ifs with hidx
    · trivial
    rw [ite_eq_right hidx] at heq
    exact afterSym_next halpha hL2 hF hR hrun hnot heq
  · simp only [hl, ↓reduceIte, modify_bind_run, pure_run]
    have hfirst : ¬ (L2 = .mtf1 ∨ L2 = .mtf3 ∨ L2 = .mtf5) := by
      rcases hL2 with h | h | h <;> simp_all
    refine ⟨r, fuel, es, e, ⟨?_, { hF with }, hR, ?_, fun h => absurd h hfirst, hrun, hnot⟩⟩
    · rcases hL2 with h | h | h <;> simp [h, IsSym]
    · rw [heq, symPart_more hfirst]
      unfold finish symFrom
      rw [extend_step _ _ _ _ hz' hl]
      rcases r.readBit with err | ⟨b, r'⟩ <;> rfl

/-- One bit read with `readBits` is the bit `readBit` reads. -/
theorem readBit_of_readBits {r r' : BitReader} {v : UInt32} (h : r.readBits 1 = .ok (v, r')) :
    ∃ b : Bool, r.readBit = .ok (b, r') ∧ v.toNat = if b then 1 else 0 := by
  have hrem : 1 ≤ r.remaining := by
    by_contra hc
    rw [readBits_eof r 1 (by omega) (by omega)] at h
    cases h
  obtain ⟨v', h', hv'⟩ := readBits_ok r 1 (by omega) (by omega) hrem
  rw [h'] at h
  cases h
  have hend : r.atEnd = false := by
    simp only [BitReader.atEnd, decide_eq_false_iff_not, not_le]
    simp only [BitReader.remaining] at hrem
    omega
  refine ⟨bitAt r.data r.pos, readBit_eq r hend, ?_⟩
  rw [hv', bits_cons r hend, List.take_succ_cons, List.take_zero]
  cases bitAt r.data r.pos <;> rfl

/-- The arm reading a symbol's first `zn` bits (`GET_BITS(label1, zvec, zn)`,
`decompress.c:89`): the one-shot `decodeSym` reads the same bits, then looks them up. -/
theorem symBits_next {L1 L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (hpair : (L1 = .mtf1 ∧ L2 = .mtf2) ∨ (L1 = .mtf3 ∧ L2 = .mtf4) ∨ (L1 = .mtf5 ∧ L2 = .mtf6))
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20)
    (hA : At level hdr r₀ L1 m r fuel es e) :
    Next level hdr r₀ ((Parser.symBits L1 L2).run.run m) := by
  have hfirst : L1 = .mtf1 ∨ L1 = .mtf3 ∨ L1 = .mtf5 := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hzn := hA.zn hfirst
  unfold Parser.symBits
  rw [gets_bind_run, run_bind]
  rcases hg : (getBits L1 m.zn).run.run m with ⟨err | v, m₁⟩
  · rw [getBits_err L1 m.zn m m₁ err hg]
    trivial
  obtain ⟨r₁, hrb, hR₁, hm₁⟩ := getBits_ok L1 m.zn (by rw [hzn]; have := hmin m.gSel; omega)
    m r hA.reads v m₁ hg
  rw [← hm₁] at hR₁ ⊢
  simp only [modify_bind_run]
  have heq := hA.eq
  rw [symPart_first hfirst, decodeSym_eq, ← hzn, hrb] at heq
  have hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6 := by
    rcases hpair with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hrun : (L1 = .mtf3 ∨ L1 = .mtf4) ↔ (L2 = .mtf3 ∨ L2 = .mtf4) := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  refine lookup_next halpha hL2 { hA.fixed with } hR₁ (fun h => hA.inRun (hrun.2 h))
    (fun h => hA.notRun (fun h' => h (hrun.1 h'))) ?_
  rw [heq]
  by_cases hr : L1 = .mtf3 ∨ L1 = .mtf4
  · rw [cont_run hr, cont_run (hrun.1 hr)]
  · rw [cont_loop hr, cont_loop (fun h => hr (hrun.2 h))]

/-- The arm reading one more bit of a symbol (`GET_BIT(label2, zj)`, `decompress.c:95-96`): the
one-shot decoder reads the same bit, then looks the code up. -/
theorem symBit_next {L2 : Pc} {m : State} {r : BitReader} {fuel es e : Nat}
    (hL2 : L2 = .mtf2 ∨ L2 = .mtf4 ∨ L2 = .mtf6)
    (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hA : At level hdr r₀ L2 m r fuel es e) :
    Next level hdr r₀ ((Parser.symBit L2).run.run m) := by
  have hfirst : ¬ (L2 = .mtf1 ∨ L2 = .mtf3 ∨ L2 = .mtf5) := by
    rcases hL2 with h | h | h <;> simp [h]
  unfold Parser.symBit
  rw [run_bind]
  rcases hg : (getBits L2 1).run.run m with ⟨err | v, m₁⟩
  · rw [getBits_err L2 1 m m₁ err hg]
    trivial
  obtain ⟨r₁, hrb, hR₁, hm₁⟩ := getBits_ok L2 1 (by omega) m r hA.reads v m₁ hg
  rw [← hm₁] at hR₁ ⊢
  simp only [modify_bind_run]
  obtain ⟨b, hb, hv⟩ := readBit_of_readBits hrb
  have heq := hA.eq
  rw [symPart_more hfirst, symFrom, hb] at heq
  refine lookup_next halpha hL2 { hA.fixed with } hR₁ hA.inRun hA.notRun ?_
  rw [heq]
  have hz : ((m.zvec * 2 + v.toNat : Nat) : Int) = (m.zvec : Int) * 2 + if b then 1 else 0 := by
    rw [hv]
    cases b <;> simp
  simp only [hz]
  by_cases hr : L2 = .mtf3 ∨ L2 = .mtf4
  · rw [cont_run hr, cont_run hr]
  · rw [cont_loop hr, cont_loop hr]

/-- Every symbol arm, from where `Inv` holds, ends as `Next` says. -/
theorem arm_next {pc : Pc} {m : State} (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20) (hI : Inv level hdr r₀ pc m) :
    Next level hdr r₀ ((Parser.arm pc).run.run m) := by
  obtain ⟨r, fuel, es, e, hA⟩ := hI
  rcases hA.isSym with h | h | h | h | h | h <;> subst h
  · exact symBits_next (Or.inl ⟨rfl, rfl⟩) halpha hmin hA
  · exact symBit_next (Or.inl rfl) halpha hA
  · exact symBits_next (Or.inr (Or.inl ⟨rfl, rfl⟩)) halpha hmin hA
  · exact symBit_next (Or.inr (Or.inl rfl)) halpha hA
  · exact symBits_next (Or.inr (Or.inr ⟨rfl, rfl⟩)) halpha hmin hA
  · exact symBit_next (Or.inr (Or.inr rfl)) halpha hA

/-- `Inv` holds all along the arms. -/
theorem steps_inv (halpha : hdr.alphaSize = hdr.usedBytes.size + 2)
    (hmin : ∀ i : Nat, (hdr.tables[i]!).minLen ≤ 20) {pc pc' : Pc} {m m' : State}
    (hs : Steps pc m pc' m') (hI : Inv level hdr r₀ pc m) : Inv level hdr r₀ pc' m' := by
  induction hs with
  | refl => exact hI
  | tail _ harm ih =>
    have h := arm_next halpha hmin ih
    rw [harm] at h
    exact h

/-- A table of a header as `Header.parse` makes it starts reading at 20 bits at most; past the
tables, `[i]!` is the default table, which starts at 0. -/
theorem minLen_le (hmin : ∀ t ∈ hdr.tables.toList, 1 ≤ t.minLen ∧ t.minLen ≤ 20) (i : Nat) :
    (hdr.tables[i]!).minLen ≤ 20 := by
  by_cases hi : i < hdr.tables.size
  · rw [getElem!_pos hdr.tables i hi]
    exact (hmin _ (Array.getElem_mem_toList hi)).2
  · rw [getElem!_neg hdr.tables i hi]
    exact Nat.zero_le _

/-- At `mtf1`, just after the block's header, the parser is where `Symbols.decode` starts. -/
theorem inv_start {m : State} (hS : SymStart level hdr r₀ m) : Inv level hdr r₀ .mtf1 m := by
  have hl := hS.levelOk
  have hF : Fixed level hdr m :=
    ⟨hS.blockSize, hS.crc, hS.rand, hS.origPtr, hS.used, hS.nSel, hS.selector, hS.tables,
      hS.nblockMAX, by rw [hS.gSel, hS.groupsUsed], by rw [hS.tt]; exact Nat.zero_le _⟩
  refine ⟨r₀, 100000 * level + 1, 0, 0, ⟨by unfold IsSym; simp, hF, hS.reads, ?_,
    fun _ => by rw [hS.zn, hS.gSel], fun h => by simp at h,
    fun _ => by rw [hS.tt, hS.nblockMAX]; simp⟩⟩
  rw [decode_eq level hdr r₀ hl, symPart_first (by simp), cont_loop (by simp)]
  have hsel : ¬ hdr.selectors.size ≤ 0 := by have := hS.selPos; omega
  unfold nextSym
  simp only [beq_self_eq_true, Bool.true_and, ge_iff_le, hsel, decide_false, Bool.false_eq_true,
    ↓reduceIte, Nat.zero_add, Nat.sub_self, hS.gSel, hS.groupsUsed, hS.groupPos, hS.nblockMAX,
    hS.tt, hS.unzftab, hS.mtf]
  rcases decodeSym hdr.tables[hdr.selectors[0]!]! r₀ with err | ⟨s, r'⟩ <;> rfl

end

/-- The arms from `.mtf1` to the block's end read the symbols as `Symbols.decode` does, and
`Parser.finishBlock` hands over `outInit`'s state (`decompress.c:354-584`). -/
theorem symbols_phase (level : Nat) (hdr : Header) (r : BitReader) (m₁ : State)
    (hS : SymStart level hdr r m₁) {pc₂ : Pc} {m₂ : State} {o : Output.State} {m₃ : State}
    (hs : Steps .mtf1 m₁ pc₂ m₂) (hh : Halts pc₂ m₂ (.block o) m₃) :
    ∃ (b : Bzip2.Oracle.Decompress.Symbols.Block) (r' : BitReader),
      Bzip2.Oracle.Decompress.Symbols.decode level hdr r = .ok (b, r') ∧ outInit hdr b = .ok o ∧
      Reads m₃ r' ∧ m₃.blockSize100k = m₁.blockSize100k := by
  have hmin := minLen_le (hdr := hdr) hS.minLen
  have hI := steps_inv hS.alpha hmin hs (inv_start hS)
  have h := arm_next hS.alpha hmin hI
  rw [hh] at h
  obtain ⟨b, r', h1, h2, h3, h4⟩ := h
  exact ⟨b, r', h1, h2, h3, h4.trans hS.blockSize.symm⟩

end Bzip2.Proofs.StreamInvariance.Symbols
