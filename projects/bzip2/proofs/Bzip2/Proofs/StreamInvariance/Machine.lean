import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.Huffman.Bits

/-!
# Stream invariance: the resumable parser's machine (STUB)

STUB: statements only, owned by the fork that proves them. The definitions here are final:
`Reads` (the machine has taken the bits of a reader before its position), `Arm`, `Halts` and
`Steps` (the arms of `Parser.arm`, one at a time), `win` (the window of a call), `core` (a state
without what a parse never reads), `IsSym`, `IsMagic` (labels).
-/

namespace Bzip2.Proofs.StreamInvariance.Machine

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.Huffman.Bits

/-- The machine `m` has taken, of the bytes of `r.data`, exactly those before the one holding
bit `r.pos`: the window is all of `r.data`, fewer than 8 bits are live, and they are the bits of
`r.data` from `r.pos` on (the low `bsLive` bits of `bsBuff`). -/
def Reads (m : State) (r : BitReader) : Prop :=
  m.inp = r.data ∧ m.inEnd = r.data.size ∧ m.pos ≤ r.data.size ∧ m.bsLive < 8 ∧
    r.pos + m.bsLive = 8 * m.pos ∧ m.bsBuff.toNat % 2 ^ m.bsLive = valAt r.data r.pos m.bsLive

/-- `m` with the window `[p, e)` of `input` installed, as `Decompress.stepAt` does. -/
def win (m : State) (input : ByteArray) (p e : Nat) : State :=
  { m with inp := input, pos := p, inEnd := e }

/-- The arm of the label `pc` ends, on the state `m`, with the label `pc'` and the state `m'`. -/
def Arm (pc : Pc) (m : State) (pc' : Pc) (m' : State) : Prop :=
  ((Parser.arm pc).run.run m) = (.ok pc', m')

/-- The arm of the label `pc` ends the call with `ret`, on the state `m`, leaving `m'`. -/
def Halts (pc : Pc) (m : State) (ret : Ret) (m' : State) : Prop :=
  ((Parser.arm pc).run.run m) = (.error ret, m')

/-- Arms run one after the other: from the label `pc` and the state `m` to `pc'` and `m'`. -/
inductive Steps : Pc → State → Pc → State → Prop
  /-- No arm. -/
  | refl (pc : Pc) (m : State) : Steps pc m pc m
  /-- One more arm. -/
  | tail {pc : Pc} {m : State} {pc₁ : Pc} {m₁ : State} {pc₂ : Pc} {m₂ : State} :
      Steps pc m pc₁ m₁ → Arm pc₁ m₁ pc₂ m₂ → Steps pc m pc₂ m₂

/-- `ret` is `Ret.needInput`. -/
def _root_.Bzip2.Oracle.Stream.Decompress.Machine.Ret.IsNeed : Ret → Prop
  | .needInput => True
  | _ => False

/-- `m` without what a parse never reads: the mode, the allocator and which arrays exist. -/
def core (m : State) : State :=
  { m with small := false, alloc := {}, hasTt := false, hasLl16 := false, hasLl4 := false }

/-- The labels of the symbol arms, `mtf1` to `mtf6`. -/
def IsSym (pc : Pc) : Prop :=
  pc = .mtf1 ∨ pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6

/-- The labels of the arms that read the stream header, `magic1` to `magic4`. -/
def IsMagic (pc : Pc) : Prop :=
  pc = .magic1 ∨ pc = .magic2 ∨ pc = .magic3 ∨ pc = .magic4

/-! ### The reads -/

/-- `GET_BITS`, when it takes the bits it needs from the window, takes them from `r` and moves
nothing else. -/
theorem getBits_ok (label : Pc) (n : Nat) (hn : n ≤ 24) (m : State) (r : BitReader)
    (hR : Reads m r) (v : UInt32) (m' : State)
    (h : (getBits label n).run.run m = (.ok v, m')) :
    ∃ r', r.readBits n = .ok (v, r') ∧ Reads m' r' ∧
      { m with pc := label, bsBuff := m'.bsBuff, bsLive := m'.bsLive, pos := m'.pos } = m' := by
  sorry

/-- `Reads` only looks at the window and the bit buffer. -/
theorem Reads.congr {m m' : State} {r : BitReader} (h : Reads m r) (hi : m'.inp = m.inp)
    (hp : m'.pos = m.pos) (he : m'.inEnd = m.inEnd) (hb : m'.bsBuff = m.bsBuff)
    (hl : m'.bsLive = m.bsLive) : Reads m' r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hi ▸ h1, he ▸ h2, hp ▸ h3, hl ▸ h4, hl ▸ hp ▸ h5, hb ▸ hl ▸ h6⟩

/-! ### The arms of a call -/

/-- Arms after arms are arms. -/
theorem Steps.trans {pc₁ pc₂ pc₃ : Pc} {m₁ m₂ m₃ : State} (h₁ : Steps pc₁ m₁ pc₂ m₂)
    (h₂ : Steps pc₂ m₂ pc₃ m₃) : Steps pc₁ m₁ pc₃ m₃ := by
  sorry

/-- The parser's call, as the arms it runs: a call that ends in anything but `needInput` runs
some arms, and then one that halts. -/
theorem run_halts {m : State} {ret : Ret} {m' : State} (h : Parser.run m = (ret, m'))
    (hne : ¬ ret.IsNeed) : ∃ pc₁ m₁, Steps m.pc m pc₁ m₁ ∧ Halts pc₁ m₁ ret m' := by
  sorry

/-- Only the arm of the stored combined CRC's last byte ends the stream. -/
theorem halts_streamEnd {pc : Pc} {m m' : State} (h : Halts pc m .streamEnd m') : pc = .ccrc4 := by
  sorry

/-- Only the symbol arms end the call with a block. -/
theorem halts_block {pc : Pc} {m m' : State} {o : Output.State} (h : Halts pc m (.block o) m') :
    IsSym pc := by
  sorry

/-- From the first label to a label past the stream header, the arms pass the stream header's
last label, the first of a block. -/
theorem steps_magic {pc : Pc} {m m₁ : State} (hs : Steps .magic1 m pc m₁) (hpc : ¬ IsMagic pc) :
    ∃ ma, Steps .magic1 m .blkhdr1 ma ∧ Steps .blkhdr1 ma pc m₁ := by
  sorry

/-- From the first label of a block to a symbol arm, the arms pass `mtf1`, where the symbols
start. -/
theorem steps_sym {pc : Pc} {m m₁ : State} (hs : Steps .blkhdr1 m pc m₁) (hpc : IsSym pc) :
    ∃ mb, Steps .blkhdr1 m .mtf1 mb ∧ Steps .mtf1 mb pc m₁ := by
  sorry

end Bzip2.Proofs.StreamInvariance.Machine
