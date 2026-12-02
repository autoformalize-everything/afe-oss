import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.Huffman.Bits
import Bzip2.Proofs.StreamInvariance.Machine.Fill
import Bzip2.Proofs.StreamInvariance.Machine.Post

/-!
# Stream invariance: the resumable parser's machine

The definitions here are final: `Reads` (the machine has taken the bits of a reader before its
position), `Arm`, `Halts` and `Steps` (the arms of `Parser.arm`, one at a time), `win` (the
window of a call), `core` (a state without what a parse never reads), `IsSym`, `IsMagic`
(labels).

What is proved: `getBits_ok`, a `GET_BITS` (`decompress.c:43-65`) that finds its bits is
`BitReader.readBits` on the bits the machine `Reads` (the loop and the arithmetic are
`Bzip2.Proofs.StreamInvariance.Machine.Fill`); `run_halts`, a call of `Parser.run` that does not
end in `Ret.needInput` is arms (`Steps`) and then an arm that `Halts`, because `go` out of fuel
ends in `Ret.needInput`; and the facts about which arm can go where
(`Bzip2.Proofs.StreamInvariance.Machine.Post.holds_arm`): only `ccrc4` ends the stream
(`decompress.c:611-612`), only the symbol arms end the call with a block (`decompress.c:494-584`),
the stream header is left only through `blkhdr1` (`decompress.c:197-222`) and the symbols are
entered only at `mtf1` (`decompress.c:354-380`).
-/

namespace Bzip2.Proofs.StreamInvariance.Machine

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.Huffman.Bits
  Bzip2.Proofs.StreamInvariance.Machine.Fill Bzip2.Proofs.StreamInvariance.Machine.Post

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
  obtain ⟨hi, he, hp, hl, hrp, hb⟩ := hR
  have hinv : FillInv r.data n { m with pc := label } :=
    ⟨hi, he, hp, by simp only; omega, by simp only; omega,
      by simp only; rw [show 8 * m.pos - m.bsLive = r.pos by omega]; exact hb⟩
  obtain ⟨⟨hi1, he1, hp1, hl1, hl81, hb1⟩, hm1, hpos1, -⟩ :=
    fill_spec r.data n hn { m with pc := label } hinv
  rw [getBits_run] at h
  generalize fill { m with pc := label } n = m1 at h hi1 he1 hp1 hl1 hl81 hb1 hm1 hpos1
  split at h
  · rename_i hge
    obtain ⟨hv, hm'⟩ := Prod.mk.inj h
    injection hv with hv
    subst hm'
    simp only at hpos1
    have hstart : 8 * m1.pos - m1.bsLive = r.pos := by omega
    rw [hstart] at hb1
    have hsplit := valAt_add r.data r.pos n (m1.bsLive - n)
    rw [show n + (m1.bsLive - n) = m1.bsLive by omega] at hsplit
    have hlo := valAt_lt r.data (r.pos + n) (m1.bsLive - n)
    obtain ⟨w, hw, hwv⟩ := readBits_val r n (by omega) (by omega)
    refine ⟨{ r with pos := r.pos + n }, ?_, ⟨hi1, he1, hp1, by simp only; omega,
      by simp only; omega, ?_⟩, ?_⟩
    · rw [hw]
      congr 2
      apply UInt32.toNat_inj.mp
      rw [hwv, ← hv, take_top _ _ _ (by omega) hn hge, hb1, hsplit, Nat.add_comm,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, Nat.zero_add]
    · simp only
      have hdvd : 2 ^ (m1.bsLive - n) ∣ 2 ^ m1.bsLive := Nat.pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdvd, hb1, hsplit, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlo]
    · rw [hm1]
  · cases h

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
  induction h₂ with
  | refl => exact h₁
  | tail _ ha ih => exact .tail ih ha

/-- An arm, then arms, are arms. -/
theorem Steps.head {pc₁ pc₂ pc₃ : Pc} {m₁ m₂ m₃ : State} (h₁ : Arm pc₁ m₁ pc₂ m₂)
    (h₂ : Steps pc₂ m₂ pc₃ m₃) : Steps pc₁ m₁ pc₃ m₃ :=
  Steps.trans (.tail (.refl _ _) h₁) h₂

/-- `go` with any fuel: a call that ends in anything but `needInput` runs some arms, and then one
that halts. -/
theorem go_halts {ret : Ret} {m' : State} (hne : ¬ ret.IsNeed) :
    ∀ (fuel : Nat) (pc : Pc) (m : State), (Parser.go fuel pc).run.run m = (.error ret, m') →
      ∃ pc₁ m₁, Steps pc m pc₁ m₁ ∧ Halts pc₁ m₁ ret m'
  | 0, _, _, h => by
    cases h
    exact absurd trivial hne
  | fuel + 1, pc, m, h => by
    rw [Parser.go, run_bind] at h
    rcases ha : (Parser.arm pc).run.run m with ⟨_ | next, m₁⟩
    · rw [ha] at h
      cases h
      exact ⟨pc, m, .refl _ _, ha⟩
    · rw [ha] at h
      obtain ⟨pc₂, m₂, hs, hh⟩ := go_halts hne fuel next m₁ h
      exact ⟨pc₂, m₂, Steps.head ha hs, hh⟩

/-- The parser's call, as the arms it runs: a call that ends in anything but `needInput` runs
some arms, and then one that halts. -/
theorem run_halts {m : State} {ret : Ret} {m' : State} (h : Parser.run m = (ret, m'))
    (hne : ¬ ret.IsNeed) : ∃ pc₁ m₁, Steps m.pc m pc₁ m₁ ∧ Halts pc₁ m₁ ret m' := by
  unfold Parser.run at h
  dsimp only at h
  rcases hg : (Parser.go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).run.run m with ⟨_ | _, m₂⟩
  · rw [hg] at h
    cases h
    exact go_halts hne _ _ _ hg
  · rw [hg] at h
    cases h
    exact absurd trivial hne

/-- How an arm ends the call is one of the ways `ErrOk` allows. -/
theorem Halts.errOk {pc : Pc} {m m' : State} {ret : Ret} (h : Halts pc m ret m') :
    ErrOk pc ret := by
  have := (holds_arm pc).out m
  rw [show (Parser.arm pc).run.run m = (.error ret, m') from h] at this
  exact this

/-- Where an arm goes on is one of the labels `NextOk` allows. -/
theorem Arm.nextOk {pc pc' : Pc} {m m' : State} (h : Arm pc m pc' m') : NextOk pc pc' := by
  have := (holds_arm pc).out m
  rw [show (Parser.arm pc).run.run m = (.ok pc', m') from h] at this
  exact this

/-- Only the arm of the stored combined CRC's last byte ends the stream. -/
theorem halts_streamEnd {pc : Pc} {m m' : State} (h : Halts pc m .streamEnd m') : pc = .ccrc4 :=
  h.errOk

/-- Only the symbol arms end the call with a block. -/
theorem halts_block {pc : Pc} {m m' : State} {o : Output.State} (h : Halts pc m (.block o) m') :
    IsSym pc :=
  h.errOk

/-- From a stream header label, the arms stay in the stream header or have passed `blkhdr1`. -/
theorem steps_magic_or {p pc : Pc} {m m₁ : State} (hs : Steps p m pc m₁) (hp : IsMagic p) :
    IsMagic pc ∨ ∃ ma, Steps p m .blkhdr1 ma ∧ Steps .blkhdr1 ma pc m₁ := by
  induction hs with
  | refl => exact Or.inl hp
  | tail hs' ha ih =>
    rcases ih with h | ⟨ma, h₁, h₂⟩
    · rcases ha.nextOk.1 h with h' | h'
      · exact Or.inl h'
      · subst h'
        exact Or.inr ⟨_, .tail hs' ha, .refl _ _⟩
    · exact Or.inr ⟨ma, h₁, .tail h₂ ha⟩

/-- From a label that is not a symbol label, the arms reach symbol labels only through
`mtf1`. -/
theorem steps_sym_or {p pc : Pc} {m m₁ : State} (hs : Steps p m pc m₁) (hp : ¬ IsSym p) :
    ¬ IsSym pc ∨ ∃ mb, Steps p m .mtf1 mb ∧ Steps .mtf1 mb pc m₁ := by
  induction hs with
  | refl => exact Or.inl hp
  | tail hs' ha ih =>
    rcases ih with h | ⟨mb, h₁, h₂⟩
    · rcases ha.nextOk.2 h with h' | h'
      · exact Or.inl h'
      · subst h'
        exact Or.inr ⟨_, .tail hs' ha, .refl _ _⟩
    · exact Or.inr ⟨mb, h₁, .tail h₂ ha⟩

/-- From the first label to a label past the stream header, the arms pass the stream header's
last label, the first of a block. -/
theorem steps_magic {pc : Pc} {m m₁ : State} (hs : Steps .magic1 m pc m₁) (hpc : ¬ IsMagic pc) :
    ∃ ma, Steps .magic1 m .blkhdr1 ma ∧ Steps .blkhdr1 ma pc m₁ := by
  rcases steps_magic_or hs (Or.inl rfl) with h | h
  · exact absurd h hpc
  · exact h

/-- From the first label of a block to a symbol arm, the arms pass `mtf1`, where the symbols
start. -/
theorem steps_sym {pc : Pc} {m m₁ : State} (hs : Steps .blkhdr1 m pc m₁) (hpc : IsSym pc) :
    ∃ mb, Steps .blkhdr1 m .mtf1 mb ∧ Steps .mtf1 mb pc m₁ := by
  rcases steps_sym_or hs (by simp [IsSym]) with h | h
  · exact absurd hpc h
  · exact h

end Bzip2.Proofs.StreamInvariance.Machine
