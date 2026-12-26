import fn.BZ2_decompress.Run

/-!
# `BZ2_bzDecompress`, how often the loop runs: the bits one call of the parser takes

`Parser.run` is the Oracle's `BZ2_decompress` (`decompress.c:106-647`). This module counts, over
one call of it, the bits it takes (`Took`) against the blocks it starts (`bumpN`, the increment
of `s->currBlockNo`, `decompress.c:237`). The counting is `parser_counts`:

    80 * bumpN m.pc m'.pc + owed m'.pc ≤ owed m.pc + u      (u bits taken)

A block is paid for with 80 bits, the six bytes of its magic (`decompress.c:222-235`) and the
four of its CRC (`decompress.c:242-249`), but it is counted after the sixth. `owed pc` is 32 plus
the bits of a block header read at `pc` and not paid for: 32 plus 8 for each byte of a magic read,
and, in the CRC, 8 for each byte of it read (the block is counted and 32 bits short).
So a call from `blkhdr1` that ends with a block takes at least 80 bits (`parser_block_80`), and
no call gives bits back (`parser_bits_le`). The results hold for every state: no invariant of the
parser is used.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser
open Bzip2.Bridge.Fn.BZ2_decompress (idx bump Late Reaches reaches_refl reaches_step late_of_arm)
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)
open Bzip2.Proofs.StreamInvariance.Resume.Arms (nb cont expectK)
open Bzip2.Proofs.StreamInvariance.Resume.Call (filled filled_pc arm_run)
open Bzip2.Proofs.StreamInvariance.Resume.Cont (SameIn cont_frame)
open Bzip2.Proofs.StreamInvariance.Resume.Run (go_zero go_succ run_iff)
open Bzip2.Proofs.StreamInvariance.Machine.Post (Holds holds_pure holds_stop holds_bind
  holds_pure_bind holds_stop_bind holds_modifyGet holds_modify holds_get holds_getBits holds_ite
  holds_ite_bind ErrOk Sym holds_arm)

/-! ## The bits taken -/

/-- `m'` is `m` after taking `u` bits of its input: the position moved forward inside the window,
and of the bits moved into the buffer, `u` are used. -/
structure Took (u : Nat) (m m' : Machine.State) : Prop where
  pos : m.pos ≤ m'.pos
  inEnd : m'.inEnd = m.inEnd
  window : m'.inEnd - m'.pos + (m'.pos - m.pos) = m.inEnd - m.pos
  used : m'.bsLive + u = m.bsLive + 8 * (m'.pos - m.pos)

theorem Took.refl (m : Machine.State) : Took 0 m m :=
  ⟨le_refl _, rfl, by omega, by omega⟩

theorem Took.trans {u v : Nat} {a b c : Machine.State} (h : Took u a b) (k : Took v b c) :
    Took (u + v) a c := by
  obtain ⟨p1, e1, w1, b1⟩ := h
  obtain ⟨p2, e2, w2, b2⟩ := k
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The bits left to read are those before, less those taken. -/
theorem Took.bits_add {u : Nat} {m m' : Machine.State} (h : Took u m m') :
    bits m' + u = bits m := by
  obtain ⟨p, e, w, b⟩ := h
  simp only [bits]
  omega

/-- Using `u` bits of the buffer, the window unmoved. -/
theorem took_same {u : Nat} {m m' : Machine.State} (hp : m'.pos = m.pos) (he : m'.inEnd = m.inEnd)
    (hb : m'.bsLive + u = m.bsLive) : Took u m m' :=
  ⟨by omega, he, by omega, by omega⟩

/-- `GET_BITS`' loop (`decompress.c:54-62`) takes bytes into the buffer and uses none. -/
theorem took_fill (n : Nat) : ∀ (k : Nat) (m : Machine.State), m.inEnd - m.pos = k →
    Took 0 m (fill m n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hk
    by_cases h : m.bsLive ≥ n ∨ m.inEnd ≤ m.pos
    · rw [fill, ite_eq_left h]
      exact Took.refl m
    · rw [fill, ite_eq_right h]
      have hlt : ¬ m.inEnd ≤ m.pos := fun c => h (Or.inr c)
      have one : Took 0 m
          { m with bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32,
                   bsLive := m.bsLive + 8, pos := m.pos + 1 } :=
        ⟨Nat.le_succ _, rfl, show m.inEnd - (m.pos + 1) + (m.pos + 1 - m.pos) = m.inEnd - m.pos by
          omega, show m.bsLive + 8 + 0 = m.bsLive + 8 * (m.pos + 1 - m.pos) by omega⟩
      exact one.trans (ih (m.inEnd - (m.pos + 1)) (by omega) _ rfl)

/-! ## An arm leaves its own label -/

/-- Every run of `x` leaves the label as it was. -/
structure KeepsPc {α : Type} (x : Machine.M α) : Prop where
  out : ∀ m, (x.run.run m).2.pc = m.pc

theorem keepsPc_pure {α : Type} (a : α) : KeepsPc (pure a : Machine.M α) := ⟨fun _ => rfl⟩

theorem keepsPc_stop {α : Type} (r : Ret) : KeepsPc (stop r : Machine.M α) := ⟨fun _ => rfl⟩

theorem keepsPc_bind {α β : Type} {x : Machine.M α} {f : α → Machine.M β} (hx : KeepsPc x)
    (hf : ∀ a, KeepsPc (f a)) : KeepsPc (x >>= f) := by
  constructor
  intro m
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind]
  rcases h : x.run.run m with ⟨_ | a, m1⟩
  · have := hx.out m
    rw [h] at this
    exact this
  · have := hx.out m
    rw [h] at this
    exact ((hf a).out m1).trans this

theorem keepsPc_modify {g : Machine.State → Machine.State} (h : ∀ m, (g m).pc = m.pc) :
    KeepsPc (modify g : Machine.M PUnit) := ⟨fun m => h m⟩

theorem keepsPc_modifyGet {α : Type} {g : Machine.State → α × Machine.State}
    (h : ∀ m, (g m).2.pc = m.pc) : KeepsPc (modifyGet g : Machine.M α) := ⟨fun m => h m⟩

theorem keepsPc_get : KeepsPc (get : Machine.M Machine.State) := ⟨fun _ => rfl⟩

theorem keepsPc_ite {α : Type} {c : Prop} [Decidable c] {a b : Machine.M α} (ha : c → KeepsPc a)
    (hb : ¬ c → KeepsPc b) : KeepsPc (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem keepsPc_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : Machine.M α}
    {f : α → Machine.M β} (ha : c → KeepsPc (a >>= f)) (hb : ¬ c → KeepsPc (b >>= f)) :
    KeepsPc ((if c then a else b) >>= f) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem keepsPc_pure_bind {α β : Type} {a : α} {f : α → Machine.M β} (h : KeepsPc (f a)) :
    KeepsPc (pure a >>= f) := by
  rw [pure_bind]; exact h

theorem keepsPc_stop_bind {α β : Type} {r : Ret} {f : α → Machine.M β} :
    KeepsPc (stop r >>= f) := ⟨fun _ => rfl⟩

/-- The code of an arm after its read does not set the label: only `GET_BITS` does
(`decompress.c:44`). -/
theorem keepsPc_cont (pc : Pc) (v : UInt32) : KeepsPc (cont pc v) := by
  cases pc <;>
    simp only [cont, expectK, Parser.mapDone, Parser.selectorsDone, Parser.codingCheck,
      Parser.symHead, Parser.startSymbols, Parser.groupDone, Parser.lookup, Parser.afterSym,
      Parser.topOfLoop, Parser.runDigit, Parser.byteSym, Parser.runEnd, Parser.finishBlock, gets,
      test, bind_assoc]
  all_goals
    repeat' (first
      | intro _
      | with_reducible apply keepsPc_stop
      | with_reducible apply keepsPc_pure
      | (with_reducible apply keepsPc_modify; intro _; rfl)
      | (with_reducible apply keepsPc_modifyGet; intro _; rfl)
      | (with_reducible apply keepsPc_modifyGet; intro _; (repeat' split) <;> rfl)
      | (with_reducible apply keepsPc_modify; intro _; split <;> rfl)
      | with_reducible apply keepsPc_get
      | with_reducible apply keepsPc_stop_bind
      | with_reducible apply keepsPc_pure_bind
      | with_reducible apply keepsPc_ite_bind
      | with_reducible apply keepsPc_bind
      | with_reducible apply keepsPc_ite
      | split)

/-- **One arm**: it takes `u` bits, leaves the state at its own label, and if it goes on it has
taken the `nb pc m` bits it reads. -/
theorem arm_took {pc : Pc} {m m' : Machine.State} {r : Except Ret Pc}
    (h : (Parser.arm pc).run.run m = (r, m')) :
    ∃ u, Took u m m' ∧ m'.pc = pc ∧ ∀ q, r = .ok q → u = nb pc m := by
  have hfill : Took 0 m (filled pc m) := by
    have h1 : Took 0 m { m with pc := pc } := took_same rfl rfl rfl
    exact h1.trans (took_fill (nb pc m) _ { m with pc := pc } rfl)
  rw [arm_run] at h
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    have use : Took (nb pc m) (filled pc m)
        { filled pc m with bsLive := (filled pc m).bsLive - nb pc m } :=
      took_same rfl rfl (show (filled pc m).bsLive - nb pc m + nb pc m = (filled pc m).bsLive by
        omega)
    have hpc := (keepsPc_cont pc (Bzip2.Proofs.StreamInvariance.Resume.Read.taken (filled pc m)
      (nb pc m))).out { filled pc m with bsLive := (filled pc m).bsLive - nb pc m }
    rw [h] at hpc
    obtain ⟨-, hp, he, -, hl⟩ := cont_frame h
    have rest : Took 0 { filled pc m with bsLive := (filled pc m).bsLive - nb pc m } m' :=
      took_same hp he hl
    have all := (hfill.trans use).trans rest
    exact ⟨_, all, hpc.trans (filled_pc pc m), fun _ _ => by omega⟩
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨0, hfill, filled_pc pc m, fun q c => by cases c⟩

/-! ## Blocks started against bits taken -/

/-- 32 plus the bits of a block header read at the label `pc` and not paid for (negative in the
block CRC, where the block is counted and not yet read): see the module doc. -/
def owed (pc : Pc) : Nat :=
  if 4 ≤ idx pc ∧ idx pc ≤ 9 then 32 + 8 * (idx pc - 4)
  else if 10 ≤ idx pc ∧ idx pc ≤ 13 then 8 * (idx pc - 10)
  else 32

/-- `bump` (`fn/BZ2_decompress/Run.lean`) as a number. -/
def bumpN (pc pl : Pc) : Nat := if idx pc ≤ 9 ∧ 10 ≤ idx pl ∧ idx pl ≤ 31 then 1 else 0

theorem bump_eq (pc pl : Pc) : bump pc pl = BitVec.ofNat 32 (bumpN pc pl) := by
  unfold bump bumpN
  split <;> rfl

theorem bumpN_self (pc : Pc) : bumpN pc pc = 0 := by
  unfold bumpN
  rw [ite_eq_right (by omega)]

theorem bumpN_step {pc q pl : Pc} (late : Late pc q) (h : Reaches q pl) :
    bumpN pc pl = (if pc = .blkhdr6 then 1 else 0) + bumpN q pl := by
  have h6 : pc = .blkhdr6 ↔ idx pc = 9 := by cases pc <;> decide
  obtain ⟨a, b, c, d, e, f⟩ := late
  obtain ⟨r1, r2, r3⟩ := h
  have e' : idx pc ≤ 9 → 10 ≤ idx q → idx q ≤ 31 → idx pc = 9 := fun x y z => h6.1 (e x y z)
  simp only [bumpN, h6]
  split <;> split <;> split <;> omega

/-- The labels of the stream header, the block header and the block CRC go on where they should:
what an arm of them may go on at, paid with the 8 bits it reads. -/
theorem holds_header (pc : Pc) (h : idx pc ≤ 13) :
    Holds (fun _ => True)
      (fun q => (if pc = .blkhdr6 then 80 else 0) + owed q ≤ owed pc + 8) (Parser.arm pc) := by
  cases pc
  all_goals try exact absurd h (by decide)
  all_goals
    simp only [Parser.arm, Parser.expect, Parser.levelByte, Parser.blockCrcByte, gets,
      bind_assoc]
    repeat' (first
      | intro _
      | with_reducible apply holds_stop
      | with_reducible apply holds_pure
      | with_reducible apply holds_getBits
      | with_reducible apply holds_modify
      | with_reducible apply holds_modifyGet
      | with_reducible apply holds_get
      | with_reducible apply holds_stop_bind
      | with_reducible apply holds_pure_bind
      | with_reducible apply holds_ite_bind
      | with_reducible apply holds_bind
      | with_reducible apply holds_ite)
    all_goals first | exact True.intro | decide

/-- An arm that goes on pays for the block it starts, if it starts one, with the bits it
reads. -/
theorem arm_pays {pc q : Pc} {m m' : Machine.State}
    (h : (Parser.arm pc).run.run m = (.ok q, m')) :
    (if pc = .blkhdr6 then 80 else 0) + owed q ≤ owed pc + nb pc m := by
  by_cases hp : idx pc ≤ 13
  · have hnb : nb pc m = 8 := by
      cases pc <;> first | rfl | exact absurd hp (by decide)
    have := (holds_header pc hp).out m
    rw [h] at this
    rw [hnb]
    exact this
  · have late := late_of_arm h
    have h6 : pc ≠ .blkhdr6 := by rintro rfl; exact hp (by decide)
    have hpc : owed pc = 32 := by
      unfold owed
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hq : 10 ≤ idx q := late.2.1 (by omega)
    have hq32 : owed q ≤ 32 := by
      unfold owed
      rw [ite_eq_right (by omega)]
      split <;> omega
    rw [ite_eq_right h6, hpc]
    omega

/-! ## A call of the parser -/

/-- The arms from `pc` on: the bits taken pay for the block started. -/
theorem go_counts {r : Except Ret Unit} {m' : Machine.State} :
    ∀ (f : Nat) (pc : Pc) (m : Machine.State), 0 < f → (go f pc).run.run m = (r, m') →
    ∃ u, Took u m m' ∧ 80 * bumpN pc m'.pc + owed m'.pc ≤ owed pc + u ∧ Reaches pc m'.pc
  | 0, _, _, h0, _ => absurd h0 (by omega)
  | f + 1, pc, m, _, h => by
    rw [go_succ] at h
    rcases ha : (Parser.arm pc).run.run m with ⟨e | q, m₁⟩
    · rw [ha] at h
      cases h
      obtain ⟨u, t, hpc, -⟩ := arm_took ha
      refine ⟨u, t, ?_, hpc.symm ▸ reaches_refl pc⟩
      rw [hpc, bumpN_self]
      omega
    · rw [ha] at h
      obtain ⟨u, t, hpc, hu⟩ := arm_took ha
      cases f with
      | zero =>
        change (go 0 q).run.run m₁ = (r, m') at h
        rw [go_zero] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        refine ⟨u, t, ?_, hpc.symm ▸ reaches_refl pc⟩
        rw [hpc, bumpN_self]
        omega
      | succ f =>
        obtain ⟨v, t', hb, hr⟩ := go_counts (f + 1) q m₁ (by omega) h
        have late := late_of_arm ha
        have pays := arm_pays ha
        have := hu q rfl
        refine ⟨u + v, t.trans t', ?_, reaches_step late hr⟩
        rw [bumpN_step late hr]
        by_cases h6 : pc = .blkhdr6
        · rw [ite_eq_left h6] at pays ⊢
          omega
        · rw [ite_eq_right h6] at pays ⊢
          omega

/-- How the arms end the call, at the label they leave: a block at a symbol label
(`decompress.c:494-584`), the end of the stream at `ccrc4` (`decompress.c:611-612`). -/
theorem go_errOk {e : Ret} {m' : Machine.State} (hne : e ≠ .needInput) :
    ∀ (f : Nat) (pc : Pc) (m : Machine.State), (go f pc).run.run m = (.error e, m') →
    ErrOk m'.pc e
  | 0, pc, m, h => by
    rw [go_zero] at h
    cases h
    exact absurd rfl hne
  | f + 1, pc, m, h => by
    rw [go_succ] at h
    rcases ha : (Parser.arm pc).run.run m with ⟨e' | q, m₁⟩
    · rw [ha] at h
      cases h
      obtain ⟨-, -, hpc, -⟩ := arm_took ha
      have := (holds_arm pc).out m
      rw [ha] at this
      rw [hpc]
      exact this
    · rw [ha] at h
      exact go_errOk hne f q m₁ h

/-- **A call of the parser**: the bits it takes pay for the block it starts, if it starts one. -/
theorem parser_counts {m m' : Machine.State} {ret : Ret} (h : Parser.run m = (ret, m')) :
    ∃ u, Took u m m' ∧ 80 * bumpN m.pc m'.pc + owed m'.pc ≤ owed m.pc + u := by
  obtain ⟨u, t, hb, -⟩ := go_counts _ _ m (by omega) (run_iff.1 h)
  exact ⟨u, t, hb⟩

/-- A call that ends with a block ends at a symbol label. -/
theorem parser_block_pc {m m' : Machine.State} {o : Output.State}
    (h : Parser.run m = (.block o, m')) : 26 ≤ idx m'.pc ∧ idx m'.pc ≤ 31 := by
  have : Sym m'.pc := go_errOk (by simp) _ _ m (run_iff.1 h)
  rcases this with h | h | h | h | h | h <;> rw [h] <;> decide

/-- A call that ends the stream ends at the last byte of the combined CRC. -/
theorem parser_streamEnd_pc {m m' : Machine.State} (h : Parser.run m = (.streamEnd, m')) :
    m'.pc = .ccrc4 :=
  go_errOk (by simp) _ _ m (run_iff.1 h)

/-- **No call gives bits back**: from any state, the bits taken are not negative. -/
theorem parser_bits_le {m m' : Machine.State} {ret : Ret} (h : Parser.run m = (ret, m')) :
    bits m' ≤ bits m := by
  obtain ⟨u, t, -⟩ := parser_counts h
  have := t.bits_add
  omega

/-- **A block takes input**: a call from `blkhdr1` that ends with a block takes at least 80
bits. -/
theorem parser_block_80 {m m' : Machine.State} {o : Output.State} (hpc : m.pc = .blkhdr1)
    (h : Parser.run m = (.block o, m')) : bits m' + 80 ≤ bits m := by
  obtain ⟨u, t, hb⟩ := parser_counts h
  have hs := parser_block_pc h
  have h4 : idx Pc.blkhdr1 = 4 := rfl
  have hn : bumpN m.pc m'.pc = 1 := by
    unfold bumpN
    rw [hpc, ite_eq_left (by omega)]
  have h1 : owed m'.pc = 32 := by
    unfold owed
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h2 : owed m.pc = 32 := by rw [hpc]; rfl
  have := t.bits_add
  omega

end Bzip2.Bridge.Fn.BZ2_bzDecompress
