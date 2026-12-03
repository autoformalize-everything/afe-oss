import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Resume.Arms

/-!
# Stream invariance: the rest of an arm does not see the window, the mode or the allocator

The rest of an arm after its `GET_BITS` (`cont`, `Bzip2.Proofs.StreamInvariance.Resume.Arms`)
reads no input and does not look at the window or the bit buffer, and except at the level byte
(`decompress.c:206-220`) it does not look at the mode or the allocator either. This is stated by
`Sim`: `cont pc v` commutes with putting the window and the bit buffer of any other state in
place (`setI`, `sim_cont_i`), and for every label but `magic4` also with putting its mode, its
allocator and its array flags in place (`setB`, `sim_cont_b`). What the proofs about the whole
call need of this:
* `cont_frame`: it leaves the window and the bit buffer as they were (`SameIn`);
* `cont_not_need`: it never ends the call with `Ret.needInput`, which only `getBits` does;
* `cont_ext`: it does not see the end of the window moving;
* `cont_core`: two runs on states that agree but for the mode and the allocator, none of which
  has an allocation to fail, end the same way with states that agree in the same way. At the level
  byte the two runs allocate differently (one array in fast mode, two in small mode,
  `decompress.c:211-220`), so there it is computed (`run_cont_magic4`).
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Cont

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Resume.Sim Bzip2.Proofs.StreamInvariance.Resume.Arms

/-! ### The states the arms do not tell apart -/

/-- `m` with the window and the bit buffer of `s`. -/
def setI (s m : State) : State :=
  { m with inp := s.inp, pos := s.pos, inEnd := s.inEnd, bsBuff := s.bsBuff, bsLive := s.bsLive }

/-- `m` with the mode, the allocator and the array flags of `s`: what `core` forgets. -/
def setS (s m : State) : State :=
  { m with
    small := s.small, alloc := s.alloc, hasTt := s.hasTt, hasLl16 := s.hasLl16,
    hasLl4 := s.hasLl4 }

/-- `m` with the window, the bit buffer, the mode, the allocator and the array flags of `s`. -/
def setB (s m : State) : State := setS s (setI s m)

/-- `m'` has the window and the bit buffer of `m`. -/
def SameIn (m m' : State) : Prop :=
  m'.inp = m.inp ∧ m'.pos = m.pos ∧ m'.inEnd = m.inEnd ∧ m'.bsBuff = m.bsBuff ∧
    m'.bsLive = m.bsLive

/-- Putting the window and the bit buffer of `m` into `m'` changes nothing: it has them. -/
theorem sameIn_of_setI {m m' : State} (h : setI m m' = m') : SameIn m m' :=
  ⟨(congrArg State.inp h).symm, (congrArg State.pos h).symm, (congrArg State.inEnd h).symm,
    (congrArg State.bsBuff h).symm, (congrArg State.bsLive h).symm⟩

/-- `core` does not see what `setS` sets. -/
theorem core_setS (s m : State) : core (setS s m) = core m := rfl

/-! ### The rest of an arm commutes with them -/

/-- Takes a program apart along `Sim`'s closure lemmas, and an exception that is not
`Ret.needInput` for granted. -/
scoped macro (name := contSim0) "cont_sim0" : tactic => `(tactic| repeat' (first
  | (apply Sim.stop'; intro h; cases h)
  | sim_step))

/-- The rest of `GET_MTF_VAL` (`lookup`) commutes with `setB`. -/
theorem sim_lookup (l : Pc) (s : State) :
    Sim (Img (setB s)) (· ≠ .needInput) Any (lookup l) := by
  unfold lookup
  cont_sim0

/-- The end of a table of code lengths (`groupDone`) commutes with `setB`. -/
theorem sim_groupDone (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any groupDone := by
  unfold groupDone
  cont_sim0

/-- The check of a code length (`codingCheck`) commutes with `setB`. -/
theorem sim_codingCheck (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any codingCheck := by
  unfold codingCheck
  cont_sim0

/-- The end of the symbol map (`mapDone`) commutes with `setB`. -/
theorem sim_mapDone (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any mapDone := by
  unfold mapDone
  cont_sim0

/-- The end of the selectors (`selectorsDone`) commutes with `setB`. -/
theorem sim_selectorsDone (s : State) :
    Sim (Img (setB s)) (· ≠ .needInput) Any selectorsDone := by
  unfold selectorsDone
  cont_sim0

/-- `cont_sim0`, with the helpers above. -/
scoped macro (name := contSim) "cont_sim" : tactic => `(tactic| repeat' (first
  | exact sim_lookup _ _ | exact sim_groupDone _ | exact sim_codingCheck _
  | exact sim_mapDone _ | exact sim_selectorsDone _
  | (apply Sim.stop'; intro h; cases h)
  | sim_step))

/-- The rest of the arms of the stream header, the block header up to its `origPtr`, commutes with
`setB`. -/
theorem sim_cont_hdr (pc : Pc)
    (hpc : pc = .magic1 ∨ pc = .magic2 ∨ pc = .magic3 ∨ pc = .blkhdr1 ∨ pc = .blkhdr2 ∨
      pc = .blkhdr3 ∨ pc = .blkhdr4 ∨ pc = .blkhdr5 ∨ pc = .blkhdr6 ∨ pc = .bcrc1 ∨
      pc = .bcrc2 ∨ pc = .bcrc3 ∨ pc = .bcrc4 ∨ pc = .randbit ∨ pc = .origptr1 ∨
      pc = .origptr2 ∨ pc = .origptr3)
    (v : UInt32) (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any (cont pc v) := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> (unfold cont; cont_sim)

/-- The rest of the arm of the bits of `inUse16` commutes with `setB`; the arm of the bits of
`inUse` is next. -/
theorem sim_cont_mapping1 (v : UInt32) (s : State) :
    Sim (Img (setB s)) (· ≠ .needInput) Any (cont .mapping1 v) := by
  unfold cont
  cont_sim

/-- The rest of the arm of the bits of `inUse` commutes with `setB`. -/
theorem sim_cont_mapping2 (v : UInt32) (s : State) :
    Sim (Img (setB s)) (· ≠ .needInput) Any (cont .mapping2 v) := by
  unfold cont
  cont_sim
  intro m
  by_cases h : (m.j + 1 == 16) = true <;> by_cases h2 : (v == 1) = true <;>
    simp only [setB, setS, setI, h, h2, Bool.false_eq_true, ↓reduceIte]

/-- The rest of the arms of the selectors and the code lengths commutes with `setB`. -/
theorem sim_cont_tables (pc : Pc)
    (hpc : pc = .selector1 ∨ pc = .selector2 ∨ pc = .selector3 ∨ pc = .coding1 ∨
      pc = .coding2 ∨ pc = .coding3)
    (v : UInt32) (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any (cont pc v) := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold cont; cont_sim)

/-- The rest of the arms of the symbols and of the end of the stream commutes with `setB`. -/
theorem sim_cont_syms (pc : Pc)
    (hpc : pc = .mtf1 ∨ pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6 ∨
      pc = .endhdr2 ∨ pc = .endhdr3 ∨ pc = .endhdr4 ∨ pc = .endhdr5 ∨ pc = .endhdr6 ∨
      pc = .ccrc1 ∨ pc = .ccrc2 ∨ pc = .ccrc3 ∨ pc = .ccrc4)
    (v : UInt32) (s : State) : Sim (Img (setB s)) (· ≠ .needInput) Any (cont pc v) := by
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> (unfold cont; cont_sim)

/-- The rest of every arm but that of the level byte commutes with `setB`. -/
theorem sim_cont_b (pc : Pc) (hpc : pc ≠ .magic4) (v : UInt32) (s : State) :
    Sim (Img (setB s)) (· ≠ .needInput) Any (cont pc v) := by
  cases pc
  case magic4 => exact absurd rfl hpc
  case mapping1 => exact sim_cont_mapping1 v s
  case mapping2 => exact sim_cont_mapping2 v s
  all_goals first
    | exact sim_cont_hdr _ (by decide) v s
    | exact sim_cont_tables _ (by decide) v s
    | exact sim_cont_syms _ (by decide) v s

/-- The rest of the arm of the level byte commutes with `setI`: its allocations do not see the
window. -/
theorem sim_cont_magic4 (v : UInt32) (s : State) :
    Sim (Img (setI s)) (· ≠ .needInput) Any (cont .magic4 v) := by
  unfold cont
  cont_sim0
  intro m₁ m₂ h
  rw [Img] at h
  subst h
  rcases h1 : m₁.alloc.take with _ | a <;> simp only [setI, Img, h1, and_self]

/-- Commuting with `setB` for every donor is commuting with `setI` for every donor. -/
theorem sim_setI_of_setB {α : Type} {x : M α} {Q : Ret → Prop} {A : α → Prop}
    (h : ∀ s, Sim (Img (setB s)) Q A x) (s : State) : Sim (Img (setI s)) Q A x := by
  intro m₁ m₂ r m₁' hR hx
  rw [Img] at hR
  subst hR
  obtain ⟨hQ, hA, m₂', h₂, hR'⟩ := h (setI s m₁) m₁ (setB (setI s m₁) m₁) r m₁' rfl hx
  have hfr : setB m₁ m₁' = m₁' := by
    have hc : x.run.run m₁ = (r, setB m₁ m₁') := Sim.comm (h m₁) hx
    rw [hx] at hc
    exact (Prod.mk.inj hc).2.symm
  refine ⟨hQ, hA, m₂', h₂, ?_⟩
  rw [Img] at hR' ⊢
  rw [hR']
  calc setB (setI s m₁) m₁' = setB (setI s m₁) (setB m₁ m₁') := by rw [hfr]
    _ = setI s (setB m₁ m₁') := rfl
    _ = setI s m₁' := by rw [hfr]

/-- The rest of every arm commutes with `setI`. -/
theorem sim_cont_i (pc : Pc) (v : UInt32) (s : State) :
    Sim (Img (setI s)) (· ≠ .needInput) Any (cont pc v) := by
  by_cases h : pc = .magic4
  · subst h
    exact sim_cont_magic4 v s
  · exact sim_setI_of_setB (sim_cont_b pc h v) s

/-! ### What the rest of an arm does to the state -/

/-- The rest of an arm keeps the window and the bit buffer. -/
theorem cont_setI {pc : Pc} {v : UInt32} {m : State} {r : Except Ret Pc} {m' : State}
    (h : (cont pc v).run.run m = (r, m')) : setI m m' = m' := by
  have hc : (cont pc v).run.run m = (r, setI m m') := Sim.comm (sim_cont_i pc v m) h
  rw [h] at hc
  exact (Prod.mk.inj hc).2.symm

/-- The rest of an arm keeps the window and the bit buffer. -/
theorem cont_frame {pc : Pc} {v : UInt32} {m : State} {r : Except Ret Pc} {m' : State}
    (h : (cont pc v).run.run m = (r, m')) : SameIn m m' :=
  sameIn_of_setI (cont_setI h)

/-- The rest of an arm ends the call with an error that is not `Ret.needInput`: only `GET_BITS`
does that (`decompress.c:54-62`). -/
theorem cont_not_need {pc : Pc} {v : UInt32} {m : State} {e : Ret} {m' : State}
    (h : (cont pc v).run.run m = (.error e, m')) : e ≠ .needInput :=
  (sim_cont_i pc v m m (setI m m) _ m' rfl h).1 e rfl

/-- The rest of an arm does not see the end of the window. -/
theorem cont_ext {pc : Pc} {v : UInt32} {m : State} {r : Except Ret Pc} {m' : State}
    (e' : Nat) (h : (cont pc v).run.run m = (r, m')) :
    (cont pc v).run.run { m with inEnd := e' } = (r, { m' with inEnd := e' }) := by
  have hc := Sim.comm (sim_cont_i pc v { m with inEnd := e' }) h
  have hf := cont_setI h
  have e1 : setI { m with inEnd := e' } m = { m with inEnd := e' } := rfl
  have e2 : setI { m with inEnd := e' } m' = { m' with inEnd := e' } :=
    calc setI { m with inEnd := e' } m' = setI { m with inEnd := e' } (setI m m') := by rw [hf]
      _ = { setI m m' with inEnd := e' } := rfl
      _ = { m' with inEnd := e' } := by rw [hf]
  rw [e1, e2] at hc
  exact hc

/-- The rest of an arm that is not the level byte's keeps the mode and the allocator too. -/
theorem cont_setB {pc : Pc} (hpc : pc ≠ .magic4) {v : UInt32} {m : State}
    {r : Except Ret Pc} {m' : State} (h : (cont pc v).run.run m = (r, m')) :
    setB m m' = m' := by
  have hc : (cont pc v).run.run m = (r, setB m m') := Sim.comm (sim_cont_b pc hpc v m) h
  rw [h] at hc
  exact (Prod.mk.inj hc).2.symm

/-- The rest of an arm that is not the level byte's does not see the mode and the allocator:
two runs on states that agree but for them end the same way, with states that agree but for them,
and leave the allocators as they were. -/
theorem cont_core_b {pc : Pc} (hpc : pc ≠ .magic4) {v : UInt32} {m₁ m₂ : State}
    (h : core m₁ = core m₂) {r₁ r₂ : Except Ret Pc} {m₁' m₂' : State}
    (h₁ : (cont pc v).run.run m₁ = (r₁, m₁')) (h₂ : (cont pc v).run.run m₂ = (r₂, m₂')) :
    r₁ = r₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc = m₁.alloc ∧ m₂'.alloc = m₂.alloc := by
  have f₁ := cont_setB hpc h₁
  have f₂ := cont_setB hpc h₂
  have e : setB m₂ m₁ = m₂ := by
    have := congrArg (setB m₂) h
    exact this
  have c := Sim.comm (sim_cont_b pc hpc v m₂) h₁
  rw [e, h₂] at c
  obtain ⟨hr, hm⟩ := Prod.mk.inj c
  have hI : setI m₂ m₁' = setI m₁ m₁' := by
    have := congrArg (fun st => setI st m₁') h.symm
    exact this
  refine ⟨hr.symm, ?_, (congrArg State.alloc f₁).symm, (congrArg State.alloc f₂).symm⟩
  calc core m₁' = core (setB m₁ m₁') := by rw [f₁]
    _ = core (setI m₁ m₁') := rfl
    _ = core (setI m₂ m₁') := by rw [hI]
    _ = core (setB m₂ m₁') := rfl
    _ = core m₂' := by rw [hm]

/-- The state the arm of the level byte leaves, if it finds the byte right and no allocation
fails: the level is set, and the block arrays are taken, two in small mode and one in fast mode
(`decompress.c:206-220`). -/
def levelState (v : UInt32) (m : State) : State :=
  if m.small then
    { m with
      blockSize100k := v.toNat - 0x30, alloc := { live := m.alloc.live + 1 + 1 },
      hasLl16 := true, hasLl4 := true }
  else
    { m with
      blockSize100k := v.toNat - 0x30, alloc := { live := m.alloc.live + 1 }, hasTt := true }

/-- The rest of the arm of the level byte, if no allocation fails (`decompress.c:206-220`). -/
theorem run_cont_magic4 (v : UInt32) (m : State) (hf : m.alloc.failIn = none) :
    (cont .magic4 v).run.run m =
      if (v < 0x31 || v > 0x39) = true then (.error .dataErrorMagic, m)
      else (.ok .blkhdr1, levelState v m) := by
  dsimp only [cont]
  by_cases hc : (v < 0x31 || v > 0x39) = true
  · simp only [hc, ↓reduceIte, run_bind, run_stop]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, run_bind, run_modify, run_gets]
    by_cases hs : m.small = true
    · simp only [hs, ↓reduceIte, run_bind, run_modifyGet, Stream.Alloc.take, hf,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, run_pure, levelState]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, run_bind, run_modifyGet, Stream.Alloc.take, hf,
        Bool.not_true, run_pure, levelState]

/-- The level byte's arm leaves the state `levelState`, which is the same but for the mode and the
allocator on states that agree but for them. -/
theorem core_levelState (v : UInt32) {m₁ m₂ : State} (h : core m₁ = core m₂) :
    core (levelState v m₁) = core (levelState v m₂) := by
  have e (m : State) : core (levelState v m) = { core m with blockSize100k := v.toNat - 0x30 } := by
    unfold levelState
    split <;> rfl
  rw [e, e, h]

/-- The rest of every arm does not see the mode and the allocator, if no allocation is to fail:
two runs on states that agree but for them, none with an allocation to fail, end the same way with
states that agree but for them, and none with an allocation to fail. -/
theorem cont_core {pc : Pc} {v : UInt32} {m₁ m₂ : State} (h : core m₁ = core m₂)
    (a₁ : m₁.alloc.failIn = none) (a₂ : m₂.alloc.failIn = none) {r₁ r₂ : Except Ret Pc}
    {m₁' m₂' : State} (h₁ : (cont pc v).run.run m₁ = (r₁, m₁'))
    (h₂ : (cont pc v).run.run m₂ = (r₂, m₂')) :
    r₁ = r₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc.failIn = none ∧ m₂'.alloc.failIn = none := by
  by_cases hpc : pc = .magic4
  · subst hpc
    rw [run_cont_magic4 v m₁ a₁] at h₁
    rw [run_cont_magic4 v m₂ a₂] at h₂
    by_cases hc : (v < 0x31 || v > 0x39) = true
    · simp only [hc, ↓reduceIte] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨rfl, h, a₁, a₂⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl⟩ := h₂
      refine ⟨rfl, core_levelState v h, ?_, ?_⟩
      · unfold levelState
        split <;> rfl
      · unfold levelState
        split <;> rfl
  · obtain ⟨hr, hc, hal₁, hal₂⟩ := cont_core_b hpc h h₁ h₂
    exact ⟨hr, hc, by rw [hal₁]; exact a₁, by rw [hal₂]; exact a₂⟩

end Bzip2.Proofs.StreamInvariance.Resume.Cont
