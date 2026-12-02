import Bzip2.Oracle.Stream.Decompress.Parser

/-!
# Stream invariance: what a call of the parser leaves of its window

A call of `BZ2_decompress` (`Parser.run`) reads its input only through `GET_BITS`
(`decompress.c:43-65`), which moves `next_in` forward and never past the end of the input
(`decompress.c:54-62`). So the call leaves the buffer and the end of its window as they were,
and its position has moved forward, and not past the end: `run_frame`.

The proof follows the parser's code arm by arm: every piece of it (`Fr`) keeps the window, as the
state is changed only by `getBits` (through `fill`) and by `modify`/`modifyGet` on fields other
than the window.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks.Frame

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser

/-- From `m` to `m'` the buffer and the end of the window are kept, and the position has moved
forward, not past the end of the window. -/
def FrOk (m m' : State) : Prop :=
  m'.inp = m.inp ∧ m'.inEnd = m.inEnd ∧ m.pos ≤ m'.pos ∧ m'.pos ≤ m'.inEnd

/-- The code `x` keeps the window, from every state whose position is in it. -/
@[irreducible] def Fr {α : Type} (x : M α) : Prop :=
  ∀ m : State, m.pos ≤ m.inEnd → FrOk m (x.run.run m).2

/-- A bind of the machine, run. -/
theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : State) :
    (x >>= f).run.run m =
      match x.run.run m with
      | (.ok a, m₁) => (f a).run.run m₁
      | (.error e, m₁) => (.error e, m₁) := by
  simp only [ExceptT.run_bind]
  rw [StateT.run_bind]
  rcases x.run.run m with ⟨_ | _, m₁⟩ <;> rfl

/-- `modifyGet` of the machine, run. -/
theorem run_modifyGet {α : Type} (f : State → α × State) (m : State) :
    (modifyGet f : M α).run.run m = (.ok (f m).1, (f m).2) := rfl

/-- No step keeps the window. -/
theorem FrOk.refl (m : State) (h : m.pos ≤ m.inEnd) : FrOk m m := ⟨rfl, rfl, Nat.le_refl _, h⟩

/-- Steps that keep the window, one after the other, keep it. -/
theorem FrOk.trans {m₁ m₂ m₃ : State} (h₁ : FrOk m₁ m₂) (h₂ : FrOk m₂ m₃) : FrOk m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, Nat.le_trans h₁.2.2.1 h₂.2.2.1, h₂.2.2.2⟩

/-- The loop of `GET_BITS` keeps the window. -/
theorem fill_frame (n : Nat) (m : State) (h : m.pos ≤ m.inEnd) : FrOk m (fill m n) := by
  induction m using fill.induct n with
  | case1 m hc =>
    rw [fill]
    simp only [hc, ↓reduceIte]
    exact FrOk.refl m h
  | case2 m hc byte ih =>
    rw [fill]
    simp only [hc, ↓reduceIte]
    have h' := ih (by dsimp only; omega)
    exact ⟨h'.1, h'.2.1, Nat.le_trans (Nat.le_succ _) h'.2.2.1, h'.2.2.2⟩

/-- A bind keeps the window if both of its parts do. -/
theorem Fr_bind {α β : Type} {x : M α} {f : α → M β} (hx : Fr x) (hf : ∀ a, Fr (f a)) :
    Fr (x >>= f) := by
  unfold Fr at *
  intro m hm
  rw [run_bind]
  have h1 := hx m hm
  rcases hxm : x.run.run m with ⟨_ | a, m₁⟩
  · simpa [hxm] using h1
  · rw [hxm] at h1
    exact h1.trans (hf a m₁ h1.2.2.2)

/-- `pure` keeps the window. -/
theorem Fr_pure {α : Type} (a : α) : Fr (pure a : M α) := by
  unfold Fr
  exact fun m h => FrOk.refl m h

/-- `RETURN` keeps the window. -/
theorem Fr_stop {α : Type} (r : Ret) : Fr (stop r : M α) := by
  unfold Fr
  exact fun m h => FrOk.refl m h

/-- A `modify` that does not touch the window keeps it. -/
theorem Fr_modify (f : State → State)
    (hf : ∀ m, (f m).inp = m.inp ∧ (f m).inEnd = m.inEnd ∧ (f m).pos = m.pos) :
    Fr (modify f : M PUnit) := by
  unfold Fr
  intro m h
  obtain ⟨h1, h2, h3⟩ := hf m
  exact ⟨h1, h2, Nat.le_of_eq h3.symm, by show (f m).pos ≤ (f m).inEnd; omega⟩

/-- A `modifyGet` that does not touch the window keeps it. -/
theorem Fr_modifyGet {α : Type} (f : State → α × State)
    (hf : ∀ m, (f m).2.inp = m.inp ∧ (f m).2.inEnd = m.inEnd ∧ (f m).2.pos = m.pos) :
    Fr (modifyGet f : M α) := by
  unfold Fr
  intro m h
  obtain ⟨h1, h2, h3⟩ := hf m
  exact ⟨h1, h2, Nat.le_of_eq h3.symm, by show (f m).2.pos ≤ (f m).2.inEnd; omega⟩

/-- Reading the state keeps the window. -/
theorem Fr_gets {α : Type} (f : State → α) : Fr (gets f) := by
  unfold Fr
  intro m h
  exact FrOk.refl m h

/-- A test of the state keeps the window. -/
theorem Fr_test (p : State → Prop) [DecidablePred p] : Fr (test p) := Fr_gets _

/-- `GET_BITS` keeps the window. -/
theorem Fr_getBits (label : Pc) (n : Nat) : Fr (getBits label n) := by
  unfold getBits
  refine Fr_bind ?_ fun v => ?_
  · unfold Fr
    intro m h
    have := fill_frame n { m with pc := label } h
    rw [run_modifyGet]
    generalize fill { m with pc := label } n = m' at this ⊢
    dsimp only
    split <;> exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  · split
    · exact Fr_pure _
    · exact Fr_stop _

/-- The side condition of `Fr_modify` and `Fr_modifyGet`, for the parser's updates. -/
macro "fr_side" : tactic =>
  `(tactic| (intro m; (try dsimp only); (repeat' split) <;> exact ⟨rfl, rfl, rfl⟩))

/-- Proves `Fr` of a piece of the parser from the lemmas of its parts (those not yet proved are
skipped). -/
macro "fr" : tactic => `(tactic| repeat' (first
  | exact Fr_pure _ | exact Fr_stop _ | exact Fr_getBits _ _ | exact Fr_gets _ | exact Fr_test _
  | exact Fr_expect _ _ _ _ | exact Fr_levelByte | exact Fr_blockCrcByte _ _
  | exact Fr_origPtrByte _ | exact Fr_combinedCrcByte _ | exact Fr_mapDone
  | exact Fr_selectorsDone | exact Fr_codingCheck | exact Fr_symHead | exact Fr_startSymbols
  | exact Fr_finishBlock | exact Fr_runEnd | exact Fr_byteSym | exact Fr_runDigit
  | exact Fr_topOfLoop | exact Fr_afterSym _ _ | exact Fr_lookup _ | exact Fr_symBits _ _
  | exact Fr_symBit _ | exact Fr_groupDone
  | (apply Fr_modify; fr_side)
  | (apply Fr_modifyGet; fr_side)
  | apply Fr_bind
  | intro _
  | split
  | dsimp only))

/-- `expect` keeps the window. -/
theorem Fr_expect (label : Pc) (want : UInt32) (err : Ret) (next : Pc) :
    Fr (expect label want err next) := by
  unfold expect; fr

/-- `levelByte` keeps the window. -/
theorem Fr_levelByte : Fr levelByte := by
  unfold levelByte; fr

/-- `blockCrcByte` keeps the window. -/
theorem Fr_blockCrcByte (label next : Pc) : Fr (blockCrcByte label next) := by
  unfold blockCrcByte; fr

/-- `origPtrByte` keeps the window. -/
theorem Fr_origPtrByte (label : Pc) : Fr (origPtrByte label) := by
  unfold origPtrByte; fr

/-- `combinedCrcByte` keeps the window. -/
theorem Fr_combinedCrcByte (label : Pc) : Fr (combinedCrcByte label) := by
  unfold combinedCrcByte; fr

/-- `mapDone` keeps the window. -/
theorem Fr_mapDone : Fr mapDone := by
  unfold mapDone; fr

/-- `selectorsDone` keeps the window. -/
theorem Fr_selectorsDone : Fr selectorsDone := by
  unfold selectorsDone; fr

/-- `codingCheck` keeps the window. -/
theorem Fr_codingCheck : Fr codingCheck := by
  unfold codingCheck; fr

/-- `symHead` keeps the window. -/
theorem Fr_symHead : Fr symHead := by
  unfold symHead; fr

/-- `startSymbols` keeps the window. -/
theorem Fr_startSymbols : Fr startSymbols := by
  unfold startSymbols; fr

/-- `finishBlock` keeps the window. -/
theorem Fr_finishBlock : Fr finishBlock := by
  unfold finishBlock; fr

/-- `runEnd` keeps the window. -/
theorem Fr_runEnd : Fr runEnd := by
  unfold runEnd; fr

/-- `byteSym` keeps the window. -/
theorem Fr_byteSym : Fr byteSym := by
  unfold byteSym; fr

/-- `runDigit` keeps the window. -/
theorem Fr_runDigit : Fr runDigit := by
  unfold runDigit; fr

/-- `topOfLoop` keeps the window. -/
theorem Fr_topOfLoop : Fr topOfLoop := by
  unfold topOfLoop; fr

/-- `afterSym` keeps the window. -/
theorem Fr_afterSym (label2 : Pc) (sym : Nat) : Fr (afterSym label2 sym) := by
  unfold afterSym; fr

/-- `lookup` keeps the window. -/
theorem Fr_lookup (label2 : Pc) : Fr (lookup label2) := by
  unfold lookup; fr

/-- `symBits` keeps the window. -/
theorem Fr_symBits (label1 label2 : Pc) : Fr (symBits label1 label2) := by
  unfold symBits; fr

/-- `symBit` keeps the window. -/
theorem Fr_symBit (label2 : Pc) : Fr (symBit label2) := by
  unfold symBit; fr

/-- `groupDone` keeps the window. -/
theorem Fr_groupDone : Fr groupDone := by
  unfold groupDone; fr

/-- The arm `magic1` keeps the window. -/
theorem Fr_arm_magic1 : Fr (arm .magic1) := by
  unfold arm; fr

/-- The arm `magic2` keeps the window. -/
theorem Fr_arm_magic2 : Fr (arm .magic2) := by
  unfold arm; fr

/-- The arm `magic3` keeps the window. -/
theorem Fr_arm_magic3 : Fr (arm .magic3) := by
  unfold arm; fr

/-- The arm `magic4` keeps the window. -/
theorem Fr_arm_magic4 : Fr (arm .magic4) := by
  unfold arm; fr

/-- The arm `blkhdr1` keeps the window. -/
theorem Fr_arm_blkhdr1 : Fr (arm .blkhdr1) := by
  unfold arm; fr

/-- The arm `blkhdr2` keeps the window. -/
theorem Fr_arm_blkhdr2 : Fr (arm .blkhdr2) := by
  unfold arm; fr

/-- The arm `blkhdr3` keeps the window. -/
theorem Fr_arm_blkhdr3 : Fr (arm .blkhdr3) := by
  unfold arm; fr

/-- The arm `blkhdr4` keeps the window. -/
theorem Fr_arm_blkhdr4 : Fr (arm .blkhdr4) := by
  unfold arm; fr

/-- The arm `blkhdr5` keeps the window. -/
theorem Fr_arm_blkhdr5 : Fr (arm .blkhdr5) := by
  unfold arm; fr

/-- The arm `blkhdr6` keeps the window. -/
theorem Fr_arm_blkhdr6 : Fr (arm .blkhdr6) := by
  unfold arm; fr

/-- The arm `bcrc1` keeps the window. -/
theorem Fr_arm_bcrc1 : Fr (arm .bcrc1) := by
  unfold arm; fr

/-- The arm `bcrc2` keeps the window. -/
theorem Fr_arm_bcrc2 : Fr (arm .bcrc2) := by
  unfold arm; fr

/-- The arm `bcrc3` keeps the window. -/
theorem Fr_arm_bcrc3 : Fr (arm .bcrc3) := by
  unfold arm; fr

/-- The arm `bcrc4` keeps the window. -/
theorem Fr_arm_bcrc4 : Fr (arm .bcrc4) := by
  unfold arm; fr

/-- The arm `randbit` keeps the window. -/
theorem Fr_arm_randbit : Fr (arm .randbit) := by
  unfold arm; fr

/-- The arm `origptr1` keeps the window. -/
theorem Fr_arm_origptr1 : Fr (arm .origptr1) := by
  unfold arm; fr

/-- The arm `origptr2` keeps the window. -/
theorem Fr_arm_origptr2 : Fr (arm .origptr2) := by
  unfold arm; fr

/-- The arm `origptr3` keeps the window. -/
theorem Fr_arm_origptr3 : Fr (arm .origptr3) := by
  unfold arm; fr

/-- The arm `mapping1` keeps the window. -/
theorem Fr_arm_mapping1 : Fr (arm .mapping1) := by
  unfold arm; fr

/-- The arm `mapping2` keeps the window. -/
theorem Fr_arm_mapping2 : Fr (arm .mapping2) := by
  unfold arm; fr

/-- The arm `selector1` keeps the window. -/
theorem Fr_arm_selector1 : Fr (arm .selector1) := by
  unfold arm; fr

/-- The arm `selector2` keeps the window. -/
theorem Fr_arm_selector2 : Fr (arm .selector2) := by
  unfold arm; fr

/-- The arm `selector3` keeps the window. -/
theorem Fr_arm_selector3 : Fr (arm .selector3) := by
  unfold arm; fr

/-- The arm `coding1` keeps the window. -/
theorem Fr_arm_coding1 : Fr (arm .coding1) := by
  unfold arm; fr

/-- The arm `coding2` keeps the window. -/
theorem Fr_arm_coding2 : Fr (arm .coding2) := by
  unfold arm; fr

/-- The arm `coding3` keeps the window. -/
theorem Fr_arm_coding3 : Fr (arm .coding3) := by
  unfold arm; fr

/-- The arm `mtf1` keeps the window. -/
theorem Fr_arm_mtf1 : Fr (arm .mtf1) := by
  unfold arm; fr

/-- The arm `mtf2` keeps the window. -/
theorem Fr_arm_mtf2 : Fr (arm .mtf2) := by
  unfold arm; fr

/-- The arm `mtf3` keeps the window. -/
theorem Fr_arm_mtf3 : Fr (arm .mtf3) := by
  unfold arm; fr

/-- The arm `mtf4` keeps the window. -/
theorem Fr_arm_mtf4 : Fr (arm .mtf4) := by
  unfold arm; fr

/-- The arm `mtf5` keeps the window. -/
theorem Fr_arm_mtf5 : Fr (arm .mtf5) := by
  unfold arm; fr

/-- The arm `mtf6` keeps the window. -/
theorem Fr_arm_mtf6 : Fr (arm .mtf6) := by
  unfold arm; fr

/-- The arm `endhdr2` keeps the window. -/
theorem Fr_arm_endhdr2 : Fr (arm .endhdr2) := by
  unfold arm; fr

/-- The arm `endhdr3` keeps the window. -/
theorem Fr_arm_endhdr3 : Fr (arm .endhdr3) := by
  unfold arm; fr

/-- The arm `endhdr4` keeps the window. -/
theorem Fr_arm_endhdr4 : Fr (arm .endhdr4) := by
  unfold arm; fr

/-- The arm `endhdr5` keeps the window. -/
theorem Fr_arm_endhdr5 : Fr (arm .endhdr5) := by
  unfold arm; fr

/-- The arm `endhdr6` keeps the window. -/
theorem Fr_arm_endhdr6 : Fr (arm .endhdr6) := by
  unfold arm; fr

/-- The arm `ccrc1` keeps the window. -/
theorem Fr_arm_ccrc1 : Fr (arm .ccrc1) := by
  unfold arm; fr

/-- The arm `ccrc2` keeps the window. -/
theorem Fr_arm_ccrc2 : Fr (arm .ccrc2) := by
  unfold arm; fr

/-- The arm `ccrc3` keeps the window. -/
theorem Fr_arm_ccrc3 : Fr (arm .ccrc3) := by
  unfold arm; fr

/-- The arm `ccrc4` keeps the window. -/
theorem Fr_arm_ccrc4 : Fr (arm .ccrc4) := by
  unfold arm; fr

/-- Every arm keeps the window. -/
theorem Fr_arm (pc : Pc) : Fr (arm pc) := by
  cases pc
  · exact Fr_arm_magic1
  · exact Fr_arm_magic2
  · exact Fr_arm_magic3
  · exact Fr_arm_magic4
  · exact Fr_arm_blkhdr1
  · exact Fr_arm_blkhdr2
  · exact Fr_arm_blkhdr3
  · exact Fr_arm_blkhdr4
  · exact Fr_arm_blkhdr5
  · exact Fr_arm_blkhdr6
  · exact Fr_arm_bcrc1
  · exact Fr_arm_bcrc2
  · exact Fr_arm_bcrc3
  · exact Fr_arm_bcrc4
  · exact Fr_arm_randbit
  · exact Fr_arm_origptr1
  · exact Fr_arm_origptr2
  · exact Fr_arm_origptr3
  · exact Fr_arm_mapping1
  · exact Fr_arm_mapping2
  · exact Fr_arm_selector1
  · exact Fr_arm_selector2
  · exact Fr_arm_selector3
  · exact Fr_arm_coding1
  · exact Fr_arm_coding2
  · exact Fr_arm_coding3
  · exact Fr_arm_mtf1
  · exact Fr_arm_mtf2
  · exact Fr_arm_mtf3
  · exact Fr_arm_mtf4
  · exact Fr_arm_mtf5
  · exact Fr_arm_mtf6
  · exact Fr_arm_endhdr2
  · exact Fr_arm_endhdr3
  · exact Fr_arm_endhdr4
  · exact Fr_arm_endhdr5
  · exact Fr_arm_endhdr6
  · exact Fr_arm_ccrc1
  · exact Fr_arm_ccrc2
  · exact Fr_arm_ccrc3
  · exact Fr_arm_ccrc4

/-- The arms, one after the other, keep the window. -/
theorem Fr_go (fuel : Nat) (pc : Pc) : Fr (go fuel pc) := by
  induction fuel generalizing pc with
  | zero => exact Fr_stop _
  | succ n ih => exact Fr_bind (Fr_arm pc) ih

/-- A call of the parser keeps its buffer and the end of its window, and moves its position
forward, not past the end of the window. -/
theorem run_frame (m : State) (h : m.pos ≤ m.inEnd) :
    (Parser.run m).2.inp = m.inp ∧ (Parser.run m).2.inEnd = m.inEnd ∧
      m.pos ≤ (Parser.run m).2.pos ∧ (Parser.run m).2.pos ≤ (Parser.run m).2.inEnd := by
  have hf := Fr_go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc
  unfold Fr at hf
  have h2 := hf m h
  unfold Parser.run
  dsimp only
  split
  rename_i heq
  rw [heq] at h2
  split <;> exact h2

end Bzip2.Proofs.StreamInvariance.Chunks.Frame
