import Bzip2.Proofs.StreamInvariance.Chunks.Frame

/-!
# Stdio proofs: the bits a call of the parser holds over

`GET_BITS` pulls a byte only while it holds fewer bits than it asks for
(`decompress.c:43-65`). So a call of `BZ2_decompress` (`Parser.run`) that starts with fewer
than 8 bits and does not run out of input ends with fewer than 8 (`run_leftover`), and the call
that reads the magic of the next block then takes at least one byte of its input
(`run_advances`). The second is why the passes of `Bzip2.Oracle.Stream.Decompress.loop` are
never used up by one call.

The proof that the arms keep the bound (`Keeps`) follows the parser's code as
`Bzip2.Proofs.StreamInvariance.Chunks.Frame` does.
-/

namespace Bzip2.Proofs.Stdio.Leftover

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser Bzip2.Proofs.StreamInvariance.Chunks.Frame

/-- The code `x`, run with fewer than 8 bits held, leaves fewer than 8 unless it runs out of
input. -/
@[irreducible] def Keeps {α : Type} (x : M α) : Prop :=
  ∀ m : State, m.bsLive < 8 → (x.run.run m).1 ≠ .error .needInput → (x.run.run m).2.bsLive < 8

/-- The loop of `GET_BITS` holds fewer than 8 bits more than it asks for. -/
theorem fill_bsLive (n : Nat) (m : State) (h : m.bsLive < n + 8) : (fill m n).bsLive < n + 8 := by
  induction m using fill.induct n with
  | case1 m hc =>
    rw [fill]
    simpa only [hc, ↓reduceIte] using h
  | case2 m hc byte ih =>
    rw [fill]
    simp only [hc, ↓reduceIte]
    exact ih (by dsimp only; omega)

/-- A bind keeps the bound if both of its parts do. -/
theorem Keeps_bind {α β : Type} {x : M α} {f : α → M β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) :
    Keeps (x >>= f) := by
  unfold Keeps at *
  intro m hm hne
  rw [run_bind] at hne ⊢
  have h1 := hx m hm
  rcases hxm : x.run.run m with ⟨e | a, m₁⟩
  · rw [hxm] at h1 hne
    refine h1 fun hc => hne ?_
    cases hc
    rfl
  · rw [hxm] at h1 hne
    exact hf a m₁ (h1 (fun hc => by cases hc)) hne

/-- `pure` keeps the bound. -/
theorem Keeps_pure {α : Type} (a : α) : Keeps (pure a : M α) := by
  unfold Keeps
  exact fun m h _ => h

/-- `RETURN` keeps the bound. -/
theorem Keeps_stop {α : Type} (r : Ret) : Keeps (stop r : M α) := by
  unfold Keeps
  exact fun m h _ => h

/-- A `modify` that does not touch the count of bits keeps the bound. -/
theorem Keeps_modify (f : State → State) (hf : ∀ m, (f m).bsLive = m.bsLive) :
    Keeps (modify f : M PUnit) := by
  unfold Keeps
  intro m h _
  show (f m).bsLive < 8
  rw [hf]
  exact h

/-- A `modifyGet` that does not touch the count of bits keeps the bound. -/
theorem Keeps_modifyGet {α : Type} (f : State → α × State)
    (hf : ∀ m, (f m).2.bsLive = m.bsLive) : Keeps (modifyGet f : M α) := by
  unfold Keeps
  intro m h _
  show (f m).2.bsLive < 8
  rw [hf]
  exact h

/-- Reading the state keeps the bound. -/
theorem Keeps_gets {α : Type} (f : State → α) : Keeps (gets f) := by
  unfold Keeps
  intro m h _
  exact h

/-- A test of the state keeps the bound. -/
theorem Keeps_test (p : State → Prop) [DecidablePred p] : Keeps (test p) := Keeps_gets _

/-- `GET_BITS`, run: it gives the bits and takes them off, or runs out of input
(`decompress.c:43-65`). -/
theorem getBits_run (label : Pc) (n : Nat) (m : State) :
    (getBits label n).run.run m =
      if n ≤ (fill { m with pc := label } n).bsLive then
        (.ok (((fill { m with pc := label } n).bsBuff >>>
            ((fill { m with pc := label } n).bsLive - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)),
          { fill { m with pc := label } n with
            bsLive := (fill { m with pc := label } n).bsLive - n })
      else (.error .needInput, fill { m with pc := label } n) := by
  unfold getBits
  rw [run_bind, run_modifyGet]
  generalize fill { m with pc := label } n = m'
  by_cases h : n ≤ m'.bsLive
  · simp only [ge_iff_le, h, ↓reduceIte]
    rfl
  · simp only [ge_iff_le, h, ↓reduceIte]
    rfl

/-- `GET_BITS` keeps the bound. -/
theorem Keeps_getBits (label : Pc) (n : Nat) : Keeps (getBits label n) := by
  unfold Keeps
  intro m h hne
  rw [getBits_run] at hne ⊢
  have hf := fill_bsLive n { m with pc := label } (by dsimp only; omega)
  generalize fill { m with pc := label } n = m' at hf hne ⊢
  by_cases hc : n ≤ m'.bsLive
  · simp only [hc, ↓reduceIte]
    omega
  · simp [hc] at hne

/-- The side condition of `Keeps_modify` and `Keeps_modifyGet`, for the parser's updates. -/
macro "keeps_side" : tactic =>
  `(tactic| (intro m; first | rfl | ((repeat' split) <;> rfl)))

/-- Proves `Keeps` of a piece of the parser from the lemmas of its parts (those not yet proved
are skipped). -/
macro "keeps" : tactic => `(tactic| repeat' (first
  | exact Keeps_pure _ | exact Keeps_stop _ | exact Keeps_getBits _ _ | exact Keeps_gets _
  | exact Keeps_test _
  | exact Keeps_expect _ _ _ _ | exact Keeps_levelByte | exact Keeps_blockCrcByte _ _
  | exact Keeps_origPtrByte _ | exact Keeps_combinedCrcByte _ | exact Keeps_mapDone
  | exact Keeps_selectorsDone | exact Keeps_codingCheck | exact Keeps_symHead
  | exact Keeps_startSymbols | exact Keeps_finishBlock | exact Keeps_runEnd
  | exact Keeps_byteSym | exact Keeps_runDigit | exact Keeps_topOfLoop
  | exact Keeps_afterSym _ _ | exact Keeps_lookup _ | exact Keeps_symBits _ _
  | exact Keeps_symBit _ | exact Keeps_groupDone
  | (apply Keeps_modify; keeps_side)
  | (apply Keeps_modifyGet; keeps_side)
  | apply Keeps_bind
  | intro _
  | split
  | dsimp only))

/-- `expect` keeps the bound. -/
theorem Keeps_expect (label : Pc) (want : UInt32) (err : Ret) (next : Pc) :
    Keeps (expect label want err next) := by
  unfold expect; keeps

/-- `levelByte` keeps the bound. -/
theorem Keeps_levelByte : Keeps levelByte := by
  unfold levelByte; keeps

/-- `blockCrcByte` keeps the bound. -/
theorem Keeps_blockCrcByte (label next : Pc) : Keeps (blockCrcByte label next) := by
  unfold blockCrcByte; keeps

/-- `origPtrByte` keeps the bound. -/
theorem Keeps_origPtrByte (label : Pc) : Keeps (origPtrByte label) := by
  unfold origPtrByte; keeps

/-- `combinedCrcByte` keeps the bound. -/
theorem Keeps_combinedCrcByte (label : Pc) : Keeps (combinedCrcByte label) := by
  unfold combinedCrcByte; keeps

/-- `mapDone` keeps the bound. -/
theorem Keeps_mapDone : Keeps mapDone := by
  unfold mapDone; keeps

/-- `selectorsDone` keeps the bound. -/
theorem Keeps_selectorsDone : Keeps selectorsDone := by
  unfold selectorsDone; keeps

/-- `codingCheck` keeps the bound. -/
theorem Keeps_codingCheck : Keeps codingCheck := by
  unfold codingCheck; keeps

/-- `symHead` keeps the bound. -/
theorem Keeps_symHead : Keeps symHead := by
  unfold symHead; keeps

/-- `startSymbols` keeps the bound. -/
theorem Keeps_startSymbols : Keeps startSymbols := by
  unfold startSymbols; keeps

/-- `finishBlock` keeps the bound. -/
theorem Keeps_finishBlock : Keeps finishBlock := by
  unfold finishBlock; keeps

/-- `runEnd` keeps the bound. -/
theorem Keeps_runEnd : Keeps runEnd := by
  unfold runEnd; keeps

/-- `byteSym` keeps the bound. -/
theorem Keeps_byteSym : Keeps byteSym := by
  unfold byteSym; keeps

/-- `runDigit` keeps the bound. -/
theorem Keeps_runDigit : Keeps runDigit := by
  unfold runDigit; keeps

/-- `topOfLoop` keeps the bound. -/
theorem Keeps_topOfLoop : Keeps topOfLoop := by
  unfold topOfLoop; keeps

/-- `afterSym` keeps the bound. -/
theorem Keeps_afterSym (label2 : Pc) (sym : Nat) : Keeps (afterSym label2 sym) := by
  unfold afterSym; keeps

/-- `lookup` keeps the bound. -/
theorem Keeps_lookup (label2 : Pc) : Keeps (lookup label2) := by
  unfold lookup; keeps

/-- `symBits` keeps the bound. -/
theorem Keeps_symBits (label1 label2 : Pc) : Keeps (symBits label1 label2) := by
  unfold symBits; keeps

/-- `symBit` keeps the bound. -/
theorem Keeps_symBit (label2 : Pc) : Keeps (symBit label2) := by
  unfold symBit; keeps

/-- `groupDone` keeps the bound. -/
theorem Keeps_groupDone : Keeps groupDone := by
  unfold groupDone; keeps

/-- The arm `magic1` keeps the bound. -/
theorem Keeps_arm_magic1 : Keeps (arm .magic1) := by
  unfold arm; keeps

/-- The arm `magic2` keeps the bound. -/
theorem Keeps_arm_magic2 : Keeps (arm .magic2) := by
  unfold arm; keeps

/-- The arm `magic3` keeps the bound. -/
theorem Keeps_arm_magic3 : Keeps (arm .magic3) := by
  unfold arm; keeps

/-- The arm `magic4` keeps the bound. -/
theorem Keeps_arm_magic4 : Keeps (arm .magic4) := by
  unfold arm; keeps

/-- The arm `blkhdr1` keeps the bound. -/
theorem Keeps_arm_blkhdr1 : Keeps (arm .blkhdr1) := by
  unfold arm; keeps

/-- The arm `blkhdr2` keeps the bound. -/
theorem Keeps_arm_blkhdr2 : Keeps (arm .blkhdr2) := by
  unfold arm; keeps

/-- The arm `blkhdr3` keeps the bound. -/
theorem Keeps_arm_blkhdr3 : Keeps (arm .blkhdr3) := by
  unfold arm; keeps

/-- The arm `blkhdr4` keeps the bound. -/
theorem Keeps_arm_blkhdr4 : Keeps (arm .blkhdr4) := by
  unfold arm; keeps

/-- The arm `blkhdr5` keeps the bound. -/
theorem Keeps_arm_blkhdr5 : Keeps (arm .blkhdr5) := by
  unfold arm; keeps

/-- The arm `blkhdr6` keeps the bound. -/
theorem Keeps_arm_blkhdr6 : Keeps (arm .blkhdr6) := by
  unfold arm; keeps

/-- The arm `bcrc1` keeps the bound. -/
theorem Keeps_arm_bcrc1 : Keeps (arm .bcrc1) := by
  unfold arm; keeps

/-- The arm `bcrc2` keeps the bound. -/
theorem Keeps_arm_bcrc2 : Keeps (arm .bcrc2) := by
  unfold arm; keeps

/-- The arm `bcrc3` keeps the bound. -/
theorem Keeps_arm_bcrc3 : Keeps (arm .bcrc3) := by
  unfold arm; keeps

/-- The arm `bcrc4` keeps the bound. -/
theorem Keeps_arm_bcrc4 : Keeps (arm .bcrc4) := by
  unfold arm; keeps

/-- The arm `randbit` keeps the bound. -/
theorem Keeps_arm_randbit : Keeps (arm .randbit) := by
  unfold arm; keeps

/-- The arm `origptr1` keeps the bound. -/
theorem Keeps_arm_origptr1 : Keeps (arm .origptr1) := by
  unfold arm; keeps

/-- The arm `origptr2` keeps the bound. -/
theorem Keeps_arm_origptr2 : Keeps (arm .origptr2) := by
  unfold arm; keeps

/-- The arm `origptr3` keeps the bound. -/
theorem Keeps_arm_origptr3 : Keeps (arm .origptr3) := by
  unfold arm; keeps

/-- The arm `mapping1` keeps the bound. -/
theorem Keeps_arm_mapping1 : Keeps (arm .mapping1) := by
  unfold arm; keeps

/-- The arm `mapping2` keeps the bound. -/
theorem Keeps_arm_mapping2 : Keeps (arm .mapping2) := by
  unfold arm; keeps

/-- The arm `selector1` keeps the bound. -/
theorem Keeps_arm_selector1 : Keeps (arm .selector1) := by
  unfold arm; keeps

/-- The arm `selector2` keeps the bound. -/
theorem Keeps_arm_selector2 : Keeps (arm .selector2) := by
  unfold arm; keeps

/-- The arm `selector3` keeps the bound. -/
theorem Keeps_arm_selector3 : Keeps (arm .selector3) := by
  unfold arm; keeps

/-- The arm `coding1` keeps the bound. -/
theorem Keeps_arm_coding1 : Keeps (arm .coding1) := by
  unfold arm; keeps

/-- The arm `coding2` keeps the bound. -/
theorem Keeps_arm_coding2 : Keeps (arm .coding2) := by
  unfold arm; keeps

/-- The arm `coding3` keeps the bound. -/
theorem Keeps_arm_coding3 : Keeps (arm .coding3) := by
  unfold arm; keeps

/-- The arm `mtf1` keeps the bound. -/
theorem Keeps_arm_mtf1 : Keeps (arm .mtf1) := by
  unfold arm; keeps

/-- The arm `mtf2` keeps the bound. -/
theorem Keeps_arm_mtf2 : Keeps (arm .mtf2) := by
  unfold arm; keeps

/-- The arm `mtf3` keeps the bound. -/
theorem Keeps_arm_mtf3 : Keeps (arm .mtf3) := by
  unfold arm; keeps

/-- The arm `mtf4` keeps the bound. -/
theorem Keeps_arm_mtf4 : Keeps (arm .mtf4) := by
  unfold arm; keeps

/-- The arm `mtf5` keeps the bound. -/
theorem Keeps_arm_mtf5 : Keeps (arm .mtf5) := by
  unfold arm; keeps

/-- The arm `mtf6` keeps the bound. -/
theorem Keeps_arm_mtf6 : Keeps (arm .mtf6) := by
  unfold arm; keeps

/-- The arm `endhdr2` keeps the bound. -/
theorem Keeps_arm_endhdr2 : Keeps (arm .endhdr2) := by
  unfold arm; keeps

/-- The arm `endhdr3` keeps the bound. -/
theorem Keeps_arm_endhdr3 : Keeps (arm .endhdr3) := by
  unfold arm; keeps

/-- The arm `endhdr4` keeps the bound. -/
theorem Keeps_arm_endhdr4 : Keeps (arm .endhdr4) := by
  unfold arm; keeps

/-- The arm `endhdr5` keeps the bound. -/
theorem Keeps_arm_endhdr5 : Keeps (arm .endhdr5) := by
  unfold arm; keeps

/-- The arm `endhdr6` keeps the bound. -/
theorem Keeps_arm_endhdr6 : Keeps (arm .endhdr6) := by
  unfold arm; keeps

/-- The arm `ccrc1` keeps the bound. -/
theorem Keeps_arm_ccrc1 : Keeps (arm .ccrc1) := by
  unfold arm; keeps

/-- The arm `ccrc2` keeps the bound. -/
theorem Keeps_arm_ccrc2 : Keeps (arm .ccrc2) := by
  unfold arm; keeps

/-- The arm `ccrc3` keeps the bound. -/
theorem Keeps_arm_ccrc3 : Keeps (arm .ccrc3) := by
  unfold arm; keeps

/-- The arm `ccrc4` keeps the bound. -/
theorem Keeps_arm_ccrc4 : Keeps (arm .ccrc4) := by
  unfold arm; keeps

/-- Every arm keeps the bound. -/
theorem Keeps_arm (pc : Pc) : Keeps (arm pc) := by
  cases pc
  · exact Keeps_arm_magic1
  · exact Keeps_arm_magic2
  · exact Keeps_arm_magic3
  · exact Keeps_arm_magic4
  · exact Keeps_arm_blkhdr1
  · exact Keeps_arm_blkhdr2
  · exact Keeps_arm_blkhdr3
  · exact Keeps_arm_blkhdr4
  · exact Keeps_arm_blkhdr5
  · exact Keeps_arm_blkhdr6
  · exact Keeps_arm_bcrc1
  · exact Keeps_arm_bcrc2
  · exact Keeps_arm_bcrc3
  · exact Keeps_arm_bcrc4
  · exact Keeps_arm_randbit
  · exact Keeps_arm_origptr1
  · exact Keeps_arm_origptr2
  · exact Keeps_arm_origptr3
  · exact Keeps_arm_mapping1
  · exact Keeps_arm_mapping2
  · exact Keeps_arm_selector1
  · exact Keeps_arm_selector2
  · exact Keeps_arm_selector3
  · exact Keeps_arm_coding1
  · exact Keeps_arm_coding2
  · exact Keeps_arm_coding3
  · exact Keeps_arm_mtf1
  · exact Keeps_arm_mtf2
  · exact Keeps_arm_mtf3
  · exact Keeps_arm_mtf4
  · exact Keeps_arm_mtf5
  · exact Keeps_arm_mtf6
  · exact Keeps_arm_endhdr2
  · exact Keeps_arm_endhdr3
  · exact Keeps_arm_endhdr4
  · exact Keeps_arm_endhdr5
  · exact Keeps_arm_endhdr6
  · exact Keeps_arm_ccrc1
  · exact Keeps_arm_ccrc2
  · exact Keeps_arm_ccrc3
  · exact Keeps_arm_ccrc4

/-- The arms, one after the other, keep the bound. -/
theorem Keeps_go (fuel : Nat) (pc : Pc) : Keeps (go fuel pc) := by
  induction fuel generalizing pc with
  | zero => exact Keeps_stop _
  | succ n ih => exact Keeps_bind (Keeps_arm pc) ih

/-- A call of the parser that starts with fewer than 8 bits and does not run out of input ends
with fewer than 8. -/
theorem run_leftover (m : State) (hl : m.bsLive < 8) (h : (Parser.run m).1 ≠ .needInput) :
    (Parser.run m).2.bsLive < 8 := by
  have hk := Keeps_go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc
  unfold Keeps at hk
  have h2 := hk m hl
  unfold Parser.run at h ⊢
  dsimp only at h ⊢
  rcases hg : (go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).run.run m with ⟨e | a, m'⟩
  · rw [hg] at h h2
    refine h2 fun hc => h ?_
    cases hc
    rfl
  · rw [hg] at h
    exact absurd rfl h

/-- A call of the parser at the magic of a block, with fewer than 8 bits, that does not run out
of input takes at least a byte of it (`decompress.c:222`). -/
theorem run_advances (m : State) (hpc : m.pc = .blkhdr1) (hl : m.bsLive < 8)
    (h : (Parser.run m).1 ≠ .needInput) : m.pos < (Parser.run m).2.pos := by
  have hfill : 8 ≤ (fill { m with pc := .blkhdr1 } 8).bsLive →
      m.pos < (fill { m with pc := .blkhdr1 } 8).pos ∧
        (fill { m with pc := .blkhdr1 } 8).pos ≤ (fill { m with pc := .blkhdr1 } 8).inEnd := by
    intro h8
    rw [fill] at h8 ⊢
    by_cases hc : ({ m with pc := Pc.blkhdr1 } : State).bsLive ≥ 8 ∨
        ({ m with pc := Pc.blkhdr1 } : State).inEnd ≤ ({ m with pc := Pc.blkhdr1 } : State).pos
    · simp only [hc, ↓reduceIte] at h8
      omega
    · simp only [hc, ↓reduceIte]
      have hfr := fill_frame 8
        { m with
          pc := .blkhdr1,
          bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32,
          bsLive := m.bsLive + 8, pos := m.pos + 1 }
        (by dsimp only at hc ⊢; omega)
      exact ⟨hfr.2.2.1, hfr.2.2.2⟩
  obtain ⟨k, hk⟩ : ∃ k, m.bsLive + 8 * (m.inEnd - m.pos) + 2 = k + 1 := ⟨_, rfl⟩
  have harm : ∃ rest : UInt32 → M Pc, arm .blkhdr1 = getBits .blkhdr1 8 >>= rest ∧
      ∀ v, Fr (rest v) := by
    refine ⟨_, by unfold arm; rfl, fun v => ?_⟩
    fr
  obtain ⟨rest, harm, hrest⟩ := harm
  have key : ((go (k + 1) .blkhdr1).run.run m).1 = .error .needInput ∨
      m.pos < ((go (k + 1) .blkhdr1).run.run m).2.pos := by
    rw [go, harm, bind_assoc, run_bind, getBits_run]
    by_cases h8 : 8 ≤ (fill { m with pc := .blkhdr1 } 8).bsLive
    · right
      obtain ⟨h1, h2⟩ := hfill h8
      simp only [h8, ↓reduceIte]
      have hk' := Fr_bind (hrest (((fill { m with pc := .blkhdr1 } 8).bsBuff >>>
        ((fill { m with pc := .blkhdr1 } 8).bsLive - 8).toUInt32) &&& ((1 <<< Nat.toUInt32 8) - 1)))
        (fun a => Fr_go k a)
      unfold Fr at hk'
      exact Nat.lt_of_lt_of_le h1
        (hk' { fill { m with pc := .blkhdr1 } 8 with
          bsLive := (fill { m with pc := .blkhdr1 } 8).bsLive - 8 } h2).2.2.1
    · left
      simp [h8]
  unfold Parser.run at h ⊢
  dsimp only at h ⊢
  rw [hk, hpc] at h ⊢
  rcases hg : (go (k + 1) .blkhdr1).run.run m with ⟨e | a, m'⟩
  · rw [hg] at h key
    rcases key with key | key
    · cases key
      exact absurd rfl h
    · exact key
  · rw [hg] at h
    exact absurd rfl h

end Bzip2.Proofs.Stdio.Leftover
