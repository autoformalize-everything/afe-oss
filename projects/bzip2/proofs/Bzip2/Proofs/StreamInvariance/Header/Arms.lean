import Bzip2.Proofs.StreamInvariance.Machine

/-!
# Stream invariance, header: running the parser's arms

Tools to follow the arms of `Parser.arm` (`BZ2_decompress`'s `switch`, `decompress.c:195`)
forwards:
* `run_bind`, `run_pure`, ...: how the machine's monad runs, so that the code after a `GET_BITS`
  evaluates by `simp`; `bind_getBits`: an arm that starts with `GET_BITS` and goes on has read
  its bits from the reader (`getBits_ok`).
* `HS`: `Steps` taken from its first arm (`hs_of_steps`), so that a path of arms can be followed
  from its start.
* `Rets`: the labels an arm can go on at, whatever it reads. The arms of a block
  (`blkhdr2` to `coding3` and the symbols, `inB`) go on at arms of a block; the arms of the
  end-of-stream magic and the combined CRC (`inE`) at arms of those; the symbol arms at symbol
  arms other than `mtf1` (`decompress.c:354-492` never go back to the first symbol). So a path
  of arms cannot come back to `blkhdr1`, nor to `mtf1` once past it (`hs_blkhdr1_self`,
  `hs_mtf1_self`).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Arms

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine

/-! ### The machine's monad -/

/-- Running `x >>= f`: `f` runs on what `x` returns, unless `x` ends the call. -/
theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : State) :
    (x >>= f).run.run m = match x.run.run m with
      | (.ok a, m') => (f a).run.run m'
      | (.error e, m') => (.error e, m') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run m with ⟨_ | a, m'⟩ <;> rfl

/-- Running `pure a`. -/
theorem run_pure {α : Type} (a : α) (m : State) : (pure a : M α).run.run m = (.ok a, m) := rfl

/-- Running `stop r`. -/
theorem run_stop {α : Type} (r : Ret) (m : State) :
    (stop r : M α).run.run m = (.error r, m) := rfl

/-- Running `modify f`. -/
theorem run_modify (f : State → State) (m : State) :
    (modify f : M Unit).run.run m = (.ok (), f m) := rfl

/-- Running `gets f`. -/
theorem run_gets {α : Type} (f : State → α) (m : State) :
    (gets f : M α).run.run m = (.ok (f m), m) := rfl

/-- Running `test p`. -/
theorem run_test (p : State → Prop) [DecidablePred p] (m : State) :
    (test p : M Bool).run.run m = (.ok (decide (p m)), m) := rfl

/-- Running `modifyGet f`. -/
theorem run_modifyGet {α : Type} (f : State → α × State) (m : State) :
    (modifyGet f : M α).run.run m = (.ok (f m).1, (f m).2) := rfl

/-- Code that starts with `GET_BITS` and goes on has taken its bits from the reader: the value
`v` is what `readBits` gives, and the rest runs on the state with the bit buffer moved. -/
theorem bind_getBits {β : Type} {label : Pc} {n : Nat} (hn : n ≤ 24) {f : UInt32 → M β}
    {m : State} {r : BitReader} (hR : Reads m r) {b : β} {m'' : State}
    (h : (getBits label n >>= f).run.run m = (.ok b, m'')) :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits n = .ok (v, r') ∧
      Reads { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } r' ∧
      (f v).run.run { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } =
        (.ok b, m'') := by
  rw [run_bind] at h
  split at h
  · rename_i v m' hg
    obtain ⟨r', hr, hR', hm⟩ := getBits_ok label n hn m r hR v m' hg
    refine ⟨v, r', m'.bsBuff, m'.bsLive, m'.pos, hr, ?_, ?_⟩
    · rw [hm]
      exact hR'
    · rw [hm]
      exact h
  · cases h

/-! ### Paths of arms from their first arm -/

/-- Arms run one after the other, taken from the first: from `pc` and `m` to `pc'` and `m'`. -/
inductive HS : Pc → State → Pc → State → Prop
  /-- No arm. -/
  | refl (pc : Pc) (m : State) : HS pc m pc m
  /-- One arm, then more. -/
  | head {pc : Pc} {m : State} {pc₁ : Pc} {m₁ : State} {pc₂ : Pc} {m₂ : State} :
      Arm pc m pc₁ m₁ → HS pc₁ m₁ pc₂ m₂ → HS pc m pc₂ m₂

/-- One more arm at the end. -/
theorem HS.tail {pc : Pc} {m : State} {pc₁ : Pc} {m₁ : State} {pc₂ : Pc} {m₂ : State}
    (h : HS pc m pc₁ m₁) (ha : Arm pc₁ m₁ pc₂ m₂) : HS pc m pc₂ m₂ := by
  induction h with
  | refl => exact .head ha (.refl _ _)
  | head h₁ _ ih => exact .head h₁ (ih ha)

/-- `Steps` taken from the first arm. -/
theorem hs_of_steps {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : Steps pc m pc' m') :
    HS pc m pc' m' := by
  induction h with
  | refl => exact .refl _ _
  | tail _ ha ih => exact ih.tail ha

/-- A path to another label starts with an arm. -/
theorem hs_step {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : HS pc m pc' m')
    (hne : pc ≠ pc') : ∃ pc₁ m₁, Arm pc m pc₁ m₁ ∧ HS pc₁ m₁ pc' m' := by
  cases h with
  | refl => exact absurd rfl hne
  | head ha hs => exact ⟨_, _, ha, hs⟩

/-! ### The labels an arm goes on at -/

/-- Whatever state `x` runs on, the value it returns, if it returns, satisfies `P`. -/
def Rets {α : Type} (x : M α) (P : α → Prop) : Prop :=
  ∀ m a m', x.run.run m = (.ok a, m') → P a

/-- `Rets` through a bind, whatever the first part returns. -/
theorem rets_bind {α β : Type} {x : M α} {f : α → M β} {P : β → Prop}
    (h : ∀ a, Rets (f a) P) : Rets (x >>= f) P := by
  intro m b m'' hx
  rw [run_bind] at hx
  split at hx
  · exact h _ _ _ _ hx
  · cases hx

/-- `Rets` of `pure`. -/
theorem rets_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Rets (pure a) P :=
  fun _ _ _ hx => by
    cases hx
    exact h

/-- `stop` returns nothing. -/
theorem rets_stop {α : Type} {r : Ret} {P : α → Prop} : Rets (stop r) P :=
  fun _ _ _ hx => by cases hx

/-- `Rets` for a weaker property. -/
theorem rets_mono {α : Type} {x : M α} {P Q : α → Prop} (h : Rets x P)
    (hpq : ∀ a, P a → Q a) : Rets x Q := fun m a m' hx => hpq a (h m a m' hx)

/-- `Rets` of a bind of a bind. -/
theorem rets_bind_bind {α β γ : Type} {x : M α} {g : α → M β} {f : β → M γ} {P : γ → Prop}
    (h : Rets (x >>= fun a => g a >>= f) P) : Rets ((x >>= g) >>= f) P := by
  rw [bind_assoc]
  exact h

/-- `Rets` of a bind of `pure`. -/
theorem rets_pure_bind {α β : Type} {a : α} {f : α → M β} {P : β → Prop}
    (h : Rets (f a) P) : Rets (pure a >>= f) P := by
  rw [pure_bind]
  exact h

/-- `Rets` of a bind of an `if`. -/
theorem rets_ite_bind {α β : Type} {c : Prop} [Decidable c] {x y : M α} {f : α → M β}
    {P : β → Prop} (h1 : Rets (x >>= f) P) (h2 : Rets (y >>= f) P) :
    Rets ((if c then x else y) >>= f) P := by
  split
  · exact h1
  · exact h2

/-- A bind of `stop` returns nothing. -/
theorem rets_stop_bind {α β : Type} {r : Ret} {f : α → M β} {P : β → Prop} :
    Rets (stop r >>= f) P := by
  intro m a m' h
  cases h

/-- Proves `Rets x P` by following the code of `x`, for `P` decidable on the values `x` can
return by `pure`. -/
macro "rets_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply rets_stop | with_reducible apply rets_stop_bind
  | with_reducible apply rets_bind_bind | with_reducible apply rets_pure_bind
  | with_reducible apply rets_ite_bind
  | (with_reducible apply rets_bind; intro _)
  | (with_reducible apply rets_pure; first | decide | simp) | split | dsimp only))

/-- The end-of-block symbol ends the call. -/
theorem rets_finishBlock : Rets Parser.finishBlock (fun _ => False) := by
  unfold Parser.finishBlock
  rets_tac

/-- After RUNA or RUNB the next symbol is read at `mtf3`. -/
theorem rets_runDigit : Rets Parser.runDigit (· = .mtf3) := by
  unfold Parser.runDigit
  rets_tac

/-- After a byte the next symbol is read at `mtf5`. -/
theorem rets_byteSym : Rets Parser.byteSym (· = .mtf5) := by
  unfold Parser.byteSym
  rets_tac

/-- The top of the symbol loop goes on at `mtf3` or `mtf5`. -/
theorem rets_topOfLoop : Rets Parser.topOfLoop (fun pc => pc = .mtf3 ∨ pc = .mtf5) := by
  unfold Parser.topOfLoop
  rets_tac
  · exact rets_mono rets_finishBlock (fun _ h => h.elim)
  · exact rets_mono rets_runDigit (fun _ h => .inl h)
  · exact rets_mono rets_byteSym (fun _ h => .inr h)

/-- After a symbol the parser goes on at `mtf3` or `mtf5`. -/
theorem rets_afterSym (l : Pc) (n : Nat) :
    Rets (Parser.afterSym l n) (fun pc => pc = .mtf3 ∨ pc = .mtf5) := by
  unfold Parser.afterSym
  rets_tac
  all_goals first
    | exact rets_topOfLoop
    | exact rets_mono rets_runDigit (fun _ h => .inl h)

/-- The lookup of a code goes on at its second label, `mtf3` or `mtf5`. -/
theorem rets_lookup (l : Pc) :
    Rets (Parser.lookup l) (fun pc => pc = l ∨ pc = .mtf3 ∨ pc = .mtf5) := by
  unfold Parser.lookup
  rets_tac
  exact rets_mono (rets_afterSym _ _) (fun _ h => .inr h)

/-- A symbol arm goes on at a symbol arm other than `mtf1`. -/
theorem rets_sym (pc : Pc) (h : IsSym pc) :
    Rets (Parser.arm pc)
      (fun pc => pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Parser.arm, Parser.symBits, Parser.symBit]
    rets_tac
    exact rets_mono (rets_lookup _) (by simp)

/-- The labels of a block after its first byte: `blkhdr2` to `coding3`, and the symbols. -/
def inB : Pc → Bool
  | .blkhdr2 | .blkhdr3 | .blkhdr4 | .blkhdr5 | .blkhdr6 | .bcrc1 | .bcrc2 | .bcrc3 | .bcrc4
  | .randbit | .origptr1 | .origptr2 | .origptr3 | .mapping1 | .mapping2 | .selector1
  | .selector2 | .selector3 | .coding1 | .coding2 | .coding3 | .mtf1 | .mtf2 | .mtf3 | .mtf4
  | .mtf5 | .mtf6 => true
  | _ => false

/-- The arms of a block go on at arms of the block. -/
theorem rets_B (pc : Pc) (h : inB pc = true) :
    Rets (Parser.arm pc) (fun pc => inB pc = true) := by
  by_cases hs : IsSym pc
  · exact rets_mono (rets_sym _ hs) (by
      intro a ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl)
  cases pc <;> simp only [inB] at h <;> simp only [IsSym] at hs <;> try contradiction
  all_goals
    simp only [Parser.arm, Parser.expect, Parser.blockCrcByte, Parser.origPtrByte,
        Parser.mapDone, Parser.selectorsDone, Parser.codingCheck, Parser.groupDone,
        Parser.startSymbols]
    rets_tac

/-- The labels of the end of a stream after its first byte: the end-of-stream magic and the
combined CRC. -/
def inE : Pc → Bool
  | .endhdr2 | .endhdr3 | .endhdr4 | .endhdr5 | .endhdr6 | .ccrc1 | .ccrc2 | .ccrc3
  | .ccrc4 => true
  | _ => false

/-- The arms of the end of a stream go on at arms of the end of the stream. -/
theorem rets_E (pc : Pc) (h : inE pc = true) :
    Rets (Parser.arm pc) (fun pc => inE pc = true) := by
  cases pc <;> simp only [inE] at h <;> try contradiction
  all_goals
    simp only [Parser.arm, Parser.expect, Parser.combinedCrcByte]
    rets_tac

/-- The first byte of a block or of the end of a stream goes on at one of them. -/
theorem rets_blkhdr1 :
    Rets (Parser.arm .blkhdr1) (fun pc => inB pc = true ∨ inE pc = true) := by
  simp only [Parser.arm]
  rets_tac

/-- The last byte of the combined CRC ends the call. -/
theorem rets_ccrc4 : Rets (Parser.arm .ccrc4) (fun _ => False) := by
  simp only [Parser.arm, Parser.combinedCrcByte]
  rets_tac

/-- A set of labels that arms do not leave is not left by a path of arms. -/
theorem hs_closed (P : Pc → Bool) (hP : ∀ pc, P pc = true → Rets (Parser.arm pc) (P · = true))
    {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : HS pc m pc' m') (hpc : P pc = true) :
    P pc' = true := by
  induction h with
  | refl => exact hpc
  | head ha _ ih => exact ih (hP _ hpc _ _ _ ha)

/-- A path of arms from a symbol arm other than `mtf1` stays there. -/
theorem hs_sym {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : HS pc m pc' m')
    (hpc : pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6) :
    pc' = .mtf2 ∨ pc' = .mtf3 ∨ pc' = .mtf4 ∨ pc' = .mtf5 ∨ pc' = .mtf6 := by
  induction h with
  | refl => exact hpc
  | head ha _ ih =>
    refine ih (rets_sym _ ?_ _ _ _ ha)
    rcases hpc with rfl | rfl | rfl | rfl | rfl <;> simp [IsSym]

/-- A path of arms from `mtf1` back to `mtf1` is empty. -/
theorem hs_mtf1_self {m m' : State} (h : HS .mtf1 m .mtf1 m') : m = m' := by
  cases h with
  | refl => rfl
  | head ha hs =>
    have h1 := rets_sym _ (by simp [IsSym]) _ _ _ ha
    rcases hs_sym hs h1 with h2 | h2 | h2 | h2 | h2 <;> cases h2

/-- A path of arms from a label of a block stays in the block. -/
theorem hs_B {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : HS pc m pc' m')
    (hpc : inB pc = true) : inB pc' = true :=
  hs_closed inB rets_B h hpc

/-- A path of arms from a label of the end of the stream stays there. -/
theorem hs_E {pc : Pc} {m : State} {pc' : Pc} {m' : State} (h : HS pc m pc' m')
    (hpc : inE pc = true) : inE pc' = true :=
  hs_closed inE rets_E h hpc

/-- A path of arms from `blkhdr1` back to `blkhdr1` is empty. -/
theorem hs_blkhdr1_self {m m' : State} (h : HS .blkhdr1 m .blkhdr1 m') : m = m' := by
  cases h with
  | refl => rfl
  | head ha hs =>
    rcases rets_blkhdr1 _ _ _ ha with h1 | h1
    · have := hs_B hs h1
      simp [inB] at this
    · have := hs_E hs h1
      simp [inE] at this

/-- A path of arms from `ccrc4` back to `ccrc4` is empty. -/
theorem hs_ccrc4_self {m m' : State} (h : HS .ccrc4 m .ccrc4 m') : m = m' := by
  cases h with
  | refl => rfl
  | head ha _ => exact (rets_ccrc4 _ _ _ ha).elim

end Bzip2.Proofs.StreamInvariance.Header.Arms
