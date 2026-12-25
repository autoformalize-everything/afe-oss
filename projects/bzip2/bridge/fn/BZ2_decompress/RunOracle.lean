import fn.BZ2_decompress.State
import Bzip2.Proofs.StreamInvariance.Machine.Post
import Bzip2.Proofs.StreamInvariance.Resume.Call

/-!
# `BZ2_decompress`: what the Oracle's arms do between labels

Facts about `Parser.arm` that the induction over `Parser.go` (`Run.lean`) needs, proved on the
Oracle alone:
* `holds_late`: the order of the labels. An arm from the block header (`idx` 4 to 9) never goes
  back to the stream header, one from the block's body (`bcrc1` to `mtf6`, `idx` 10 to 31) stays
  in the body, one from the end of the stream (`endhdr2` to `ccrc4`, `idx` 32 to 40) stays there,
  and only `blkhdr6` (`decompress.c:237`, the increment of `currBlockNo`) goes from the headers
  into the body. The proof is the small Hoare logic `Holds` of
  `Bzip2.Proofs.StreamInvariance.Machine.Post`, as its `holds_arm`.
* `arm_kept`: an arm other than `magic4` keeps the mode, the arrays that exist, the level, the
  allocator and the input (`kept`): only `levelByte` (`decompress.c:204-222`) sets them.
* `bits_drop`: an arm that goes on reads at least one bit, under `Inv` (for the symbol arms,
  `zn` is at least the table's shortest code, which is positive).
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.StreamInvariance.Machine.Post (Holds holds_pure holds_stop holds_bind
  holds_pure_bind holds_stop_bind holds_modifyGet holds_modify holds_get holds_getBits holds_ite
  holds_ite_bind Outcome)

/-! ## The order of the labels -/

/-- Where an arm from `pc` may go on: see the module doc. -/
def Late (pc q : Pc) : Prop :=
  (3 ≤ idx pc → 4 ≤ idx q) ∧ (9 ≤ idx pc → 10 ≤ idx q) ∧ (10 ≤ idx pc → idx pc ≤ 31 → idx q ≤ 31) ∧
    (32 ≤ idx pc → 32 ≤ idx q) ∧ (idx pc ≤ 9 → 10 ≤ idx q → idx q ≤ 31 → pc = .blkhdr6) ∧
    (idx pc = 9 → idx q ≤ 31)

instance (pc q : Pc) : Decidable (Late pc q) := by unfold Late; infer_instance

/-- A symbol label (`mtf1` to `mtf6`). -/
def SymL (q : Pc) : Prop := 26 ≤ idx q ∧ idx q ≤ 31

instance (q : Pc) : Decidable (SymL q) := by unfold SymL; infer_instance

/-- The tail of `GET_MTF_VAL` goes on only at a symbol label. -/
theorem holds_lookup_sym (l2 : Pc) (h : SymL l2) :
    Holds (fun _ => True) SymL (Parser.lookup l2) := by
  simp only [Parser.symHead, Parser.finishBlock, Parser.runEnd,
      Parser.byteSym, Parser.runDigit, Parser.topOfLoop, Parser.afterSym, Parser.lookup,
      gets, test, bind_assoc]
  repeat' (first
    | intro _
    | with_reducible apply holds_stop
    | with_reducible apply holds_pure
    | with_reducible apply holds_modify
    | with_reducible apply holds_modifyGet
    | with_reducible apply holds_get
    | with_reducible apply holds_stop_bind
    | with_reducible apply holds_pure_bind
    | with_reducible apply holds_ite_bind
    | with_reducible apply holds_bind
    | with_reducible apply holds_ite
    | split)
  all_goals first | exact True.intro | exact h | decide

theorem late_of_sym {pc q : Pc} (hp : SymL pc) (hq : SymL q) : Late pc q := by
  unfold SymL at hp hq
  unfold Late
  refine ⟨fun _ => by omega, fun _ => by omega, fun _ _ => by omega, fun _ => by omega,
    fun _ => by omega, fun _ => by omega⟩

theorem holds_mono {α : Type} {E : Ret → Prop} {P Q : α → Prop} {x : OM α} (h : Holds E P x)
    (hq : ∀ a, P a → Q a) : Holds E Q x := by
  constructor
  intro m
  have := h.out m
  revert this
  cases (x.run.run m).1 with
  | ok a => exact hq a
  | error e => exact id

/-- **The order of the labels**: every arm goes on at a label that `Late` allows. -/
theorem holds_late (pc : Pc) : Holds (fun _ => True) (Late pc) (Parser.arm pc) := by
  cases pc
  case mtf1 | mtf2 | mtf3 | mtf4 | mtf5 | mtf6 =>
    all_goals
      simp only [Parser.arm, Parser.symBits, Parser.symBit, gets, bind_assoc]
      repeat' (first
        | intro _
        | with_reducible apply holds_getBits
        | with_reducible apply holds_modify
        | with_reducible apply holds_get
        | with_reducible apply holds_pure_bind
        | with_reducible apply holds_bind)
      all_goals first
        | exact True.intro
        | exact holds_mono (holds_lookup_sym _ (by decide)) fun q hq => late_of_sym (by decide) hq
  all_goals
    simp only [Parser.arm, Parser.expect, Parser.levelByte, Parser.blockCrcByte,
      Parser.origPtrByte, Parser.combinedCrcByte, Parser.mapDone, Parser.selectorsDone,
      Parser.codingCheck, Parser.symHead, Parser.startSymbols, Parser.groupDone, gets, test,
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

theorem late_of_arm {pc q : Pc} {s s' : PState} (h : (Parser.arm pc).run.run s = (.ok q, s')) :
    Late pc q := by
  have := (holds_late pc).out s
  rw [h] at this
  exact this

/-! ## What the arms keep -/

/-- What only `magic4` changes: the mode, which arrays exist, the level, the allocator, and the
input. -/
def kept (m : PState) : Bool × Bool × Bool × Bool × Nat × Stream.Alloc × ByteArray × Nat :=
  (m.small, m.hasTt, m.hasLl16, m.hasLl4, m.blockSize100k, m.alloc, m.inp, m.inEnd)

/-- Every run of `x` keeps `kept` and does not move the input position back. -/
structure Keeps {α : Type} (x : OM α) : Prop where
  out : ∀ m, kept (x.run.run m).2 = kept m ∧ m.pos ≤ (x.run.run m).2.pos

theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : OM α) := ⟨fun _ => ⟨rfl, le_refl _⟩⟩

theorem keeps_stop {α : Type} (r : Ret) : Keeps (stop r : OM α) := ⟨fun _ => ⟨rfl, le_refl _⟩⟩

theorem keeps_bind {α β : Type} {x : OM α} {f : α → OM β} (hx : Keeps x) (hf : ∀ a, Keeps (f a)) :
    Keeps (x >>= f) := by
  constructor
  intro m
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind]
  rcases h : x.run.run m with ⟨_ | a, m1⟩
  · have := hx.out m
    rw [h] at this
    exact this
  · have := hx.out m
    rw [h] at this
    simp only
    obtain ⟨e1, p1⟩ := this
    obtain ⟨e2, p2⟩ := (hf a).out m1
    exact ⟨e2.trans e1, Nat.le_trans p1 p2⟩

theorem keeps_modify {g : PState → PState} (h : ∀ m, kept (g m) = kept m ∧ m.pos ≤ (g m).pos) :
    Keeps (modify g : OM PUnit) := ⟨fun m => h m⟩

theorem keeps_modifyGet {α : Type} {g : PState → α × PState}
    (h : ∀ m, kept (g m).2 = kept m ∧ m.pos ≤ (g m).2.pos) : Keeps (modifyGet g : OM α) :=
  ⟨fun m => h m⟩

theorem keeps_get : Keeps (get : OM PState) := ⟨fun _ => ⟨rfl, le_refl _⟩⟩

theorem keeps_ite {α : Type} {c : Prop} [Decidable c] {a b : OM α} (ha : c → Keeps a)
    (hb : ¬ c → Keeps b) : Keeps (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem keeps_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : OM α} {f : α → OM β}
    (ha : c → Keeps (a >>= f)) (hb : ¬ c → Keeps (b >>= f)) :
    Keeps ((if c then a else b) >>= f) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem keeps_pure_bind {α β : Type} {a : α} {f : α → OM β} (h : Keeps (f a)) :
    Keeps (pure a >>= f) := by
  rw [pure_bind]; exact h

theorem keeps_stop_bind {α β : Type} {r : Ret} {f : α → OM β} : Keeps (stop r >>= f) :=
  ⟨fun _ => ⟨rfl, le_refl _⟩⟩

/-- `GET_BITS`' loop takes bytes of the input only, and moves forward. -/
theorem fill_kept (n : Nat) : ∀ (k : Nat) (m : PState), m.inEnd - m.pos = k →
    kept (fill m n) = kept m ∧ m.pos ≤ (fill m n).pos := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hk
    by_cases h : m.bsLive ≥ n ∨ m.inEnd ≤ m.pos
    · rw [fill, if_pos h]
      exact ⟨rfl, le_refl _⟩
    · rw [fill, if_neg h]
      have hlt : ¬ m.inEnd ≤ m.pos := fun c => h (Or.inr c)
      obtain ⟨e, p⟩ := ih (m.inEnd - (m.pos + 1)) (by omega)
        { m with bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32,
                 bsLive := m.bsLive + 8, pos := m.pos + 1 } rfl
      exact ⟨e, Nat.le_trans (Nat.le_succ _) p⟩

theorem keeps_getBits (l : Pc) (n : Nat) : Keeps (getBits l n) := by
  constructor
  intro m
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.getBits_run]
  have h := fill_kept n _ { m with pc := l } rfl
  split
  · exact h
  · exact h

/-- **What an arm keeps**: every arm but `magic4` keeps the mode, the arrays, the level, the
allocator and the input, and moves the input position forward. -/
theorem keeps_arm (pc : Pc) (h : pc ≠ .magic4) : Keeps (Parser.arm pc) := by
  cases pc
  case magic4 => exact absurd rfl h
  all_goals
    simp only [Parser.arm, Parser.expect, Parser.blockCrcByte,
      Parser.origPtrByte, Parser.combinedCrcByte, Parser.mapDone, Parser.selectorsDone,
      Parser.codingCheck, Parser.symHead, Parser.startSymbols, Parser.groupDone, Parser.symBits,
      Parser.symBit, Parser.lookup, Parser.afterSym, Parser.topOfLoop, Parser.runDigit,
      Parser.byteSym, Parser.runEnd, Parser.finishBlock, gets, test, bind_assoc]
    repeat' (first
      | intro _
      | with_reducible apply keeps_stop
      | with_reducible apply keeps_pure
      | with_reducible apply keeps_getBits
      | (with_reducible apply keeps_modify; intro _; exact ⟨rfl, le_refl _⟩)
      | (with_reducible apply keeps_modifyGet; intro _; exact ⟨rfl, le_refl _⟩)
      | (with_reducible apply keeps_modify; intro _; split <;> exact ⟨rfl, le_refl _⟩)
      | with_reducible apply keeps_get
      | with_reducible apply keeps_stop_bind
      | with_reducible apply keeps_pure_bind
      | with_reducible apply keeps_ite_bind
      | with_reducible apply keeps_bind
      | with_reducible apply keeps_ite
      | split)

/-- The end of a block keeps them too. -/
theorem keeps_finish : Keeps Parser.finishBlock := by
  simp only [Parser.finishBlock, gets, test, bind_assoc]
  repeat' (first
    | intro _
    | with_reducible apply keeps_stop
    | with_reducible apply keeps_pure
    | (with_reducible apply keeps_modify; intro _; exact ⟨rfl, le_refl _⟩)
    | (with_reducible apply keeps_modifyGet; intro _; exact ⟨rfl, le_refl _⟩)
    | with_reducible apply keeps_get
    | with_reducible apply keeps_stop_bind
    | with_reducible apply keeps_pure_bind
    | with_reducible apply keeps_ite_bind
    | with_reducible apply keeps_bind
    | with_reducible apply keeps_ite
    | split)

theorem kept_of_arm {pc : Pc} (h : pc ≠ .magic4) {s s' : PState} {r : Except Ret Pc}
    (hr : (Parser.arm pc).run.run s = (r, s')) : kept s' = kept s ∧ s.pos ≤ s'.pos := by
  have := (keeps_arm pc h).out s
  rw [hr] at this
  exact this

end Bzip2.Bridge.Fn.BZ2_decompress
