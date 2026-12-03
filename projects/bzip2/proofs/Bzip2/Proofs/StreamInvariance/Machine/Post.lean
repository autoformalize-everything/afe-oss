import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.StreamInvariance.Machine.Fill

/-!
# Stream invariance: where the arms of the parser can go

The labels an arm of `Parser.arm` (the cases of the `switch` of `BZ2_decompress`,
`decompress.c:195`) can go on at, and the ways it can end the call, whatever the state:
`holds_arm`. Only the arm of the combined CRC's last byte ends the stream (`decompress.c:611-612`),
only the symbol arms end the call with a block (`decompress.c:494-584`), the arms of the stream
header lead to stream header labels or the first block label (`decompress.c:197-222`), and the arms
before the symbols lead to the symbols only at their first label (`decompress.c:354-380`).

The proof is a small Hoare logic on `M` that forgets the state (`Holds`): each arm is unfolded into
`bind`, `if`, `match`, `pure`, `stop`, `getBits`, `modify`, `modifyGet` and `get`, which are taken
one at a time by the lemmas `holds_*`, and what is left at the leaves is a fact about a label or a
`Ret`.
-/

namespace Bzip2.Proofs.StreamInvariance.Machine.Post

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine.Fill

/-- An outcome of a run: a returned value with `P`, or a thrown `Ret` with `E`. -/
def Outcome {α : Type} (E : Ret → Prop) (P : α → Prop) : Except Ret α → Prop
  | .ok a => P a
  | .error e => E e

/-- Every run of `x`, from any state, returns a value with `P` or throws a `Ret` with `E`. -/
structure Holds {α : Type} (E : Ret → Prop) (P : α → Prop) (x : M α) : Prop where
  /-- The outcome of the run from `m`. -/
  out : ∀ m, Outcome E P (x.run.run m).1

/-- `pure a` returns `a`. -/
theorem holds_pure {α : Type} {E : Ret → Prop} {P : α → Prop} {a : α} (h : P a) :
    Holds E P (pure a) := ⟨fun _ => h⟩

/-- `stop r` throws `r`. -/
theorem holds_stop {α : Type} {E : Ret → Prop} {P : α → Prop} {r : Ret} (h : E r) :
    Holds E P (stop r) := ⟨fun _ => h⟩

/-- A bind, its first action taken to return anything. -/
theorem holds_bind {α β : Type} {E : Ret → Prop} {P : β → Prop} {x : M α} {f : α → M β}
    (hx : Holds E (fun _ => True) x) (hf : ∀ a, Holds E P (f a)) : Holds E P (x >>= f) := by
  constructor
  intro m
  have := hx.out m
  rw [run_bind]
  rcases h : x.run.run m with ⟨_ | a, m1⟩
  · rw [h] at this; exact this
  · exact (hf a).out m1

/-- `pure a >>= f` is `f a`. -/
theorem holds_pure_bind {α β : Type} {E : Ret → Prop} {P : β → Prop} {a : α} {f : α → M β}
    (h : Holds E P (f a)) : Holds E P (pure a >>= f) := by
  rw [pure_bind]; exact h

/-- `stop r >>= f` throws `r`. -/
theorem holds_stop_bind {α β : Type} {E : Ret → Prop} {P : β → Prop} {r : Ret} {f : α → M β}
    (h : E r) : Holds E P (stop r >>= f) := ⟨fun _ => h⟩

/-- `modifyGet` does not throw. -/
theorem holds_modifyGet {α : Type} {E : Ret → Prop} {P : α → Prop} {f : State → α × State}
    (h : ∀ a, P a) : Holds E P (modifyGet f) := ⟨fun _ => h _⟩

/-- `modify` does not throw. -/
theorem holds_modify {E : Ret → Prop} {P : PUnit → Prop} {f : State → State}
    (h : ∀ a, P a) : Holds E P (modify f) := ⟨fun _ => h _⟩

/-- `get` does not throw. -/
theorem holds_get {E : Ret → Prop} {P : State → Prop}
    (h : ∀ a, P a) : Holds E P (get : M State) := ⟨fun _ => h _⟩

/-- `getBits` throws only `Ret.needInput`. -/
theorem holds_getBits {E : Ret → Prop} {P : UInt32 → Prop} {l : Pc} {n : Nat}
    (hE : E .needInput) (h : ∀ a, P a) : Holds E P (getBits l n) := by
  constructor
  intro m
  rw [getBits_run]
  split
  · exact h _
  · exact hE

/-- Both branches of an `if`. -/
theorem holds_ite {α : Type} {E : Ret → Prop} {P : α → Prop} {c : Prop} [Decidable c] {a b : M α}
    (ha : c → Holds E P a) (hb : ¬ c → Holds E P b) : Holds E P (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- Both branches of an `if` that a bind continues. -/
theorem holds_ite_bind {α β : Type} {E : Ret → Prop} {P : β → Prop} {c : Prop} [Decidable c]
    {a b : M α} {f : α → M β} (ha : c → Holds E P (a >>= f)) (hb : ¬ c → Holds E P (b >>= f)) :
    Holds E P ((if c then a else b) >>= f) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- The labels of the symbol arms (as `Machine.IsSym`). -/
def Sym (pc : Pc) : Prop :=
  pc = .mtf1 ∨ pc = .mtf2 ∨ pc = .mtf3 ∨ pc = .mtf4 ∨ pc = .mtf5 ∨ pc = .mtf6

/-- The labels of the stream header arms (as `Machine.IsMagic`). -/
def Magic (pc : Pc) : Prop :=
  pc = .magic1 ∨ pc = .magic2 ∨ pc = .magic3 ∨ pc = .magic4

/-- The ways the arm of `pc` may end the call: the end of the stream only at `ccrc4`, a block
only at a symbol label. -/
def ErrOk (pc : Pc) : Ret → Prop
  | .streamEnd => pc = .ccrc4
  | .block _ => Sym pc
  | _ => True

/-- The labels the arm of `pc` may go on at: from the stream header, the stream header or
`blkhdr1`; from a label that is not a symbol label, such a label or `mtf1`. -/
def NextOk (pc q : Pc) : Prop :=
  (Magic pc → Magic q ∨ q = .blkhdr1) ∧ (¬ Sym pc → ¬ Sym q ∨ q = .mtf1)

/-- The tail of `GET_MTF_VAL` and what follows a symbol (`decompress.c:90-101`, `381-492`) never
ends the stream. -/
theorem holds_lookup (l2 : Pc) {E : Ret → Prop} {P : Pc → Prop}
    (hE : ∀ r, r ≠ .streamEnd → E r) (hP : ∀ q, P q) : Holds E P (Parser.lookup l2) := by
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
  all_goals first | exact True.intro | exact hP _ | (apply hE; simp)

/-- Where each arm can go on, and how it can end the call. -/
theorem holds_arm (pc : Pc) : Holds (ErrOk pc) (NextOk pc) (Parser.arm pc) := by
  cases pc <;>
  · simp only [Parser.arm, Parser.expect, Parser.levelByte, Parser.blockCrcByte,
      Parser.origPtrByte, Parser.combinedCrcByte, Parser.mapDone, Parser.selectorsDone,
      Parser.codingCheck, Parser.symHead, Parser.startSymbols, Parser.groupDone, Parser.symBits,
      Parser.symBit, gets, test, bind_assoc]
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
    all_goals first
      | simp [ErrOk, NextOk, Sym, Magic]
      | exact holds_lookup _ (fun r hr => by cases r <;> simp_all [ErrOk, Sym])
          (fun q => by simp [NextOk, Sym, Magic])

end Bzip2.Proofs.StreamInvariance.Machine.Post
