import Bzip2.Oracle.Stream.Decompress.Parser
import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Machine.Fill
import Bzip2.Proofs.StreamInvariance.Header.Arms

/-!
# Stream invariance, block header: the arms keep the 16 flags of `inUse16`

The arm of a group flag (`decompress.c:267-272`) sets the flag with `set!`, which does nothing
for an index past the end of the array: the parser reads the symbol map as `Header.parse` does
only if `inUse16` has its 16 entries (`Header.block_header_of_size`). Every state the parser
reaches has them, since the state it starts in has them and no arm changes their number
(`inUse16_size_of_arm`, `inUse16_size_of_halts`, `inUse16_size_of_steps`).

The proof is a small Hoare logic on `M` that follows the size of `inUse16` (`Keeps`), as
`Machine.Post` does for the labels: each arm is unfolded into `bind`, `if`, `match`, `pure`,
`stop`, `getBits`, `modify`, `modifyGet` and `get`, which are taken one at a time by the lemmas
`keeps_*`, and what is left at the leaves is a state update.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Size

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine

/-- Every run of `x`, from any state, however it ends, leaves `inUse16` as long as it was. -/
structure Keeps {α : Type} (x : M α) : Prop where
  /-- The state after the run from `m`. -/
  size : ∀ m, ((x.run.run m).2).inUse16.size = m.inUse16.size

/-- `GET_BITS`'s loop only moves the buffer. -/
theorem fill_inUse16 (n : Nat) (m : State) : (fill m n).inUse16 = m.inUse16 := by
  induction m using fill.induct n with
  | case1 m hstop =>
    rw [fill]
    simp only [hstop, ↓reduceIte]
  | case2 m hgo byte ih =>
    rw [fill]
    simp only [hgo, ↓reduceIte]
    exact ih

/-- `pure a` keeps it. -/
theorem keeps_pure {α : Type} {a : α} : Keeps (pure a : M α) := ⟨fun _ => rfl⟩

/-- `stop r` keeps it. -/
theorem keeps_stop {α : Type} {r : Ret} : Keeps (stop r : M α) := ⟨fun _ => rfl⟩

/-- A bind keeps it if both its parts do. -/
theorem keeps_bind {α β : Type} {x : M α} {f : α → M β} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  constructor
  intro m
  rw [Arms.run_bind]
  have h := hx.size m
  rcases hxm : x.run.run m with ⟨_ | a, m1⟩
  · rw [hxm] at h
    exact h
  · rw [hxm] at h
    simp only
    rw [(hf a).size m1]
    exact h

/-- `pure a >>= f` keeps it if `f a` does. -/
theorem keeps_pure_bind {α β : Type} {a : α} {f : α → M β} (h : Keeps (f a)) :
    Keeps (pure a >>= f) := by
  rw [pure_bind]
  exact h

/-- `stop r >>= f` keeps it. -/
theorem keeps_stop_bind {α β : Type} {r : Ret} {f : α → M β} : Keeps (stop r >>= f) :=
  ⟨fun _ => rfl⟩

/-- `modify` keeps it if the update does. -/
theorem keeps_modify {f : State → State} (h : ∀ m, (f m).inUse16.size = m.inUse16.size) :
    Keeps (modify f) :=
  ⟨fun m => by rw [Arms.run_modify]; exact h m⟩

/-- `modifyGet` keeps it if the update does. -/
theorem keeps_modifyGet {α : Type} {f : State → α × State}
    (h : ∀ m, (f m).2.inUse16.size = m.inUse16.size) : Keeps (modifyGet f) :=
  ⟨fun m => by rw [Arms.run_modifyGet]; exact h m⟩

/-- `get` keeps it. -/
theorem keeps_get : Keeps (get : M State) := ⟨fun _ => rfl⟩

/-- `getBits` keeps it. -/
theorem keeps_getBits {l : Pc} {n : Nat} : Keeps (getBits l n) := by
  constructor
  intro m
  rw [Fill.getBits_run]
  split
  · simp only [fill_inUse16]
  · simp only [fill_inUse16]

/-- Both branches of an `if`. -/
theorem keeps_ite {α : Type} {c : Prop} [Decidable c] {a b : M α} (ha : c → Keeps a)
    (hb : ¬ c → Keeps b) : Keeps (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    exact ha h
  · simp only [h, ↓reduceIte]
    exact hb h

/-- Both branches of an `if` that a bind continues. -/
theorem keeps_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : M α} {f : α → M β}
    (ha : c → Keeps (a >>= f)) (hb : ¬ c → Keeps (b >>= f)) :
    Keeps ((if c then a else b) >>= f) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    exact ha h
  · simp only [h, ↓reduceIte]
    exact hb h

/-- The tail of `GET_MTF_VAL` and what follows a symbol keep it. -/
theorem keeps_lookup (l2 : Pc) : Keeps (Parser.lookup l2) := by
  simp only [Parser.symHead, Parser.finishBlock, Parser.runEnd,
      Parser.byteSym, Parser.runDigit, Parser.topOfLoop, Parser.afterSym, Parser.lookup,
      gets, test, bind_assoc]
  repeat' (first
    | intro _
    | with_reducible apply keeps_stop
    | with_reducible apply keeps_pure
    | with_reducible apply keeps_modify
    | with_reducible apply keeps_modifyGet
    | with_reducible apply keeps_get
    | with_reducible apply keeps_stop_bind
    | with_reducible apply keeps_pure_bind
    | with_reducible apply keeps_ite_bind
    | with_reducible apply keeps_bind
    | with_reducible apply keeps_ite
    | split)
  all_goals rfl

/-- Every arm keeps it. -/
theorem keeps_arm (pc : Pc) : Keeps (Parser.arm pc) := by
  cases pc <;>
  · simp only [Parser.arm, Parser.expect, Parser.levelByte, Parser.blockCrcByte,
      Parser.origPtrByte, Parser.combinedCrcByte, Parser.mapDone, Parser.selectorsDone,
      Parser.codingCheck, Parser.symHead, Parser.startSymbols, Parser.groupDone, Parser.symBits,
      Parser.symBit, gets, test, bind_assoc]
    repeat' (first
      | intro _
      | with_reducible apply keeps_stop
      | with_reducible apply keeps_pure
      | with_reducible apply keeps_getBits
      | with_reducible apply keeps_modify
      | with_reducible apply keeps_modifyGet
      | with_reducible apply keeps_get
      | with_reducible apply keeps_stop_bind
      | with_reducible apply keeps_pure_bind
      | with_reducible apply keeps_ite_bind
      | with_reducible apply keeps_bind
      | with_reducible apply keeps_ite)
    all_goals first
      | rfl
      | (split <;> rfl)
      | simp
      | exact keeps_lookup _

/-- An arm that goes on at a label keeps it. -/
theorem inUse16_size_of_arm {pc pc' : Pc} {m m' : State} (h : Arm pc m pc' m') :
    m'.inUse16.size = m.inUse16.size := by
  have := (keeps_arm pc).size m
  rw [show (Parser.arm pc).run.run m = (.ok pc', m') from h] at this
  exact this

/-- An arm that ends the call keeps it. -/
theorem inUse16_size_of_halts {pc : Pc} {ret : Ret} {m m' : State} (h : Halts pc m ret m') :
    m'.inUse16.size = m.inUse16.size := by
  have := (keeps_arm pc).size m
  rw [show (Parser.arm pc).run.run m = (.error ret, m') from h] at this
  exact this

/-- Arms one after the other keep it. -/
theorem inUse16_size_of_steps {pc pc' : Pc} {m m' : State} (h : Steps pc m pc' m') :
    m'.inUse16.size = m.inUse16.size := by
  induction h with
  | refl => rfl
  | tail _ ha ih => rw [inUse16_size_of_arm ha, ih]

end Bzip2.Proofs.StreamInvariance.Header.Block.Size
