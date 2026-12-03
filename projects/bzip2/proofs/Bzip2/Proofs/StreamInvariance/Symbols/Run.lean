import Bzip2.Proofs.StreamInvariance.Machine

/-!
# Stream invariance: running the parser's monad

The parser's arms are programs in `Machine.M`, an exception monad over the state. This module
gives how its building blocks run (`run_bind`, `modify_bind_run`, ...), that `getBits` only
ever stops with `Ret.needInput` (`decompress.c:54`), and how the head of `GET_MTF_VAL`,
`Parser.symHead` (`decompress.c:76-88`), runs: `symHead_run`, with the state it leaves,
`head`.
-/

namespace Bzip2.Proofs.StreamInvariance.Symbols.Run

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine

theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : State) :
    (x >>= f).run.run m = match x.run.run m with
      | (.ok a, m') => (f a).run.run m'
      | (.error e, m') => (.error e, m') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run m with ⟨_ | _, _⟩ <;> rfl

theorem modifyGet_bind_run {α β : Type} (f : State → α × State) (g : α → M β) (m : State) :
    (modifyGet f >>= g).run.run m = (g (f m).1).run.run (f m).2 := by
  rw [run_bind]
  rfl

theorem modify_bind_run {β : Type} (f : State → State) (g : PUnit → M β) (m : State) :
    (modify f >>= g).run.run m = (g ()).run.run (f m) := by
  rw [run_bind]
  rfl

theorem gets_bind_run {α β : Type} (f : State → α) (g : α → M β) (m : State) :
    (gets f >>= g).run.run m = (g (f m)).run.run m := by
  rw [run_bind]
  rfl

theorem test_bind_run {β : Type} (p : State → Prop) [DecidablePred p] (g : Bool → M β)
    (m : State) : (test p >>= g).run.run m = (g (decide (p m))).run.run m := by
  rw [run_bind]
  rfl

theorem modify_run (f : State → State) (m : State) :
    (modify f : M PUnit).run.run m = (.ok (), f m) := rfl

theorem pure_run {α : Type} (a : α) (m : State) : (pure a : M α).run.run m = (.ok a, m) := rfl

theorem stop_run {α : Type} (r : Ret) (m : State) : (stop r : M α).run.run m = (.error r, m) :=
  rfl

theorem stop_bind_run {α β : Type} (r : Ret) (g : α → M β) (m : State) :
    (stop r >>= g).run.run m = (.error r, m) := rfl

theorem pure_bind_run {α β : Type} (a : α) (g : α → M β) (m : State) :
    (pure a >>= g).run.run m = (g a).run.run m := rfl

/-- `GET_BITS` stops a call only for want of input (`decompress.c:54`). -/
theorem getBits_err (label : Pc) (n : Nat) (m m' : State) (e : Ret)
    (h : (getBits label n).run.run m = (.error e, m')) : e = .needInput := by
  unfold getBits at h
  rw [modifyGet_bind_run] at h
  split at h
  · rw [pure_run] at h
    cases h
  · rw [stop_run] at h
    cases h
    rfl

/-- The state `Parser.symHead` leaves when it does not stop: the next selector taken if the group
is used up, one symbol of the group taken, and `zn` the shortest code length of its table. -/
def head (m : State) : State :=
  if m.groupPos = 0 then
    { m with
      groupsUsed := m.groupsUsed + 1, groupPos := Parser.groupSize - 1,
      gSel := m.selector[m.groupsUsed]!, zn := (m.tables[(m.selector[m.groupsUsed]!)]!).minLen }
  else { m with groupPos := m.groupPos - 1, zn := (m.tables[m.gSel]!).minLen }

/-- `Parser.symHead` stops with `BZ_DATA_ERROR` when the group is used up and no selector is
left (`decompress.c:78-79`), and else leaves `head`. -/
theorem symHead_run (m : State) :
    Parser.symHead.run.run m =
      if m.groupPos = 0 ∧ m.nSelectors ≤ m.groupsUsed then (.error .dataError, m)
      else (.ok (), head m) := by
  unfold Parser.symHead
  rw [gets_bind_run]
  by_cases h0 : m.groupPos = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, true_and, test_bind_run]
    by_cases hs : m.nSelectors ≤ m.groupsUsed
    · simp only [ge_iff_le, hs, decide_true, ↓reduceIte, stop_bind_run]
    · simp only [ge_iff_le, hs, decide_false, Bool.false_eq_true, ↓reduceIte, modify_bind_run,
        modify_run, head, h0]
  · have : (m.groupPos == 0) = false := by simpa using h0
    simp only [this, Bool.false_eq_true, ↓reduceIte, h0, false_and, modify_run,
      head]

end Bzip2.Proofs.StreamInvariance.Symbols.Run
