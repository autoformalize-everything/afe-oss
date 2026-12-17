import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort
import Bzip2.Proofs.Compress.MainSort.Gt

/-!
# `mainGtU`: the Oracle's `gt`, one comparison at a time

The Oracle's `gt` (`Bzip2.Oracle.Compress.MainSort`, private; `trial/oracle-map.tsv`) is what
`mainGtU` is proved against. The project's `Bzip2.Proofs.Compress.MainSort.Gt` already writes it as
its loops (`gt_eq`): `cmp12`, the first twelve comparisons (`blocksort.c:360-406`); `rounds`, the
`repeat` loop (`blocksort.c:410-466`) whose body `round` runs `cmp8` (eight comparisons) and then
`endRound`; and `verdict`. This module restates those loops the way the imported program runs:
* `gt_cont12`: `gt` is `cont12` of the twelve comparisons, a `for` loop over `List.range' 0 12`,
  so that each step of the C peels one comparison off (`List.forIn_cons`);
* `loopFrom`: the rounds from any state, and `verdict_loopFrom`: the answer of the rounds is
  `contR` of the eight comparisons of the first round (each a `for` loop over `List.range' 0 8`),
  which is either their answer, or what the round's end (`endRound`) leaves: `(false, bud - 1)`
  when `k - 8 < 0`, else the rounds from the next state;
* `budget_le`: the rounds never raise the budget, and `contR_le`: a round that ends without an
  answer leaves at most `bud - 1`. The C's `(*budget)--` (`blocksort.c:464`) is a signed
  decrement; these bound the budgets it passes through by the one the Oracle returns;
* `gt_budget_ge`: `gt` lowers the budget by at most `(n + 8) / 8 + 1`, so a caller whose budget
  is at least `-2^31 + (n + 8) / 8 + 1` meets `mainGtU_refines`'s condition that the budget
  returned is at least `-2^31`.
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open Bzip2.Proofs.Compress.MainSort.Gt
open private gt from Bzip2.Oracle.Compress.MainSort

/-- The rounds of `gt` (`blocksort.c:410-466`) from the state `s`: `rounds` from any state. -/
def loopFrom (B : ByteArray) (Q : Array Nat) (n : Nat) (s : Rounds) : Rounds :=
  forIn (m := Id) Lean.Loop.mk s (round B Q n)

/-- One round of `loopFrom`, the unfolding of the `repeat` loop. -/
theorem loopFrom_eq (B : ByteArray) (Q : Array Nat) (n : Nat) (s : Rounds) :
    loopFrom B Q n s = match round B Q n () s with
      | .done s' => s'
      | .yield s' => loopFrom B Q n s' := by
  unfold loopFrom
  have he : (forIn (m := Id) Lean.Loop.mk s (round B Q n)) =
      Lean.Loop.forIn Lean.Loop.mk s (round B Q n) := rfl
  rw [he, Lean.Loop.forIn_eq_of_monadTail]
  rcases round B Q n () s with s' | s' <;> rfl

/-- The answer of the rounds from the start of a round with `k` and `bud`, once the eight
comparisons of the round give `r`: the answer they found, or, at the round's end (`endRound`,
the places brought back below `n` by `wrapped`), `(false, bud - 1)` if `k - 8 < 0`, else the
rounds from the next state. -/
def contR (B : ByteArray) (Q : Array Nat) (n : Nat) (k bud : Int) (r : Cmp) : Bool × Int :=
  match r.1 with
  | some v => v
  | none =>
    if k - 8 < 0 then (false, bud - 1)
    else verdict (loopFrom B Q n (none, wrapped n r.2.1, wrapped n r.2.2, k - 8, bud - 1))

theorem verdict_loopFrom (B : ByteArray) (Q : Array Nat) (n i j : Nat) (k bud : Int) :
    verdict (loopFrom B Q n (none, i, j, k, bud)) = contR B Q n k bud (cmp8 B Q bud i j) := by
  rw [loopFrom_eq]
  unfold round contR
  dsimp only
  generalize cmp8 B Q bud i j = r
  obtain ⟨r1, ri, rj⟩ := r
  rcases r1 with _ | v
  · dsimp only [Break.runK]
    unfold endRound wrapped
    split_ifs <;> rfl
  · rfl

/-- The answer of `gt` once the first twelve comparisons give `r`: the answer they found, or the
rounds from the places they reached, with `k = n + 8` (`blocksort.c:408`) and the budget given. -/
def cont12 (B : ByteArray) (Q : Array Nat) (n : Nat) (budget : Int) (r : Cmp) : Bool × Int :=
  match r.1 with
  | some v => v
  | none => verdict (loopFrom B Q n (none, r.2.1, r.2.2, (n : Int) + 8, budget))

/-- The Oracle's `gt`: `cont12` of the first twelve comparisons, one `step12` per place. -/
theorem gt_cont12 (B : ByteArray) (Q : Array Nat) (n a b : Nat) (budget : Int) :
    gt B Q n a b budget =
      cont12 B Q n budget (forIn (m := Id) (List.range' 0 12) (none, a, b) (step12 B budget)) := by
  rw [gt_eq]
  unfold gtM cmp12 cont12 rounds
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  generalize forIn (m := Id) (List.range' 0 12) (none, a, b) (step12 B budget) = r
  obtain ⟨r1, ri, rj⟩ := r
  rcases r1 with _ | v <;> rfl

/-! ### Peeling one iteration off a `for` loop -/

theorem forIn_cons_yield {β : Type} (f : Nat → β → Id (ForInStep β)) (x : Nat) (l : List Nat)
    (b b' : β) (h : f x b = .yield b') :
    forIn (m := Id) (x :: l) b f = forIn (m := Id) l b' f := by
  rw [List.forIn_cons, h]
  rfl

theorem forIn_cons_done {β : Type} (f : Nat → β → Id (ForInStep β)) (x : Nat) (l : List Nat)
    (b b' : β) (h : f x b = .done b') :
    forIn (m := Id) (x :: l) b f = b' := by
  rw [List.forIn_cons, h]
  rfl

theorem forIn_nil' {β : Type} (f : Nat → β → Id (ForInStep β)) (b : β) :
    forIn (m := Id) ([] : List Nat) b f = b := rfl

/-! ### The budget -/

/-- An answer of the eight comparisons of a round carries the budget they were given. -/
theorem cmp8_some (B : ByteArray) (Q : Array Nat) (bud : Int) (i j : Nat) (v : Bool × Int)
    (h : (cmp8 B Q bud i j).1 = some v) : v.2 = bud := by
  have hx := forIn_range_exit (step8 B Q bud) (fun _ s => s.1 = none)
    (fun _ s => ∃ v, s.1 = some v ∧ v.2 = bud) 8
    (fun t s _ hs => by
      obtain ⟨s1, x, y⟩ := s
      dsimp only at hs
      subst hs
      by_cases hb : (B.get! x).toNat = (B.get! y).toNat
      · by_cases hq : Q[x]! = Q[y]!
        · exact Or.inl ⟨_, step8_of_eq hb hq, rfl⟩
        · exact Or.inr ⟨_, step8_of_quad_ne hb hq, _, rfl, rfl⟩
      · exact Or.inr ⟨_, step8_of_byte_ne hb, _, rfl, rfl⟩)
    (none, i, j) rfl
  unfold cmp8 at h
  rcases hx with hx | ⟨t, _, v', hv', hv2⟩
  · rw [hx] at h
    cases h
  · rw [hv'] at h
    cases h
    exact hv2

/-- The rounds never raise the budget. -/
theorem budget_le (B : ByteArray) (Q : Array Nat) (n : Nat) :
    ∀ (m i j : Nat) (k bud : Int), k.toNat = m →
      (verdict (loopFrom B Q n (none, i, j, k, bud))).2 ≤ bud := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j k bud hm
    rw [verdict_loopFrom]
    unfold contR
    generalize hr : cmp8 B Q bud i j = r
    obtain ⟨r1, ri, rj⟩ := r
    rcases r1 with _ | v
    · dsimp only
      split_ifs with hk
      · show bud - 1 ≤ bud
        omega
      · have := ih (k - 8).toNat (by omega) (wrapped n ri) (wrapped n rj) (k - 8) (bud - 1) rfl
        omega
    · dsimp only
      have := cmp8_some B Q bud i j v (by rw [hr])
      omega

/-- A round that ends without an answer leaves a budget of at most `bud - 1`. -/
theorem contR_le (B : ByteArray) (Q : Array Nat) (n : Nat) (k bud : Int) (i j : Nat) :
    (contR B Q n k bud (none, i, j)).2 ≤ bud - 1 := by
  unfold contR
  dsimp only
  split_ifs
  · exact Int.le_refl (bud - 1)
  · exact budget_le B Q n _ _ _ _ _ rfl

/-- An answer of the first twelve comparisons carries the budget they were given. -/
theorem cmp12_some (B : ByteArray) (budget : Int) (a b : Nat) (v : Bool × Int)
    (h : (cmp12 B budget a b).1 = some v) : v.2 = budget := by
  have hx := forIn_range_exit (step12 B budget) (fun _ s => s.1 = none)
    (fun _ s => ∃ v, s.1 = some v ∧ v.2 = budget) 12
    (fun t s _ hs => by
      obtain ⟨s1, x, y⟩ := s
      dsimp only at hs
      subst hs
      by_cases hb : (B.get! x).toNat = (B.get! y).toNat
      · exact Or.inl ⟨_, step12_of_eq hb, rfl⟩
      · exact Or.inr ⟨_, step12_of_ne hb, _, rfl, rfl⟩)
    (none, a, b) rfl
  unfold cmp12 at h
  rcases hx with hx | ⟨t, _, v', hv', hv2⟩
  · rw [hx] at h
    cases h
  · rw [hv'] at h
    cases h
    exact hv2

/-- The rounds from `k = m` lower the budget by at most `m / 8 + 1`: one per round, and a round
starts at most `m / 8 + 1` times (`k` falls by 8 each time, `blocksort.c:463-466`). -/
theorem budget_ge (B : ByteArray) (Q : Array Nat) (n : Nat) :
    ∀ (m i j : Nat) (k bud : Int), k = m →
      bud - ((m / 8 + 1 : Nat) : Int) ≤ (verdict (loopFrom B Q n (none, i, j, k, bud))).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j k bud hm
    rw [verdict_loopFrom]
    unfold contR
    generalize hr : cmp8 B Q bud i j = r
    obtain ⟨r1, ri, rj⟩ := r
    rcases r1 with _ | v
    · dsimp only
      split_ifs with hk
      · show bud - ((m / 8 + 1 : Nat) : Int) ≤ bud - 1
        omega
      · have := ih (m - 8) (by omega) (wrapped n ri) (wrapped n rj) (k - 8) (bud - 1)
          (by omega)
        omega
    · dsimp only
      have := cmp8_some B Q bud i j v (by rw [hr])
      omega

/-- `gt` lowers the budget by at most `(n + 8) / 8 + 1`, the number of rounds from
`k = n + 8` (`blocksort.c:408`): so a call with a budget of at least
`-2^31 + (n + 8) / 8 + 1` leaves one of at least `-2^31`. -/
theorem gt_budget_ge (B : ByteArray) (Q : Array Nat) (n a b : Nat) (budget : Int) :
    budget - (((n + 8) / 8 + 1 : Nat) : Int) ≤ (gt B Q n a b budget).2 := by
  have hc : cmp12 B budget a b =
      forIn (m := Id) (List.range' 0 12) (none, a, b) (step12 B budget) := by
    unfold cmp12
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  rw [gt_cont12, ← hc]
  unfold cont12
  generalize hr : cmp12 B budget a b = r
  obtain ⟨r1, ri, rj⟩ := r
  rcases r1 with _ | v
  · exact budget_ge B Q n (n + 8) ri rj _ budget (by omega)
  · dsimp only
    have := cmp12_some B budget a b v (by rw [hr])
    omega

end Bzip2LeanMLIR.Fn.mainGtU
