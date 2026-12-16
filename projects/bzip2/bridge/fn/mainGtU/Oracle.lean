import Batteries.Tactic.OpenPrivate
import Bzip2.Proofs.Compress.MainSort.Gt

/-!
# `mainGtU`: the Oracle's `gt`, one comparison at a time

The Oracle's `gt` (`Bzip2.Oracle.Compress.MainSort.gt`) is, by `Proofs.Compress.MainSort.Gt.gt_eq`,
its loops put together: the first twelve comparisons (`cmp12`, a `for` loop over `[0:12]` of
`step12`), then the rounds (`rounds`, a `repeat` loop of `round`), each round eight comparisons
(`cmp8`, a `for` loop over `[0:8]` of `step8`). The lifted code has one block per comparison.
This module states `gt` as the blocks go: from the `t`-th of the first twelve comparisons on
(`pro12`), and from the `t`-th comparison of a round on (`rnd`), each with what happens next;
`pro12_step`, `rnd_step`, `pro12_last` and `rnd_last` say what one comparison does, and
`gt_eq_pro12` and `verdict_eq_rnd` start them. `verdict_le` says that the rounds only lower the
budget, `verdict_ge` by at most one per round; `gt_budget` puts them together for callers.
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Proofs.Compress.MainSort.Gt
open private gt from Bzip2.Oracle.Compress.MainSort

/-- The rounds from the state `s` (`blocksort.c:408-466`): the Oracle's `repeat` loop. -/
def roundsFrom (block : ByteArray) (quadrant : Array Nat) (n : Nat) (s : Rounds) : Rounds :=
  forIn (m := Id) Lean.Loop.mk s (round block quadrant n)

/-- One round, then the rest: the `repeat` loop unfolded once. -/
theorem roundsFrom_eq (block : ByteArray) (quadrant : Array Nat) (n : Nat) (s : Rounds) :
    roundsFrom block quadrant n s =
      match round block quadrant n () s with
      | .done s' => s'
      | .yield s' => roundsFrom block quadrant n s' := by
  unfold roundsFrom
  show Lean.Loop.forIn Lean.Loop.mk s (round block quadrant n) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  generalize round block quadrant n () s = r
  cases r <;> rfl

/-- The first twelve comparisons from the `t`-th on, from the places `a + t` and `b + t`, then
the rounds (`blocksort.c:360-468`). -/
def pro12 (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) (t : Nat) :
    Bool × Int :=
  let r := forIn (m := Id) (List.range' t (12 - t)) ((none, a + t, b + t) : Cmp)
    (step12 block budget)
  Break.runK r.1 (fun _ => verdict (rounds block quadrant n r.2.1 r.2.2 budget)) (fun r => r)

theorem gt_eq_pro12 (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    gt block quadrant n a b budget = pro12 block quadrant n a b budget 0 := by
  rw [gt_eq]
  unfold gtM pro12 cmp12
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

/-- One of the first twelve comparisons (`blocksort.c:360-406`): the answer if the bytes differ,
else on to the next. -/
theorem pro12_step (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int)
    (t : Nat) (ht : t < 12) :
    pro12 block quadrant n a b budget t =
      if (block.get! (a + t)).toNat ≠ (block.get! (b + t)).toNat then
        (decide ((block.get! (a + t)).toNat > (block.get! (b + t)).toNat), budget)
      else pro12 block quadrant n a b budget (t + 1) := by
  unfold pro12
  rw [show 12 - t = (12 - (t + 1)) + 1 by omega, List.range'_succ, List.forIn_cons]
  by_cases h : (block.get! (a + t)).toNat = (block.get! (b + t)).toNat
  · rw [step12_of_eq h, ite_eq_right (not_not.mpr h)]
    simp only [Nat.add_assoc]
    rfl
  · rw [step12_of_ne h, ite_eq_left h]
    rfl

/-- After the first twelve comparisons: the rounds from the places `a + 12` and `b + 12`, with
`k = nblock + 8` (`blocksort.c:408`). -/
theorem pro12_last (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    pro12 block quadrant n a b budget 12 =
      verdict (roundsFrom block quadrant n (none, a + 12, b + 12, (n : Int) + 8, budget)) := by
  rfl

/-- What the rounds give from the `t`-th comparison of the round at the places `i` and `j`, with
`k` and the budget `B`: the comparisons from the places `i + t` and `j + t` on; if none differs,
the end of the round (`blocksort.c:460-466`) and the rounds after it. -/
def rnd (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k B : Int) (t : Nat) :
    Bool × Int :=
  let r := forIn (m := Id) (List.range' t (8 - t)) ((none, i + t, j + t) : Cmp)
    (step8 block quadrant B)
  Break.runK r.1
    (fun _ => if k - 8 < 0 then (false, B - 1)
      else verdict (roundsFrom block quadrant n (none, wrapped n r.2.1, wrapped n r.2.2, k - 8,
        B - 1)))
    (fun v => v)

/-- The rounds from the places `i` and `j` are the round there, from its first comparison. -/
theorem verdict_eq_rnd (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k B : Int) :
    verdict (roundsFrom block quadrant n (none, i, j, k, B)) = rnd block quadrant n i j k B 0 := by
  rw [roundsFrom_eq]
  unfold rnd round
  have hc : cmp8 block quadrant B i j =
      forIn (m := Id) (List.range' 0 (8 - 0)) ((none, i + 0, j + 0) : Cmp)
        (step8 block quadrant B) := by
    unfold cmp8
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rfl
  dsimp only
  rw [hc]
  generalize forIn (m := Id) (List.range' 0 (8 - 0)) ((none, i + 0, j + 0) : Cmp)
    (step8 block quadrant B) = r
  rcases r with ⟨_ | v, ri, rj⟩
  · dsimp only [Break.runK]
    have hw : (if ri ≥ n then
          if rj ≥ n then endRound k B (ri - n) (rj - n) else endRound k B (ri - n) rj
        else if rj ≥ n then endRound k B ri (rj - n) else endRound k B ri rj) =
        endRound k B (wrapped n ri) (wrapped n rj) := by
      unfold wrapped
      split_ifs <;> rfl
    rw [hw]
    unfold endRound
    by_cases hk : k - 8 < 0
    · rw [ite_eq_left hk, ite_eq_left hk]; rfl
    · rw [ite_eq_right hk, ite_eq_right hk]; rfl
  · rfl

/-- One comparison of a round (`blocksort.c:412-416`): the answer if the bytes differ, else
the answer if the quadrant values differ, else on to the next. -/
theorem rnd_step (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k B : Int) (t : Nat)
    (ht : t < 8) :
    rnd block quadrant n i j k B t =
      if (block.get! (i + t)).toNat ≠ (block.get! (j + t)).toNat then
        (decide ((block.get! (i + t)).toNat > (block.get! (j + t)).toNat), B)
      else if quadrant[i + t]! ≠ quadrant[j + t]! then
        (decide (quadrant[i + t]! > quadrant[j + t]!), B)
      else rnd block quadrant n i j k B (t + 1) := by
  unfold rnd
  rw [show 8 - t = (8 - (t + 1)) + 1 by omega, List.range'_succ, List.forIn_cons]
  by_cases h : (block.get! (i + t)).toNat = (block.get! (j + t)).toNat
  · rw [ite_eq_right (not_not.mpr h)]
    by_cases hq : quadrant[i + t]! = quadrant[j + t]!
    · rw [step8_of_eq h hq, ite_eq_right (not_not.mpr hq)]
      simp only [Nat.add_assoc]
      rfl
    · rw [step8_of_quad_ne h hq, ite_eq_left hq]
      rfl
  · rw [step8_of_byte_ne h, ite_eq_left h]
    rfl

/-- The end of a round whose comparisons all agree (`blocksort.c:460-466`): the places, eight
on, brought back into the block; `k` and the budget lowered; the rounds end if `k` is then
negative, with "not greater" (`blocksort.c:468`). -/
theorem rnd_last (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k B : Int) :
    rnd block quadrant n i j k B 8 =
      if k - 8 < 0 then (false, B - 1)
      else verdict (roundsFrom block quadrant n
        (none, wrapped n (i + 8), wrapped n (j + 8), k - 8, B - 1)) := by
  rfl

/-- A round from its `t`-th comparison either answers with the budget it was given or goes on
to its end. -/
theorem rnd_cases (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k B : Int) :
    ∀ r t, t + r = 8 →
      (∃ b, rnd block quadrant n i j k B t = (b, B)) ∨
        rnd block quadrant n i j k B t = rnd block quadrant n i j k B 8 := by
  intro r
  induction r with
  | zero => intro t ht; right; rw [show t = 8 by omega]
  | succ r ih =>
    intro t ht
    rw [rnd_step block quadrant n i j k B t (by omega)]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact ih (t + 1) (by omega)

/-- The rounds only lower the budget. -/
theorem verdict_le (block : ByteArray) (quadrant : Array Nat) (n : Nat) :
    ∀ (c : Nat) (k : Int) (i j : Nat) (B : Int), k.toNat = c →
      (verdict (roundsFrom block quadrant n (none, i, j, k, B))).2 ≤ B := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro k i j B hc
    rw [verdict_eq_rnd]
    rcases rnd_cases block quadrant n i j k B 8 0 rfl with ⟨b, hb⟩ | he
    · rw [hb]
      exact Int.le_refl B
    · rw [he, rnd_last]
      split_ifs with hk
      · dsimp only; omega
      · have := ih (k - 8).toNat (by omega) (k - 8) (wrapped n (i + 8)) (wrapped n (j + 8))
          (B - 1) rfl
        omega

/-- The rounds lower the budget by at most one per round: by at most `k / 8 + 1` from `k ≥ 0`
(`k -= 8` and `(*budget)--` once a round, until `k < 0`, `blocksort.c:463-466`). -/
theorem verdict_ge (block : ByteArray) (quadrant : Array Nat) (n : Nat) :
    ∀ (c : Nat) (k : Int) (i j : Nat) (B : Int), k.toNat = c → 0 ≤ k →
      B - (k / 8 + 1) ≤ (verdict (roundsFrom block quadrant n (none, i, j, k, B))).2 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro k i j B hc hk0
    rw [verdict_eq_rnd]
    rcases rnd_cases block quadrant n i j k B 8 0 rfl with ⟨b, hb⟩ | he
    · rw [hb]
      dsimp only
      omega
    · rw [he, rnd_last]
      split_ifs with hk
      · dsimp only; omega
      · have := ih (k - 8).toNat (by omega) (k - 8) (wrapped n (i + 8)) (wrapped n (j + 8))
          (B - 1) rfl (by omega)
        omega

/-- **The budget `gt` leaves.** The Oracle's `gt` lowers the budget by at most
`(nblock + 8) / 8 + 1`, one per round (`k = nblock + 8`, `blocksort.c:408`), and never raises
it. So a caller meets `Hyps.budget_ge` whenever `-2 ^ 31 + (nblock + 8) / 8 + 1 ≤ budget`. -/
theorem gt_budget (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    budget - (((n : Int) + 8) / 8 + 1) ≤ (gt block quadrant n a b budget).2 ∧
      (gt block quadrant n a b budget).2 ≤ budget := by
  rw [gt_eq_pro12]
  suffices ∀ r t, t + r = 12 →
      budget - (((n : Int) + 8) / 8 + 1) ≤ (pro12 block quadrant n a b budget t).2 ∧
        (pro12 block quadrant n a b budget t).2 ≤ budget from this 12 0 rfl
  intro r
  induction r with
  | zero =>
    intro t ht
    obtain rfl : t = 12 := by omega
    rw [pro12_last]
    exact ⟨verdict_ge block quadrant n _ _ _ _ _ rfl (by omega),
      verdict_le block quadrant n _ _ _ _ _ rfl⟩
  | succ r ih =>
    intro t ht
    rw [pro12_step block quadrant n a b budget t (by omega)]
    split_ifs
    · dsimp only
      refine ⟨?_, ?_⟩ <;> omega
    · exact ih (t + 1) (by omega)

end Bzip2.Bridge.Fn.mainGtU
