import fn.mainGtU.Oracle
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Proofs.Compress.MainSort.Shell

/-!
# `mainSimpleSort`: the Oracle's `simpleSort`, one iteration at a time

`ShellModel.simpleSort_eq` (`proofs/`) says that the Oracle's `simpleSort` is its loops put
together. This module unfolds each loop once, as the blocks of the lifted code go:

* `shiftLoop_eq`: the loop of one insertion (`blocksort.c:514-520`);
* `insFrom`, `insFrom_eq`: the insertions of a pass from the place `i` on (`blocksort.c:507-553`);
* `passFrom`, `passLoop_eq`: the passes from `hp` gaps left on (`blocksort.c:504-554`);
* `gapFrom`, `gapFrom_eq`: the search for the first gap (`blocksort.c:500-501`).

Each loop only lowers the budget (`shiftLoop_le`, `insFrom_le`, `passFrom_le`, from the callee's
`gt_budget`), so a bound from below on the budget at the end is one on the budget after every
comparison. Each keeps the size of the rotation map and, in the places `lo .. hi`, entries below
`nblock` (`InWin`).
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Proofs.Compress.MainSort.ShellModel
open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-- A `repeat` loop unfolded once. -/
theorem loop_eq {β : Type} (f : Unit → β → Id (ForInStep β)) (s : β) :
    forIn (m := Id) Lean.Loop.mk s f =
      match f () s with
      | .done s' => s'
      | .yield s' => forIn (m := Id) Lean.Loop.mk s' f := by
  show Lean.Loop.forIn Lean.Loop.mk s f = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  generalize f () s = r
  cases r <;> rfl

/-! ## The gaps -/

theorem gaps_pos (k : Nat) (h : k < 14) : 1 ≤ gaps[k]! :=
  Bzip2.Proofs.Compress.MainSort.Shell.gaps_pos k h

theorem gaps_le (k : Nat) (h : k < 14) : gaps[k]! ≤ 2391484 := by
  revert k; decide

/-- The search from `hp` on (`blocksort.c:501`). -/
def gapFrom (size hp : Nat) : Nat :=
  forIn (m := Id) Lean.Loop.mk hp fun _ hp =>
    if gaps[hp]! < size then pure (ForInStep.yield (hp + 1)) else pure (ForInStep.done hp)

theorem gapFrom_eq (size hp : Nat) :
    gapFrom size hp = if gaps[hp]! < size then gapFrom size (hp + 1) else hp := by
  unfold gapFrom
  rw [loop_eq]
  split_ifs <;> rfl

/-! ## One insertion -/

section
variable (block : ByteArray) (quadrant : Array Nat) (n lo h d : Nat)

theorem shiftLoop_eq (v : Nat) (q : Array Nat) (B : Int) (j : Nat) :
    shiftLoop block quadrant n lo h d v (q, B, j) =
      if (gt block quadrant n (q[j - h]! + d) (v + d) B).1 = true then
        if j - h ≤ lo + h - 1 then
          (q.set! j q[j - h]!, (gt block quadrant n (q[j - h]! + d) (v + d) B).2, j - h)
        else shiftLoop block quadrant n lo h d v
          (q.set! j q[j - h]!, (gt block quadrant n (q[j - h]! + d) (v + d) B).2, j - h)
      else (q, (gt block quadrant n (q[j - h]! + d) (v + d) B).2, j) := by
  unfold shiftLoop
  rw [loop_eq]
  conv_lhs => unfold shiftStep
  dsimp only
  cases hg : (gt block quadrant n (q[j - h]! + d) (v + d) B).1
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-- `gt` only lowers the budget (`gt_budget`, the callee's). -/
theorem gt_le (a b : Nat) (B : Int) : (gt block quadrant n a b B).2 ≤ B :=
  (Bzip2.Bridge.Fn.mainGtU.gt_budget block quadrant n a b B).2

variable {h}

/-- The loop of an insertion only lowers the budget. -/
theorem shiftLoop_le (hh : 1 ≤ h) (v : Nat) : ∀ (c : Nat) (q : Array Nat) (B : Int) (j : Nat),
    j = c → lo + h ≤ j → (shiftLoop block quadrant n lo h d v (q, B, j)).2.1 ≤ B := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q B j hj hlo
    have hg := gt_le block quadrant n (q[j - h]! + d) (v + d) B
    rw [shiftLoop_eq]
    split_ifs with h1 h2
    · exact hg
    · exact Int.le_trans (ih (j - h) (by omega) _ _ (j - h) rfl (by omega)) hg
    · exact hg

end

/-- The rotation map `q` during the sort of the places `lo .. hi` of the map `p`: as many
entries, and those at the places `lo .. hi` are below `n`. -/
structure InWin (p : Array Nat) (n lo hi : Nat) (q : Array Nat) : Prop where
  size : q.size = p.size
  lt : ∀ i, lo ≤ i → i ≤ hi → q[i]! < n

theorem InWin.set {p q : Array Nat} {n lo hi : Nat} (h : InWin p n lo hi q) (j v : Nat)
    (hv : v < n) : InWin p n lo hi (q.set! j v) := by
  refine ⟨by simpa using h.size, fun i h1 h2 => ?_⟩
  rw [Bzip2.Proofs.Compress.Fallback.Arrays.getElem!_set!]
  split_ifs
  · exact hv
  · exact h.lt i h1 h2

/-- The loop of an insertion keeps `InWin`, and the place it ends at is in `lo .. j`. -/
theorem shiftLoop_win (block : ByteArray) (quadrant : Array Nat) {p : Array Nat} {n lo hi h : Nat}
    (d : Nat) (hh : 1 ≤ h) (v : Nat) : ∀ (c : Nat) (q : Array Nat) (B : Int) (j : Nat),
    j = c → lo + h ≤ j → j ≤ hi → InWin p n lo hi q →
      InWin p n lo hi (shiftLoop block quadrant n lo h d v (q, B, j)).1 ∧
        lo ≤ (shiftLoop block quadrant n lo h d v (q, B, j)).2.2 ∧
        (shiftLoop block quadrant n lo h d v (q, B, j)).2.2 ≤ j := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q B j hj hlo hhi hw
    have hw' := hw.set j _ (hw.lt (j - h) (by omega) (by omega))
    rw [shiftLoop_eq]
    split_ifs with h1 h2
    · exact ⟨hw', by dsimp only; omega, by dsimp only; omega⟩
    · obtain ⟨a1, a2, a3⟩ := ih (j - h) (by omega) _
        (gt block quadrant n (q[j - h]! + d) (v + d) B).2 (j - h) rfl (by omega) (by omega) hw'
      exact ⟨a1, a2, by omega⟩
    · exact ⟨hw, by dsimp only; omega, by dsimp only; omega⟩

/-! ## The insertions of a pass -/

section
variable (block : ByteArray) (quadrant : Array Nat) (n lo hi h d : Nat)

/-- The insertions of the pass with the gap `h` from the place `i` on. -/
def insFrom (i : Nat) (q : Array Nat) (B : Int) : InsertState :=
  forIn (m := Id) (List.range' i (hi + 1 - i)) ((none, q, B) : InsertState)
    (insertStep block quadrant n lo h d)

theorem insertLoop_eq (q : Array Nat) (B : Int) :
    insertLoop block quadrant n lo hi h d q B =
      insFrom block quadrant n lo hi h d (lo + h) q B := by
  unfold insertLoop insFrom
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp [Std.Legacy.Range.size]

/-- The loop of the insertion at `i`. -/
abbrev shifted (i : Nat) (q : Array Nat) (B : Int) : ShiftState :=
  shiftLoop block quadrant n lo h d q[i]! (q, B, i)

/-- The rotation map after the insertion at `i` (`blocksort.c:521`). -/
abbrev inserted (i : Nat) (q : Array Nat) (B : Int) : Array Nat :=
  (shifted block quadrant n lo h d i q B).1.set! (shifted block quadrant n lo h d i q B).2.2 q[i]!

theorem insFrom_end (i : Nat) (hi1 : hi < i) (q : Array Nat) (B : Int) :
    insFrom block quadrant n lo hi h d i q B = (none, q, B) := by
  unfold insFrom
  rw [show hi + 1 - i = 0 by omega]
  rfl

theorem insFrom_eq (i : Nat) (hi1 : i ≤ hi) (q : Array Nat) (B : Int) :
    insFrom block quadrant n lo hi h d i q B =
      if (i - (lo + h)) % 3 = 2 ∧ (shifted block quadrant n lo h d i q B).2.1 < 0 then
        (some (inserted block quadrant n lo h d i q B, (shifted block quadrant n lo h d i q B).2.1),
          inserted block quadrant n lo h d i q B, (shifted block quadrant n lo h d i q B).2.1)
      else insFrom block quadrant n lo hi h d (i + 1) (inserted block quadrant n lo h d i q B)
        (shifted block quadrant n lo h d i q B).2.1 := by
  unfold insFrom
  rw [show hi + 1 - i = (hi + 1 - (i + 1)) + 1 by omega, List.range'_succ, List.forIn_cons]
  conv_lhs => unfold insertStep
  dsimp only
  by_cases hc : (i - (lo + h)) % 3 = 2 ∧ (shifted block quadrant n lo h d i q B).2.1 < 0
  · rw [ite_pos hc, ite_pos (by simpa using hc)]
    rfl
  · rw [ite_neg hc, ite_neg (by simpa using hc)]
    rfl

variable {h}

/-- The insertions only lower the budget. -/
theorem insFrom_le (hh : 1 ≤ h) : ∀ (c i : Nat) (q : Array Nat) (B : Int), hi + 1 - i = c →
    lo + h ≤ i → (insFrom block quadrant n lo hi h d i q B).2.2 ≤ B ∧
      ∀ v, (insFrom block quadrant n lo hi h d i q B).1 = some v →
        v = (insFrom block quadrant n lo hi h d i q B).2 := by
  intro c
  induction c with
  | zero =>
    intro i q B hc hlo
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega)]
    exact ⟨Int.le_refl _, fun v hv => by cases hv⟩
  | succ c ih =>
    intro i q B hc hlo
    have hs := shiftLoop_le block quadrant n lo d hh q[i]! i q B i rfl hlo
    rw [insFrom_eq _ _ _ _ _ _ _ _ (by omega)]
    split_ifs
    · exact ⟨hs, fun v hv => by cases hv; rfl⟩
    · obtain ⟨h1, h2⟩ := ih (i + 1) (inserted block quadrant n lo h d i q B)
        (shifted block quadrant n lo h d i q B).2.1 (by omega) (by omega)
      exact ⟨Int.le_trans h1 hs, h2⟩

/-- The budget after the insertion at `i` is at least the one the pass ends with. -/
theorem le_shifted (hh : 1 ≤ h) (i : Nat) (hi0 : lo + h ≤ i) (hi1 : i ≤ hi) (q : Array Nat)
    (B L : Int) (hL : L ≤ (insFrom block quadrant n lo hi h d i q B).2.2) :
    L ≤ (shifted block quadrant n lo h d i q B).2.1 := by
  rw [insFrom_eq _ _ _ _ _ _ _ _ hi1] at hL
  split_ifs at hL
  · exact hL
  · exact Int.le_trans hL (insFrom_le block quadrant n lo hi d hh _ (i + 1) _ _ rfl (by omega)).1

/-- An insertion keeps `InWin`. -/
theorem inserted_win {p : Array Nat} (hh : 1 ≤ h) (i : Nat) (hi0 : lo + h ≤ i) (hi1 : i ≤ hi)
    (q : Array Nat) (B : Int) (hw : InWin p n lo hi q) :
    InWin p n lo hi (inserted block quadrant n lo h d i q B) :=
  (shiftLoop_win block quadrant d hh q[i]! i q B i rfl hi0 hi1 hw).1.set _ _
    (hw.lt i (by omega) hi1)

/-- The insertions keep `InWin`. -/
theorem insFrom_win {p : Array Nat} (hh : 1 ≤ h) : ∀ (c i : Nat) (q : Array Nat) (B : Int),
    hi + 1 - i = c → lo + h ≤ i → InWin p n lo hi q →
      InWin p n lo hi (insFrom block quadrant n lo hi h d i q B).2.1 := by
  intro c
  induction c with
  | zero =>
    intro i q B hc hlo hw
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega)]
    exact hw
  | succ c ih =>
    intro i q B hc hlo hw
    have hw' := inserted_win block quadrant n lo hi d hh i hlo (by omega) q B hw
    rw [insFrom_eq _ _ _ _ _ _ _ _ (by omega)]
    split_ifs
    · exact hw'
    · exact ih (i + 1) _ _ (by omega) (by omega) hw'

end

/-! ## The passes -/

section
variable (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat)

/-- What the sort returns if `hp` gaps are left: the passes with the gaps `hp - 1`, ..., 0. -/
def passFrom : Nat → Array Nat → Int → Array Nat × Int
  | 0, q, B => (q, B)
  | hp + 1, q, B =>
    let r := insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B
    match r.1 with
    | some v => v
    | none => passFrom hp r.2.1 r.2.2

/-- What the sort returns for the state its loop over the gaps ends in. -/
def passEnd (r : PassState) : Array Nat × Int :=
  Break.runK r.1 (fun _ => (r.2.1, r.2.2.1)) (fun v => v)

theorem passLoop_eq (hp : Nat) : ∀ (q : Array Nat) (B : Int),
    passEnd (forIn (m := Id) Lean.Loop.mk ((none, q, B, hp) : PassState)
      (passStep block quadrant n lo hi d)) = passFrom block quadrant n lo hi d hp q B := by
  induction hp with
  | zero =>
    intro q B
    rw [loop_eq]
    rfl
  | succ hp ih =>
    intro q B
    rw [loop_eq]
    conv_lhs => unfold passStep
    unfold passFrom
    dsimp only
    rw [ite_neg (by simp), Nat.add_sub_cancel, insertLoop_eq]
    generalize insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B = r
    obtain ⟨x, q', B'⟩ := r
    cases x with
    | none => exact ih q' B'
    | some v => rfl

/-- The passes only lower the budget. -/
theorem passFrom_le : ∀ (hp : Nat) (_ : hp ≤ 14) (q : Array Nat) (B : Int),
    (passFrom block quadrant n lo hi d hp q B).2 ≤ B := by
  intro hp
  induction hp with
  | zero => exact fun _ q B => Int.le_refl _
  | succ hp ih =>
    intro hhp q B
    obtain ⟨h1, h2⟩ := insFrom_le block quadrant n lo hi d (gaps_pos hp (by omega)) _
      (lo + gaps[hp]!) q B rfl (Nat.le_refl _)
    unfold passFrom
    dsimp only
    split
    · rename_i v hv
      rw [h2 v hv]
      exact h1
    · exact Int.le_trans (ih (by omega) _ _) h1

/-- The Oracle's `simpleSort` on two places or more: the passes from the gap that the search
finds. -/
theorem simpleSort_eq_passFrom (p : Array Nat) (B : Int) (hlt : lo < hi) :
    simpleSort p block quadrant n lo hi d B =
      passFrom block quadrant n lo hi d (gapFrom (hi - lo + 1) 0) p B := by
  rw [simpleSort_eq, shellSort, ite_neg (by omega), ← passLoop_eq,
    show ((hi : Int) - lo + 1).toNat = hi - lo + 1 by omega]
  rfl

/-- The Oracle's `simpleSort` on fewer than two places. -/
theorem simpleSort_small (p : Array Nat) (B : Int) (lo hi : Int) (hs : hi - lo + 1 < 2) :
    simpleSort p block quadrant n lo hi d B = (p, B) := by
  unfold simpleSort
  rw [ite_pos hs]
  rfl

end

end Bzip2.Bridge.Fn.mainSimpleSort
