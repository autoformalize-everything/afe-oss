import Mathlib.Data.Nat.Find

/-!
# Invariants of `for` and `while` loops in `Id`

The oracle writes its loops in `do` notation: `for i in [a:b] do` over a range and `while`
(a `Lean.Loop`). These are the two invariant rules the BWT proofs use: a property that each
iteration carries forward holds at the end of a `for` loop (`forIn_range'_inv`), and a property
that each iteration carries forward while a measure decreases gives the property the exit
establishes at the end of a `while` loop (`while_inv`). The latter rests on the unfolding
equation `Lean.Loop.forIn_eq_of_monadTail`.

There is no C code here to cite.
-/

namespace Bzip2.Proofs.Bwt.Loops

/-- A property `I i` of the state of a `for` loop over `j .. j + m - 1` that each iteration
carries from `i` to `i + 1` without leaving the loop holds at its end. -/
theorem forIn_range'_inv {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop)
    (j m : Nat)
    (step : ∀ i s, j ≤ i → i < j + m → I i s → ∃ s', f i s = .yield s' ∧ I (i + 1) s') :
    ∀ s, I j s → I (j + m) (forIn (List.range' j m) s f : Id β) := by
  induction m generalizing j with
  | zero => intro s hs; exact hs
  | succ m ih =>
    intro s hs
    obtain ⟨s', hf, hs'⟩ := step j s (Nat.le_refl j) (by omega) hs
    rw [List.range'_succ, List.forIn_cons, hf]
    have h := ih (j + 1) (fun i s hi hi' his => step i s (by omega) (by omega) his) s' hs'
    rw [show j + 1 + m = j + (m + 1) by omega] at h
    exact h

/-- A `while` loop: if every iteration from a state with the invariant `I` either goes on to a
state with `I` and a smaller measure `μ`, or leaves with a state satisfying `Q`, then the loop
started in a state with `I` ends in a state satisfying `Q`. -/
theorem while_inv {β : Type} (f : Unit → β → Id (ForInStep β)) (I : β → Prop) (μ : β → Nat)
    (Q : β → Prop)
    (step : ∀ s, I s → match (f () s).run with
      | .yield s' => I s' ∧ μ s' < μ s
      | .done s' => Q s') :
    ∀ s, I s → Q (forIn (m := Id) Lean.Loop.mk s f).run := by
  intro s hs
  induction h : μ s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    have hstep := step s hs
    have he : (forIn (m := Id) Lean.Loop.mk s f) = Lean.Loop.forIn Lean.Loop.mk s f := rfl
    rw [he, Lean.Loop.forIn_eq_of_monadTail]
    revert hstep
    generalize f () s = r
    cases r with
    | done s' => intro hQ; exact hQ
    | yield s' =>
      rintro ⟨hI, hμ⟩
      exact ih (μ s') (by omega) s' hI rfl

end Bzip2.Proofs.Bwt.Loops
