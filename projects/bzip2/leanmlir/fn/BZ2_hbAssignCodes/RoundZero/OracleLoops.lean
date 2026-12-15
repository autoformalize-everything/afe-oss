import BZ2_hbAssignCodes.RoundZero.Folds

/-!
# The loops compute `assignCodes`

Copied from PR #62 (`bridge/Bzip2/Bridge/Proofs/HbAssignCodes.lean`: `inner_sim`, `outer_sim`,
`innerFold_congr`, `outerFold_congr`, `outerFold_eq_assignCodes`) and `Bzip2.Proofs.Huffman.Codes`
(`assignLoop`, `assignCodes_eq_loop`), with the changes the older toolchain needs. Nothing here
is about C or Lean-MLIR: it relates two pure functions, the loops and the Oracle's `assignCodes`.
-/

namespace Bzip2LeanMLIR

open Bzip2.Oracle.Compress.Huffman (assignCodes)

theorem ite_of_true {α : Type} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := if_pos h

theorem ite_of_false {α : Type} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := if_neg h

theorem getElem!_set! (xs : Array Nat) (i j x : Nat) :
    (xs.set! i x)[j]! = if i = j ∧ j < xs.size then x else xs[j]! := by
  by_cases h : i = j
  · subst h
    by_cases hi : i < xs.size
    · simp [Array.set!, hi]
    · simp [Array.set!, hi]
  · simp only [h, false_and, if_false, Array.set!, getElem!_def,
      Array.getElem?_setIfInBounds_ne h]

theorem ite_pure_yield' {β : Type} {c : Prop} [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- This toolchain's `do` notation keeps the loop state in an `MProd`; a fold over it is the
fold over pairs with the same step. -/
theorem foldl_mprod {σ : Type} (g : Array Nat × Nat → σ → Array Nat × Nat)
    (F : MProd (Array Nat) Nat → σ → MProd (Array Nat) Nat)
    (hF : ∀ b a, (F b a).fst = (g (b.fst, b.snd) a).1 ∧ (F b a).snd = (g (b.fst, b.snd) a).2) :
    ∀ (l : List σ) (x : MProd (Array Nat) Nat),
      (l.foldl F x).fst = (l.foldl g (x.fst, x.snd)).1 ∧
        (l.foldl F x).snd = (l.foldl g (x.fst, x.snd)).2 := by
  intro l
  induction l with
  | nil => intro x; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro x
    simp only [List.foldl_cons]
    have h := ih (F x a)
    rw [(hF x a).1, (hF x a).2] at h
    exact h

/-- The loops of `assignCodes` (`Bzip2.Proofs.Huffman.Codes.assignLoop`). -/
def assignLoop (length : Array Nat) (minLen maxLen : Nat) : Array Nat × Nat :=
  (List.range' minLen (maxLen + 1 - minLen)).foldl (fun b n =>
    let r := (List.range' 0 length.size).foldl (assignStep length n) b
    (r.1, r.2 <<< 1)) (Array.replicate length.size 0, 0)

theorem assignCodes_eq_loop (length : Array Nat) (minLen maxLen : Nat) :
    assignCodes length minLen maxLen = (assignLoop length minLen maxLen).1 := by
  unfold assignCodes
  simp only [Id.run, Std.Range.forIn_eq_forIn_range', Std.Range.size, ite_pure_yield',
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  unfold assignLoop
  refine (foldl_mprod _ _ (fun b n => ?_) _ _).1
  dsimp only
  refine ⟨(foldl_mprod (assignStep length n) _ (fun b' a' => ?_) _ _).1,
    congrArg (· <<< 1) (foldl_mprod (assignStep length n) _ (fun b' a' => ?_) _ _).2⟩
  all_goals
    unfold assignStep
    by_cases h : (length[a']! == n) = true <;> simp [h]

/-- Two runs of the inner loop from the same `vec` and any codes: the same `vec`, the same code
for each symbol the loop writes, and the starting code for each other symbol. -/
theorem inner_sim (L : Array Nat) (n a : Nat) :
    ∀ r j (c c' : Array Nat) (v : Nat), a ≤ c.size → a ≤ c'.size →
      (innerFold L n j r (c, v)).2 = (innerFold L n j r (c', v)).2 ∧
      ∀ i < a, if j ≤ i ∧ i < j + r ∧ L[i]! = n then
          (innerFold L n j r (c, v)).1[i]! = (innerFold L n j r (c', v)).1[i]!
        else (innerFold L n j r (c, v)).1[i]! = c[i]! ∧
          (innerFold L n j r (c', v)).1[i]! = c'[i]! := by
  intro r
  induction r with
  | zero =>
    intro j c c' v _ _
    refine ⟨rfl, fun i _ => ?_⟩
    rw [ite_of_false (by omega)]
    simp [innerFold]
  | succ r ih =>
    intro j c c' v hc hc'
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    by_cases hj : L[j]! = n
    · have hs : ∀ c : Array Nat, assignStep L n (c, v) j = (c.set! j v, v + 1) := by
        intro c; simp [assignStep, hj]
      rw [hs c, hs c']
      obtain ⟨hv, hi⟩ := ih (j + 1) (c.set! j v) (c'.set! j v) (v + 1)
        (by simpa using hc) (by simpa using hc')
      refine ⟨hv, fun i hia => ?_⟩
      have := hi i hia
      by_cases hij : i = j
      · subst hij
        rw [ite_of_true ⟨le_refl _, by omega, hj⟩]
        rw [ite_of_false (by omega)] at this
        rw [this.1, this.2]
        rw [getElem!_set!, getElem!_set!, ite_of_true ⟨rfl, by omega⟩, ite_of_true ⟨rfl, by omega⟩]
      · split at this
        · rw [ite_of_true (by omega)]; exact this
        · rw [ite_of_false (by omega)]
          rwa [getElem!_set!, getElem!_set!, ite_of_false (fun h => hij h.1.symm),
            ite_of_false (fun h => hij h.1.symm)] at this
    · have hs : ∀ c : Array Nat, assignStep L n (c, v) j = (c, v) := by
        intro c; simp [assignStep, hj]
      rw [hs c, hs c']
      obtain ⟨hv, hi⟩ := ih (j + 1) c c' v hc hc'
      refine ⟨hv, fun i hia => ?_⟩
      have := hi i hia
      by_cases hij : i = j
      · subst hij
        rw [ite_of_false (by omega)]
        rw [ite_of_false (by omega)] at this
        exact this
      · split at this
        · rw [ite_of_true (by omega)]; exact this
        · rw [ite_of_false (by omega)]; exact this

/-- Two runs of the outer loop from the same `vec`: the same `vec`, the same code for each
symbol whose length is among the lengths processed, the starting code for the others. -/
theorem outer_sim (L : Array Nat) (a : Nat) :
    ∀ s n (c c' : Array Nat) (v : Nat), a ≤ c.size → a ≤ c'.size →
      (outerFold L a n s (c, v)).2 = (outerFold L a n s (c', v)).2 ∧
      ∀ i < a, if n ≤ L[i]! ∧ L[i]! < n + s then
          (outerFold L a n s (c, v)).1[i]! = (outerFold L a n s (c', v)).1[i]!
        else (outerFold L a n s (c, v)).1[i]! = c[i]! ∧
          (outerFold L a n s (c', v)).1[i]! = c'[i]! := by
  intro s
  induction s with
  | zero =>
    intro n c c' v _ _
    refine ⟨rfl, fun i _ => ?_⟩
    simp [outerFold]
  | succ s ih =>
    intro n c c' v hc hc'
    obtain ⟨hv0, hi0⟩ := inner_sim L n a a 0 c c' v hc hc'
    have hs := fun (c : Array Nat) (v : Nat) => (innerFold L n 0 a (c, v)).1.size
    have size_inner : ∀ (c : Array Nat) v, (innerFold L n 0 a (c, v)).1.size = c.size := by
      intro c v
      clear ih hi0 hv0 hs
      suffices ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size from this _ _ _
      intro r
      induction r with
      | zero => intro j b; rfl
      | succ r ih =>
        intro j b
        simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
        rw [ih]; unfold assignStep; split <;> simp
    simp only [outerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [hv0]
    obtain ⟨hv, hi⟩ := ih (n + 1) (innerFold L n 0 a (c, v)).1 (innerFold L n 0 a (c', v)).1
      ((innerFold L n 0 a (c', v)).2 <<< 1) (by rw [size_inner]; exact hc)
      (by rw [size_inner]; exact hc')
    refine ⟨hv, fun i hia => ?_⟩
    have h1 := hi i hia
    have h0 := hi0 i hia
    by_cases hli : L[i]! = n
    · rw [ite_of_true (by omega)]
      rw [ite_of_false (by omega)] at h1
      rw [ite_of_true ⟨by omega, by omega, hli⟩] at h0
      rw [h1.1, h1.2, h0]
    · split at h1
      · rw [ite_of_true (by omega)]; exact h1
      · rw [ite_of_false (by omega)] at h0
        rw [ite_of_false (by omega), h1.1, h1.2, h0.1, h0.2]
        exact ⟨rfl, rfl⟩

/-- The inner loop reads `L` only below `j + r`. -/
theorem innerFold_congr (L L' : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (∀ i, j ≤ i → i < j + r → L[i]! = L'[i]!) →
      innerFold L n j r b = innerFold L' n j r b := by
  intro r
  induction r with
  | zero => intro j b _; rfl
  | succ r ih =>
    intro j b h
    simp only [innerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [show assignStep L n b j = assignStep L' n b j by
      unfold assignStep; rw [h j le_rfl (by omega)]]
    exact ih _ _ (fun i h1 h2 => h i (by omega) (by omega))

theorem outerFold_congr (L L' : Array Nat) (a : Nat) (hL : ∀ i < a, L[i]! = L'[i]!) :
    ∀ s n (b : Array Nat × Nat), outerFold L a n s b = outerFold L' a n s b := by
  intro s
  induction s with
  | zero => intro n b; rfl
  | succ s ih =>
    intro n b
    simp only [outerFold, List.range'_succ, List.foldl_cons] at ih ⊢
    rw [innerFold_congr L L' n a 0 b (fun i _ h2 => hL i (by omega))]
    exact ih _ _

/-- **The codes are the oracle's.** When every one of the `a` symbols has a length in
`[mn, mx]`, the outer loop run on the C's code region (any starting contents, of size at least
`a`) and the C's length region gives each symbol the code `Oracle.Compress.Huffman.assignCodes`
gives it from the first `a` lengths. -/
theorem outerFold_eq_assignCodes (L c : Array Nat) (a mn mx : Nat) (hc : a ≤ c.size)
    (haL : a ≤ L.size) (hrange : ∀ i < a, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    ∀ i < a, (outerFold L a mn (mx + 1 - mn) (c, 0)).1[i]! =
      (assignCodes (L.extract 0 a) mn mx)[i]! := by
  intro i hi
  have hsz : (L.extract 0 a).size = a := by simp; omega
  have hcongr : ∀ i < a, L[i]! = (L.extract 0 a)[i]! := by
    intro i hi; simp [hi, show i < L.size by omega]
  rw [assignCodes_eq_loop]
  have : assignLoop (L.extract 0 a) mn mx =
      outerFold (L.extract 0 a) a mn (mx + 1 - mn) (Array.replicate a 0, 0) := by
    unfold assignLoop outerFold innerFold
    rw [hsz]
  rw [this, ← outerFold_congr L (L.extract 0 a) a hcongr]
  have := (outer_sim L a (mx + 1 - mn) mn c (Array.replicate a 0) 0 hc (by simp)).2 i hi
  rw [ite_of_true (by have := hrange i hi; omega)] at this
  exact this


end Bzip2LeanMLIR
