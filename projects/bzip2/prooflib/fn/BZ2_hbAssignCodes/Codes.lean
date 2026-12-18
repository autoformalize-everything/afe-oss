import fn.BZ2_hbAssignCodes.Spec
import Bzip2.Oracle.Compress.Huffman

/-!
# The C's loops compute the Oracle's codes

Pure facts, no machine code. `outerFold_eq_assignCodes`: run over all `L.size` symbols from any
codes `c` of that size, the folds of `Spec.lean` (the loops of `huffman.c:160-165`) end with the
Oracle's `Bzip2.Oracle.Compress.Huffman.assignCodes L mn mx` when every length is in `[mn, mx]`,
as it is when `sendMTFValues` computes `minLen` and `maxLen` as the least and greatest length
(`compress.c:482-487`). The C writes `code[i]` only for the symbols whose length is in
`[minLen, maxLen]` and the Oracle starts from zeros, so the two agree once every symbol is written:
`outerFold_agree` says that two runs from different codes agree at every written symbol.

`assignCodes_eq_outerFold` unfolds the Oracle's `for` loops into the folds (core Lean has no
`ite_pure_yield`, hence `forIn_eq_foldl_assignStep`). `foldl_min_le_getElem`,
`getElem_le_foldl_max` and `foldl_max_le` are about `minLen` and `maxLen` computed that way.

Not a `module`: it imports the Oracle, whose files are not modules.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Codes

open Bzip2ProofLib.Spec Bzip2.Oracle.Compress.Huffman

theorem outerFold_size (L : Array Nat) (a : Nat) :
    ∀ s n (b : Array Nat × Nat), (outerFold L a n s b).1.size = b.1.size := by
  intro s
  induction s with
  | zero => intro n b; rfl
  | succ s ih => intro n b; rw [outerFold_succ, ih, innerFold_size]

/-- The Oracle's inner `for` loop is `assignStep` folded over the symbols. -/
theorem forIn_eq_foldl_assignStep (L : Array Nat) (n : Nat) (l : List Nat)
    (b : Array Nat × Nat) :
    (forIn l b (fun i (s : Array Nat × Nat) =>
        if (L[i]! == n) = true then pure (ForInStep.yield (s.fst.set! i s.snd, s.snd + 1))
        else pure (ForInStep.yield (s.fst, s.snd))) : Id (Array Nat × Nat)) =
      pure (l.foldl (assignStep L n) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.foldl_cons]
    by_cases h : (L[x]! == n) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), pure_bind,
        show assignStep L n b x = (b.1.set! x b.2, b.2 + 1) from
          ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact ih _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), pure_bind,
        show assignStep L n b x = b from ite_eq_right_of_eq_false _ _ (eq_false h)]
      exact ih _

/-- The Oracle's `assignCodes` is `outerFold` over all the symbols, from zero codes and
`vec = 0`. -/
theorem assignCodes_eq_outerFold (L : Array Nat) (mn mx : Nat) :
    assignCodes L mn mx =
      (outerFold L L.size mn (mx + 1 - mn) (Array.replicate L.size 0, 0)).1 := by
  unfold assignCodes outerFold innerFold
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, forIn_eq_foldl_assignStep,
    List.forIn_pure_yield_eq_foldl]
  rfl

/-- Two runs of the inner loop from codes `c` and `c'` of the same size and the same `vec`: they
end with the same `vec` and sizes, and agree at every symbol they agreed at before and at every
symbol the loop writes (`j ≤ i < j + r` of length `n`). -/
theorem innerFold_agree (L : Array Nat) (n : Nat) :
    ∀ r j (c c' : Array Nat) (v : Nat), c.size = c'.size →
      (innerFold L n j r (c, v)).1.size = (innerFold L n j r (c', v)).1.size ∧
      (innerFold L n j r (c, v)).2 = (innerFold L n j r (c', v)).2 ∧
      ∀ i, ((j ≤ i ∧ i < j + r ∧ L[i]! = n) ∨ c[i]! = c'[i]!) →
        (innerFold L n j r (c, v)).1[i]! = (innerFold L n j r (c', v)).1[i]! := by
  intro r
  induction r with
  | zero =>
    intro j c c' v hcc
    refine ⟨hcc, rfl, fun i hi => ?_⟩
    rcases hi with ⟨_, h, _⟩ | h
    · omega
    · exact h
  | succ r ih =>
    intro j c c' v hcc
    rw [innerFold_succ, innerFold_succ]
    by_cases hj : (L[j]! == n) = true
    · rw [show assignStep L n (c, v) j = (c.set! j v, v + 1) from
          ite_eq_left_of_eq_true _ _ (eq_true hj),
        show assignStep L n (c', v) j = (c'.set! j v, v + 1) from
          ite_eq_left_of_eq_true _ _ (eq_true hj)]
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) (c.set! j v) (c'.set! j v) (v + 1)
        (by simp only [Array.size_set!, hcc])
      refine ⟨h1, h2, fun i hi => h3 i ?_⟩
      by_cases hij : j = i
      · subst hij
        right
        by_cases hjc : j < c.size
        · rw [Array.getElem!_set!_self _ _ _ hjc, Array.getElem!_set!_self _ _ _ (hcc ▸ hjc)]
        · rw [getElem!_neg _ _ (by simp only [Array.size_set!]; exact hjc),
            getElem!_neg _ _ (by simp only [Array.size_set!]; omega)]
      · rcases hi with ⟨hji, hir, hLi⟩ | h
        · left; exact ⟨by omega, by omega, hLi⟩
        · right
          rw [Array.getElem!_set!_ne _ _ _ _ hij, Array.getElem!_set!_ne _ _ _ _ hij, h]
    · rw [show assignStep L n (c, v) j = (c, v) from ite_eq_right_of_eq_false _ _ (eq_false hj),
        show assignStep L n (c', v) j = (c', v) from ite_eq_right_of_eq_false _ _ (eq_false hj)]
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) c c' v hcc
      refine ⟨h1, h2, fun i hi => h3 i ?_⟩
      rcases hi with ⟨hji, hir, hLi⟩ | h
      · by_cases hij : j = i
        · subst hij
          exact absurd (by simp [hLi]) hj
        · left; exact ⟨by omega, by omega, hLi⟩
      · right; exact h

/-- The same for the outer loop over the lengths `n ..< n + s`: the two runs agree at every
symbol below `a` whose length is one of those, and wherever they agreed before. -/
theorem outerFold_agree (L : Array Nat) (a : Nat) :
    ∀ s n (c c' : Array Nat) (v : Nat), c.size = c'.size →
      (outerFold L a n s (c, v)).1.size = (outerFold L a n s (c', v)).1.size ∧
      ∀ i, ((i < a ∧ n ≤ L[i]! ∧ L[i]! < n + s) ∨ c[i]! = c'[i]!) →
        (outerFold L a n s (c, v)).1[i]! = (outerFold L a n s (c', v)).1[i]! := by
  intro s
  induction s with
  | zero =>
    intro n c c' v hcc
    refine ⟨hcc, fun i hi => ?_⟩
    rcases hi with ⟨_, h1, h2⟩ | h
    · omega
    · exact h
  | succ s ih =>
    intro n c c' v hcc
    rw [outerFold_succ, outerFold_succ]
    obtain ⟨i1, i2, i3⟩ := innerFold_agree L n a 0 c c' v hcc
    rw [i2]
    obtain ⟨h1, h3⟩ := ih (n + 1) _ _ ((innerFold L n 0 a (c', v)).2 <<< 1) i1
    refine ⟨h1, fun i hi => h3 i ?_⟩
    rcases hi with ⟨hia, hn1, hn2⟩ | h
    · by_cases hLi : L[i]! = n
      · right; exact i3 i (Or.inl ⟨Nat.zero_le _, by omega, hLi⟩)
      · left; exact ⟨hia, by omega, by omega⟩
    · right; exact i3 i (Or.inr h)

/-- **The C's loops compute the Oracle's codes.** Run over all `L.size` symbols from any codes
`c` of that size, the folds end with `assignCodes L mn mx` when every length is in `[mn, mx]`:
every symbol's code is then written, so the initial contents do not matter. -/
theorem outerFold_eq_assignCodes (L c : Array Nat) (mn mx : Nat) (hc : c.size = L.size)
    (hL : ∀ i < L.size, mn ≤ L[i]! ∧ L[i]! ≤ mx) :
    (outerFold L L.size mn (mx + 1 - mn) (c, 0)).1 = assignCodes L mn mx := by
  rw [assignCodes_eq_outerFold]
  obtain ⟨hsz, hget⟩ := outerFold_agree L L.size (mx + 1 - mn) mn c (Array.replicate L.size 0) 0
    (by simp [hc])
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have hi : i < L.size := by
      rw [outerFold_size] at hi1; simpa [hc] using hi1
    have := hget i (Or.inl ⟨hi, (hL i hi).1, by have := (hL i hi).2; omega⟩)
    rwa [getElem!_pos _ i hi1, getElem!_pos _ i hi2] at this

private theorem list_foldl_min_le (l : List Nat) :
    ∀ b, l.foldl min b ≤ b ∧ ∀ x ∈ l, l.foldl min b ≤ x := by
  induction l with
  | nil => intro b; simp
  | cons y ys ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (min b y)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

private theorem list_le_foldl_max (l : List Nat) :
    ∀ b, b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b := by
  induction l with
  | nil => intro b; simp
  | cons y ys ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b y)
    refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

private theorem list_foldl_max_le (l : List Nat) (m : Nat) (h : ∀ x ∈ l, x ≤ m) :
    ∀ b, b ≤ m → l.foldl max b ≤ m := by
  induction l with
  | nil => intro b hb; simpa using hb
  | cons y ys ih =>
    intro b hb
    simp only [List.foldl_cons]
    exact ih (fun x hx => h x (List.mem_cons_of_mem y hx)) _
      (by have := h y List.mem_cons_self; omega)

private theorem getElem!_mem_toList (L : Array Nat) (i : Nat) (hi : i < L.size) :
    L[i]! ∈ L.toList := by
  rw [getElem!_pos L i hi]
  simp

/-- `minLen` as `sendMTFValues` computes it (`compress.c:482`, `compress.c:486`) is at most every
length. -/
theorem foldl_min_le_getElem (L : Array Nat) (i : Nat) (hi : i < L.size) :
    L.foldl min 32 ≤ L[i]! := by
  rw [← Array.foldl_toList]
  exact (list_foldl_min_le L.toList 32).2 _ (getElem!_mem_toList L i hi)

/-- `maxLen` as `sendMTFValues` computes it (`compress.c:483`, `compress.c:485`) is at least every
length. -/
theorem getElem_le_foldl_max (L : Array Nat) (i : Nat) (hi : i < L.size) :
    L[i]! ≤ L.foldl max 0 := by
  rw [← Array.foldl_toList]
  exact (list_le_foldl_max L.toList 0).2 _ (getElem!_mem_toList L i hi)

/-- ... and at most any bound on the lengths. -/
theorem foldl_max_le (L : Array Nat) (m : Nat) (h : ∀ i < L.size, L[i]! ≤ m) :
    L.foldl max 0 ≤ m := by
  rw [← Array.foldl_toList]
  refine list_foldl_max_le L.toList m (fun x hx => ?_) 0 (Nat.zero_le _)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < L.size := by simpa using hi
  have := h i hi'
  rw [getElem!_pos L i hi'] at this
  simpa using this

end Bzip2ProofLib.Codes
