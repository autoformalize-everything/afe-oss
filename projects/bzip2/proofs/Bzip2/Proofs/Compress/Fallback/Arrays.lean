import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.FallbackSort
import Bzip2.Proofs.Bwt.Loops
import Bzip2.Proofs.Huffman.Loops

/-!
# The fallback sort's arrays: swaps, sortedness and loops

Facts about the arrays the oracle's copy of `fallbackSort` (`FallbackSort.sort`) works on, which
the proofs of its parts (`Bzip2.Proofs.Compress.Fallback.*`) share. The sort's order lives in an
`Array Nat` that is read with `a[i]!` and written with `set!`, and its comparison key is
`eclass[v]!`, so the specifications here are about those reads and writes:

* `swap_perm`, `getElem!_swap`: the oracle's `swap` (the C `fswap`, `blocksort.c:63-64`) is
  `Array.swap`, which rearranges an array.
* `SortedOn eclass p a b`: the entries `p[a] .. p[b]` have non-decreasing keys `eclass[·]!`.
* `while_step`, `forIn_range_inv`: the two kinds of loop the oracle uses (`while` and `for`
  over a range), by an invariant.

There is no C code to cite for the loop rules.
-/

namespace Bzip2.Proofs.Compress.Fallback.Arrays

open private swap from Bzip2.Oracle.Compress.FallbackSort

/-- Arrays of naturals with the same size and the same entries (`a[k]!` for every `k`) are
equal. -/
theorem ext! {a b : Array Nat} (hs : a.size = b.size) (h : ∀ k : Nat, a[k]! = b[k]!) :
    a = b := by
  apply Array.ext hs
  intro k h1 h2
  have := h k
  rwa [getElem!_pos a k h1, getElem!_pos b k h2] at this

/-- An entry after `set!`. -/
theorem getElem!_set! (a : Array Nat) (i n v : Nat) :
    (a.set! i v)[n]! = if i = n ∧ i < a.size then v else a[n]! :=
  Bzip2.Proofs.Huffman.Loops.getElem!_set! a i n v

/-- Writing back the entry that is there changes nothing. -/
theorem set!_getElem! (a : Array Nat) (i : Nat) (h : i < a.size) : a.set! i a[i]! = a := by
  rw [getElem!_pos a i h, Array.set!_eq_setIfInBounds]
  simp [Array.setIfInBounds, h]

/-- The oracle's `swap` is `Array.swap`. -/
theorem swap_eq (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    swap a i j = a.swap i j hi hj := by
  unfold swap
  apply ext!
  · simp
  · intro k
    simp only [getElem!_set!, Array.size_set!]
    by_cases hk : k < a.size
    · rw [getElem!_pos (a.swap i j hi hj) k (by simpa using hk), Array.getElem_swap]
      rw [getElem!_pos a i hi, getElem!_pos a j hj, getElem!_pos a k hk]
      by_cases h1 : j = k <;> by_cases h2 : i = k
      · simp_all
      · simp_all
      · simp_all
      · have h1' : ¬ k = j := fun h => h1 h.symm
        have h2' : ¬ k = i := fun h => h2 h.symm
        simp [h1, h2, h1', h2']
    · rw [getElem!_neg (a.swap i j hi hj) k (by simpa using hk), getElem!_neg a k hk]
      by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp_all

/-- A swap keeps the size. -/
theorem size_swap (a : Array Nat) (i j : Nat) : (swap a i j).size = a.size := by
  unfold swap; simp

/-- A swap of two places rearranges the array. -/
theorem swap_perm (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swap a i j).Perm a := by
  rw [swap_eq a i j hi hj]
  exact Array.swap_perm hi hj

/-- An entry after a swap. -/
theorem getElem!_swap (a : Array Nat) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (swap a i j)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  unfold swap
  simp only [getElem!_set!, Array.size_set!]
  by_cases h1 : k = j <;> by_cases h2 : k = i
  · subst h1; subst h2; simp [hj]
  · subst h1; simp [hj, h2]
  · subst h2; simp [hi, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- `p` is sorted by the key `eclass[·]!` on the places `a .. b`: the keys of its entries do not
decrease. -/
def SortedOn (eclass p : Array Nat) (a b : Nat) : Prop :=
  ∀ x y, a ≤ x → x ≤ y → y ≤ b → eclass[p[x]!]! ≤ eclass[p[y]!]!

/-- A `while` loop `if c then yield (g s) else done s` in `Id`: an invariant `I` that each
iteration carries forward while a measure `μ` decreases gives the property `Q` that leaving the
loop establishes. -/
theorem while_step {β : Type} (c : β → Bool) (g : β → β) (I : β → Prop) (μ : β → Nat)
    (Q : β → Prop) (hyield : ∀ s, I s → c s = true → I (g s) ∧ μ (g s) < μ s)
    (hdone : ∀ s, I s → c s = false → Q s) (s : β) (hs : I s) :
    Q (forIn (m := Id) Lean.Loop.mk s fun _ s =>
      if c s = true then pure (ForInStep.yield (g s)) else pure (ForInStep.done s)) := by
  refine Bzip2.Proofs.Bwt.Loops.while_inv _ I μ Q ?_ s hs
  intro s hs
  by_cases hc : c s = true
  · simp only [hc]
    exact hyield s hs hc
  · have hc' : c s = false := by simpa using hc
    simp only [hc]
    exact hdone s hs hc'

/-- A `for` loop over `[0:b]` in `Id`: an invariant `I` that each iteration carries from `i` to
`i + 1` holds at the end. -/
theorem forIn_range_inv {β : Type} (f : Nat → β → Id (ForInStep β)) (I : Nat → β → Prop)
    (b : Nat) (step : ∀ i s, i < b → I i s → ∃ s', f i s = .yield s' ∧ I (i + 1) s') :
    ∀ s, I 0 s → I b (forIn (m := Id) [0:b] s f) := by
  intro s hs
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := Bzip2.Proofs.Bwt.Loops.forIn_range'_inv f I 0 b
    (fun i s _ hi hI => step i s (by omega) hI) s hs
  simpa [Std.Legacy.Range.size] using this

end Bzip2.Proofs.Compress.Fallback.Arrays
