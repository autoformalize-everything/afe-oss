import Bzip2.Proofs.Compress.Fallback.Arrays

/-!
# The fallback sort's insertion sort

`FallbackSort.simpleSort` is `fallbackSimpleSort` (`blocksort.c:32-59`): it sorts the places
`lo .. hi` of the rotation map by the key `eclass[·]!`, by one pass of insertions with gap 4
(`blocksort.c:42-50`) and then one with gap 1 (`blocksort.c:52-58`). The gap-4 pass only brings
entries near their places; the gap-1 pass sorts, so the proof is that both passes rearrange
the places `lo .. hi` and that the second sorts them.

An insertion (`shift`) takes the entry at `i`, moves the entries `g`, `2 * g`, ... places on
down by `g` while their key is smaller (`shiftLoop`, `blocksort.c:46-47`, `blocksort.c:55-56`),
and puts the entry where the loop stopped (`blocksort.c:48`, `blocksort.c:57`). The oracle's
function is written as one `do` block; the model functions below split its loops, and
`simpleSort_eq` shows with `rfl` that the pieces put together are the oracle's function.

The statement is `simpleSort_spec`: for `hi < p.size`, the result has the size of `p`, is
`p` rearranged (`Array.Perm`), equals `p` outside `lo .. hi`, and is sorted on `lo .. hi`.
`lo = hi` returns at once in C (`blocksort.c:40`); here, and for `lo > hi`, the loops do not run
(`hi - lo` is a truncated difference, as the C `hi - lo > 3` is false for it).
-/

namespace Bzip2.Proofs.Compress.Fallback.Insertion

open Bzip2.Proofs.Compress.Fallback.Arrays
open private simpleSort swap from Bzip2.Oracle.Compress.FallbackSort

/-- The shifting loop of one insertion with gap `g` (`blocksort.c:46-47`, `blocksort.c:55-56`):
from the place `j`, while it is inside `.. hi` and the key `ec` of the entry being inserted is
above that of the entry at `j`, the entry at `j` moves down by `g`. It returns the array and the
place `j` where the loop stopped. -/
def shiftLoop (p eclass : Array Nat) (hi g ec j : Nat) : Array Nat × Nat := Id.run do
  let mut p := p
  let mut j := j
  while j ≤ hi && ec > eclass[p[j]!]! do
    p := p.set! (j - g) p[j]!
    j := j + g
  return (p, j)

/-- One insertion with gap `g` of the entry at `i` (`blocksort.c:44-48`, `blocksort.c:53-57`). -/
def shift (p eclass : Array Nat) (hi g i : Nat) : Array Nat :=
  let tmp := p[i]!
  let ec := eclass[tmp]!
  let r := shiftLoop p eclass hi g ec (i + g)
  r.1.set! (r.2 - g) tmp

/-- The two passes of `fallbackSimpleSort` (`blocksort.c:42-58`), insertion by insertion. -/
def simple (p eclass : Array Nat) (lo hi : Nat) : Array Nat := Id.run do
  let mut p := p
  if hi - lo > 3 then
    for off in [0:hi - lo - 3] do
      p := shift p eclass hi 4 (hi - 4 - off)
  for off in [0:hi - lo] do
    p := shift p eclass hi 1 (hi - 1 - off)
  return p

/-- The oracle's `simpleSort` is the two passes of `simple`. -/
theorem simpleSort_eq (p eclass : Array Nat) (lo hi : Nat) :
    simpleSort p eclass lo hi = simple p eclass lo hi := by
  unfold simpleSort simple shift shiftLoop
  rfl

/-- Moving a duplicated entry along: if `q` with the entry at `a` replaced by `t` is `p`
rearranged, so is `q` with `a` overwritten by the entry at `b` and `b` by `t`. -/
theorem hole_perm {p : Array Nat} (q : Array Nat) (a b t : Nat) (ha : a < q.size)
    (hb : b < q.size) (hab : a ≠ b) (h : (q.set! a t).Perm p) :
    ((q.set! a q[b]!).set! b t).Perm p := by
  have e : (q.set! a q[b]!).set! b t = swap (q.set! a t) a b := by
    unfold swap
    apply ext!
    · simp
    · intro k
      simp only [getElem!_set!, Array.size_set!]
      by_cases h1 : b = k <;> by_cases h2 : a = k
      · exact absurd (h1.trans h2.symm) (Ne.symm hab)
      · subst h1; simp [ha, hb]
      · subst h2; simp [ha, hab, hb]
      · simp [h1, h2]
  rw [e]
  exact (swap_perm _ a b (by simpa using ha) (by simpa using hb)).trans h

/-- What the loop of one insertion does (`blocksort.c:46-47`, `blocksort.c:55-56`), for the entry
`tmp = p[i]` and its key `ec`, from `j = i + g`: it ends at a place `r.2` in `i + g .. hi + g`
(it moves entries only inside `i .. hi`); with `tmp` put at `r.2 - g` the array is `p` rearranged,
and it is `p` outside `i .. hi` and from `r.2` on. It stops where the entry is outside
`.. hi` or has a key not below `ec`. For `g = 1` the entries from `i + 1` to `r.2 - 1` have
moved down by one place, and their keys are below `ec`. -/
theorem shiftLoop_spec (p eclass : Array Nat) (hi g ec i tmp : Nat) (hg : 0 < g)
    (hih : i ≤ hi) (hhi : hi < p.size) (htmp : p[i]! = tmp) :
    let r := shiftLoop p eclass hi g ec (i + g)
    r.1.size = p.size ∧ i + g ≤ r.2 ∧ r.2 - g ≤ hi ∧ (r.1.set! (r.2 - g) tmp).Perm p ∧
      (∀ x, (x < i ∨ hi < x) → r.1[x]! = p[x]!) ∧ (∀ x, r.2 ≤ x → r.1[x]! = p[x]!) ∧
      (hi < r.2 ∨ ec ≤ eclass[r.1[r.2]!]!) ∧
      (g = 1 → ∀ x, i ≤ x → x + 1 < r.2 → r.1[x]! = p[x + 1]! ∧ eclass[p[x + 1]!]! < ec) := by
  unfold shiftLoop
  simp only [Id.run]
  refine while_step (fun s => decide (s.2 ≤ hi) && decide (ec > eclass[s.1[s.2]!]!))
    (fun s => (s.1.set! (s.2 - g) s.1[s.2]!, s.2 + g))
    (fun s => s.1.size = p.size ∧ i + g ≤ s.2 ∧ s.2 - g ≤ hi ∧ (s.1.set! (s.2 - g) tmp).Perm p ∧
      (∀ x, (x < i ∨ hi < x) → s.1[x]! = p[x]!) ∧ (∀ x, s.2 ≤ x → s.1[x]! = p[x]!) ∧
      (g = 1 → ∀ x, i ≤ x → x + 1 < s.2 → s.1[x]! = p[x + 1]! ∧ eclass[p[x + 1]!]! < ec))
    (fun s => hi + 1 - s.2)
    (fun s => s.1.size = p.size ∧ i + g ≤ s.2 ∧ s.2 - g ≤ hi ∧ (s.1.set! (s.2 - g) tmp).Perm p ∧
      (∀ x, (x < i ∨ hi < x) → s.1[x]! = p[x]!) ∧ (∀ x, s.2 ≤ x → s.1[x]! = p[x]!) ∧
      (hi < s.2 ∨ ec ≤ eclass[s.1[s.2]!]!) ∧
      (g = 1 → ∀ x, i ≤ x → x + 1 < s.2 → s.1[x]! = p[x + 1]! ∧ eclass[p[x + 1]!]! < ec))
    ?_ ?_ (p, i + g) ?_
  · rintro ⟨q, j⟩ ⟨hq, hj1, hj2, hperm, hframe, hrest, hreg⟩ hc
    dsimp only at hq hj1 hj2 hperm hframe hrest hreg ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hjhi, hlt⟩ := hc
    have hjq : q[j]! = p[j]! := hrest j le_rfl
    refine ⟨⟨?_, by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
    · simp [hq]
    · have e : j + g - g = j := by omega
      rw [e]
      exact hole_perm q (j - g) j tmp (by omega) (by omega) (by omega) hperm
    · intro x hx
      have := hframe x hx
      rw [getElem!_set!]
      split_ifs with h
      · omega
      · exact this
    · intro x hx
      have := hrest x (by omega)
      rw [getElem!_set!]
      split_ifs with h
      · omega
      · exact this
    · intro hg1 x hx1 hx2
      subst hg1
      rw [getElem!_set!]
      by_cases hx : x + 1 < j
      · have := hreg rfl x hx1 hx
        refine ⟨?_, this.2⟩
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
        exact this.1
      · have hxj : x = j - 1 := by omega
        subst hxj
        refine ⟨?_, ?_⟩
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by simp; omega), hjq,
            Nat.sub_add_cancel (by omega)]
        · rw [Nat.sub_add_cancel (by omega)]
          rw [hjq] at hlt
          omega
  · rintro ⟨q, j⟩ ⟨hq, hj1, hj2, hperm, hframe, hrest, hreg⟩ hc
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hc
    refine ⟨hq, hj1, hj2, hperm, hframe, hrest, ?_, hreg⟩
    rcases hc with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  · refine ⟨rfl, le_refl _, by omega, ?_, fun x hx => rfl, fun x hx => rfl, ?_⟩
    · rw [Nat.add_sub_cancel, ← htmp, set!_getElem! p i (by omega)]
    · intro _ x hx1 hx2
      omega

/-- One insertion keeps the size, rearranges the array, and changes only places in `i .. hi`. -/
theorem shift_spec (p eclass : Array Nat) (hi g i : Nat) (hg : 0 < g) (hih : i ≤ hi)
    (hhi : hi < p.size) :
    (shift p eclass hi g i).size = p.size ∧ (shift p eclass hi g i).Perm p ∧
      ∀ x, (x < i ∨ hi < x) → (shift p eclass hi g i)[x]! = p[x]! := by
  obtain ⟨hs, hj1, hj2, hperm, hframe, -⟩ := shiftLoop_spec p eclass hi g (eclass[p[i]!]!) i
    p[i]! hg hih hhi rfl
  unfold shift
  refine ⟨by simp [hs], hperm, ?_⟩
  intro x hx
  rw [getElem!_set!]
  rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
  exact hframe x hx

/-- The value of an entry of the array after the loop of an insertion, below `r.2 - 1`, at it and
above it. -/
theorem ite_a {z j : Nat} (u v w : Nat) (h : z = j - 1) :
    (if z = j - 1 then u else if z + 1 < j then v else w) = u := by simp [h]

/-- The value of an entry below the place the entry is inserted at. -/
theorem ite_b {z j : Nat} (u v w : Nat) (h : z + 1 < j) :
    (if z = j - 1 then u else if z + 1 < j then v else w) = v := by
  have : z ≠ j - 1 := by omega
  simp [this, h]

/-- The value of an entry above the place the entry is inserted at. -/
theorem ite_c {z j : Nat} (u v w : Nat) (hj : 1 ≤ j) (h : j ≤ z) :
    (if z = j - 1 then u else if z + 1 < j then v else w) = w := by
  have h1 : z ≠ j - 1 := by omega
  have h2 : ¬ z + 1 < j := by omega
  simp [h1, h2]

/-- An insertion with gap 1 into places `i + 1 .. hi` that are sorted gives places `i .. hi` that
are sorted. -/
theorem shift_one_sorted (p eclass : Array Nat) (hi i : Nat) (hih : i < hi)
    (hhi : hi < p.size) (hs : SortedOn eclass p (i + 1) hi) :
    SortedOn eclass (shift p eclass hi 1 i) i hi := by
  obtain ⟨hsz, hj1, hj2, hperm, hframe, hrest, hexit, hreg⟩ :=
    shiftLoop_spec p eclass hi 1 (eclass[p[i]!]!) i p[i]! Nat.one_pos (Nat.le_of_lt hih) hhi rfl
  have hreg := hreg rfl
  unfold shift
  dsimp only
  generalize shiftLoop p eclass hi 1 (eclass[p[i]!]!) (i + 1) = r at *
  obtain ⟨q, j⟩ := r
  dsimp only at *
  intro x y hx hxy hy
  have hval : ∀ z, i ≤ z → z ≤ hi →
      (q.set! (j - 1) p[i]!)[z]! =
        if z = j - 1 then p[i]! else if z + 1 < j then p[z + 1]! else p[z]! := by
    intro z hz1 hz2
    rw [getElem!_set!]
    by_cases h1 : z = j - 1
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by simp [hsz]; omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_true h1]
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
        Bzip2.Proofs.Huffman.Loops.ite_of_false h1]
      by_cases h2 : z + 1 < j
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h2]
        exact (hreg z hz1 h2).1
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h2]
        exact hrest z (by omega)
  rw [hval x hx (by omega), hval y (by omega) hy]
  have hsx : j ≤ hi → eclass[p[i]!]! ≤ eclass[p[j]!]! := by
    intro hjhi
    rcases hexit with h | h
    · omega
    · rwa [hrest j le_rfl] at h
  have hK : ∀ a b, i + 1 ≤ a → a ≤ b → b ≤ hi → eclass[p[a]!]! ≤ eclass[p[b]!]! :=
    fun a b h1 h2 h3 => hs a b h1 h2 h3
  have ea := fun {u v w z : Nat} (h : z = j - 1) => ite_a (j := j) u v w h
  have eb := fun {u v w z : Nat} (h : z + 1 < j) => ite_b (j := j) u v w h
  have ec := fun {u v w z : Nat} (h : j ≤ z) => ite_c (j := j) u v w (by omega) h
  rcases Nat.lt_trichotomy x (j - 1) with hxl | hxe | hxg
  · have hxb : x + 1 < j := by omega
    rw [eb hxb]
    rcases Nat.lt_trichotomy y (j - 1) with hyl | hye | hyg
    · rw [eb (by omega)]
      exact hK _ _ (by omega) (by omega) (by omega)
    · rw [ea hye]
      exact Nat.le_of_lt (hreg x hx hxb).2
    · rw [ec (by omega)]
      exact hK _ _ (by omega) (by omega) hy
  · rw [ea hxe]
    rcases Nat.lt_or_ge (j - 1) y with hyg | hyle
    · rw [ec (by omega)]
      calc eclass[p[i]!]! ≤ eclass[p[j]!]! := hsx (by omega)
        _ ≤ eclass[p[y]!]! := hK _ _ (by omega) (by omega) hy
    · rw [ea (by omega)]
  · have hxc : j ≤ x := by omega
    rw [ec hxc, ec (by omega)]
    exact hK _ _ (by omega) hxy hy

/-- The two passes of `simple` rearrange `p` inside `lo .. hi` and sort those places. -/
theorem simple_spec (p eclass : Array Nat) (lo hi : Nat) (hhi : hi < p.size) :
    (simple p eclass lo hi).size = p.size ∧ (simple p eclass lo hi).Perm p ∧
      (∀ x, (x < lo ∨ hi < x) → (simple p eclass lo hi)[x]! = p[x]!) ∧
      SortedOn eclass (simple p eclass lo hi) lo hi := by
  -- the loop of gap 1, from any array that is `p` rearranged inside `lo .. hi`
  have loop1 : ∀ q : Array Nat, q.size = p.size → q.Perm p →
      (∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) →
      (let r := Id.run (forIn [0:hi - lo] q fun off __s =>
          pure (ForInStep.yield (shift __s eclass hi 1 (hi - 1 - off))))
       r.size = p.size ∧ r.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r[x]! = p[x]!) ∧
        SortedOn eclass r lo hi) := by
    intro q hq hperm hframe
    have key := forIn_range_inv
      (fun off __s => pure (ForInStep.yield (shift __s eclass hi 1 (hi - 1 - off))))
      (fun off s => s.size = p.size ∧ s.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → s[x]! = p[x]!) ∧
        (lo ≤ hi → off ≤ hi - lo → SortedOn eclass s (hi - off) hi)) (hi - lo)
      (by
        rintro i s hi' ⟨hs, hsp, hsf, hss⟩
        have hshift := shift_spec s eclass hi 1 (hi - 1 - i) Nat.one_pos (by omega) (by omega)
        refine ⟨shift s eclass hi 1 (hi - 1 - i), rfl, hshift.1.trans hs,
          hshift.2.1.trans hsp, ?_, ?_⟩
        · intro x hx
          rw [hshift.2.2 x (by omega)]
          exact hsf x hx
        · intro hlh _
          have := shift_one_sorted s eclass hi (hi - 1 - i) (by omega) (by omega)
            (by have := hss hlh (by omega); rwa [show hi - 1 - i + 1 = hi - i by omega])
          rwa [show hi - (i + 1) = hi - 1 - i by omega])
      q ⟨hq, hperm, hframe, fun _ _ x y hx hxy hy => by
        have : x = hi := by omega
        have : y = hi := by omega
        subst_vars; exact le_refl _⟩
    obtain ⟨h1, h2, h3, h4⟩ := key
    refine ⟨h1, h2, h3, ?_⟩
    intro x y hx hxy hy
    by_cases hlh : lo ≤ hi
    · have := h4 hlh le_rfl
      rw [show hi - (hi - lo) = lo by omega] at this
      exact this x y hx hxy hy
    · omega
  -- the loop of gap 4
  have loop4 : ∀ q : Array Nat, q.size = p.size → q.Perm p →
      (∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) →
      (let r := Id.run (forIn [0:hi - lo - 3] q fun off __s =>
          pure (ForInStep.yield (shift __s eclass hi 4 (hi - 4 - off))))
       r.size = p.size ∧ r.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r[x]! = p[x]!)) := by
    intro q hq hperm hframe
    exact forIn_range_inv
      (fun off __s => pure (ForInStep.yield (shift __s eclass hi 4 (hi - 4 - off))))
      (fun _ s => s.size = p.size ∧ s.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → s[x]! = p[x]!))
      (hi - lo - 3)
      (by
        rintro i s hi' ⟨hs, hsp, hsf⟩
        have hshift := shift_spec s eclass hi 4 (hi - 4 - i) (by omega) (by omega) (by omega)
        refine ⟨shift s eclass hi 4 (hi - 4 - i), rfl, hshift.1.trans hs,
          hshift.2.1.trans hsp, ?_⟩
        intro x hx
        rw [hshift.2.2 x (by omega)]
        exact hsf x hx)
      q ⟨hq, hperm, hframe⟩
  have e : simple p eclass lo hi = if hi - lo > 3 then
      Id.run (forIn [0:hi - lo] (Id.run (forIn [0:hi - lo - 3] p fun off __s =>
          pure (ForInStep.yield (shift __s eclass hi 4 (hi - 4 - off))))) fun off __s =>
        pure (ForInStep.yield (shift __s eclass hi 1 (hi - 1 - off))))
      else Id.run (forIn [0:hi - lo] p fun off __s =>
        pure (ForInStep.yield (shift __s eclass hi 1 (hi - 1 - off)))) := by
    unfold simple
    rfl
  rw [e]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := loop4 p rfl (Array.Perm.refl p) (fun _ _ => rfl)
    exact loop1 _ h1 h2 h3
  · exact loop1 p rfl (Array.Perm.refl p) (fun _ _ => rfl)

/-- `FallbackSort.simpleSort` rearranges `p` inside `lo .. hi`, sorts those places by the key
`eclass[·]!`, and changes nothing else. -/
theorem simpleSort_spec (p eclass : Array Nat) (lo hi : Nat) (hhi : hi < p.size) :
    (simpleSort p eclass lo hi).size = p.size ∧ (simpleSort p eclass lo hi).Perm p ∧
      (∀ x, (x < lo ∨ hi < x) → (simpleSort p eclass lo hi)[x]! = p[x]!) ∧
      SortedOn eclass (simpleSort p eclass lo hi) lo hi := by
  rw [simpleSort_eq]
  exact simple_spec p eclass lo hi hhi

end Bzip2.Proofs.Compress.Fallback.Insertion
