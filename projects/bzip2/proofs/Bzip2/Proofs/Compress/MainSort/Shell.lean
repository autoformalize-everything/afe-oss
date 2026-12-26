import Bzip2.Proofs.Compress.Fallback.Insertion
import Bzip2.Proofs.Compress.MainSort.Gt
import Bzip2.Proofs.Compress.MainSort.ShellModel

/-!
# The main sort's Shell sort sorts a small bucket

`simpleSort_spec` proves `Basic.SimpleSortSpec`: `mainSimpleSort` (`blocksort.c:484-555`, the
oracle's `simpleSort`, cut into its loops in `ShellModel`) on the places `lo .. hi` of a rotation
map of at most 900000 places, whose entries agree on their first `d ≤ 15` bytes, rearranges
those places only, never raises the budget, and leaves them in order unless the budget ends
negative.

* `gt_facts`: the comparison `mainGtU` of two entries of the places is right and only lowers the
  budget (`Gt.gt_sound`). `Fits` says the entries of the places are starts of rotations with the
  same first `d` bytes; every write keeps it, as it writes an entry of the places.
* `gapSearch_spec`: for 2 to 900000 places the search for the first gap (`blocksort.c:500-501`)
  stops inside the 14 gaps of `incs` (`blocksort.c:479-482`), and not at the first, so the passes
  end with the gap 1.
* `ShiftInv`, `shiftLoop_spec`, `insert_spec`: one insertion (`blocksort.c:510-522`). Its loop
  (`blocksort.c:514-520`) keeps a free place `j`: the array with the entry `v` being inserted put
  at `j` is the array before, rearranged (`Fallback.Insertion.hole_perm`). For the gap 1 the
  entries above `j` are the ones that were one place below, none of them below `v`, and the loop
  stops at `lo` or where the entry below `j` is not above `v`; so putting `v` at `j`
  (`blocksort.c:521`) adds the place `i` to the places `lo .. i - 1` in order.
* `insertLoop_spec`, `passLoop_spec`, `shellSort_spec`: a pass (`blocksort.c:507-553`) inserts
  the entries in turn and stops early if the budget is negative after a group of three
  insertions (`blocksort.c:552`); the loop over the gaps
  (`blocksort.c:504-554`) ends after the pass with the gap 1, which sorts. Fewer than two places
  are left alone (`blocksort.c:497-498`).

The passes with a gap above 1 are proved only to rearrange the places: the last pass sorts
whatever they did.
-/

namespace Bzip2.Proofs.Compress.MainSort.Shell

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.ShellModel
open Bzip2.Proofs.Bwt.Prefixes (pre)
open Bzip2.Proofs.Compress.Fallback.Arrays (getElem!_set! set!_getElem!)
open Bzip2.Proofs.Compress.Fallback.Insertion (hole_perm)
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false forIn_loop_rel)
open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-! ### The comparison and the gaps -/

/-- What the comparison `gt` needs to be right: a block of 10000 bytes or more, its working copy
and quadrant values as the sort keeps them, and a depth up to 15. -/
structure Ctx (w block : ByteArray) (quadrant : Array Nat) (d : Nat) : Prop where
  /-- the block is large -/
  big : 10000 ≤ w.size
  /-- the working copy of the block -/
  ext : Ext w block
  /-- the quadrant values -/
  quad : QuadOk w quadrant
  /-- the depth -/
  depth : d ≤ 15

/-- The entries of `q` at the places `lo .. hi` are starts of rotations whose first `d` bytes are
`P`. -/
def Fits (w : ByteArray) (q : Array Nat) (lo hi d : Nat) (P : List Nat) : Prop :=
  ∀ r, lo ≤ r → r ≤ hi → q[r]! < w.size ∧ pre w d q[r]! = P

variable {w block : ByteArray} {quadrant : Array Nat} {d : Nat}

/-- `gt` on two entries that fit: right, and it only lowers the budget (`Gt.gt_sound`). -/
theorem gt_facts (hC : Ctx w block quadrant d) {x y : Nat} {P : List Nat} (hx : x < w.size)
    (hy : y < w.size) (hpx : pre w d x = P) (hpy : pre w d y = P) (budget : Int) :
    ((gt block quadrant w.size (x + d) (y + d) budget).1 = true → rot w y ≤ rot w x) ∧
      ((gt block quadrant w.size (x + d) (y + d) budget).1 = false → rot w x ≤ rot w y) ∧
      (gt block quadrant w.size (x + d) (y + d) budget).2 ≤ budget :=
  Gt.gt_sound w block quadrant x y d budget hC.big hC.ext hC.quad hx hy hC.depth
    (hpx.trans hpy.symm)

/-- The first gap is 1. -/
theorem gaps_zero : gaps[0]! = 1 := rfl

/-- The last gap is above the size of any block. -/
theorem gaps_last : gaps[13]! = 2391484 := rfl

/-- Every gap is at least 1. -/
theorem gaps_pos : ∀ k, k < 14 → 1 ≤ gaps[k]! := by decide

/-- For two places or more, up to 900000, the search for the first gap that is not below their
number stops at a gap other than the first and the last (`blocksort.c:500-501`). -/
theorem gapSearch_spec {size : Nat} (h2 : 2 ≤ size) (hle : size ≤ 900000) :
    1 ≤ gapSearch size ∧ gapSearch size ≤ 13 := by
  unfold gapSearch
  refine forIn_loop_rel (fun hp => hp ≤ 13) (fun _ hp => 1 ≤ hp ∧ hp ≤ 13) (fun hp => 13 - hp) _
    ?_ ?_ 0 (by omega)
  · intro hp v hhp hf
    by_cases hlt : gaps[hp]! < size
    · rw [ite_of_true hlt] at hf
      cases hf
    · rw [ite_of_false hlt] at hf
      cases hf
      refine ⟨?_, hhp⟩
      rcases Nat.eq_zero_or_pos hp with h0 | h0
      · subst h0
        rw [gaps_zero] at hlt
        omega
      · exact h0
  · intro hp v hhp hf
    by_cases hlt : gaps[hp]! < size
    · rw [ite_of_true hlt] at hf
      cases hf
      have : hp ≠ 13 := fun e => by subst e; rw [gaps_last] at hlt; omega
      exact ⟨by omega, by omega, fun _ h => h⟩
    · rw [ite_of_false hlt] at hf
      cases hf

/-! ### One insertion -/

/-- Writing an entry that fits keeps the places fitting. -/
theorem Fits.set {q : Array Nat} {lo hi : Nat} {P : List Nat} (h : Fits w q lo hi d P) (j v : Nat)
    (hv : v < w.size ∧ pre w d v = P) : Fits w (q.set! j v) lo hi d P := by
  intro r h1 h2
  rw [getElem!_set!]
  split_ifs
  · exact hv
  · exact h r h1 h2

/-- What the loop of an insertion keeps, for the entry `q0[i]!` with the gap `h`, in a state
`(q, budget, j)`: the place `j` is free (with the entry put there the array is `q0` rearranged),
the places below `j` and outside `lo .. i` are as in `q0`, the places fit, the budget is at most
`b0`, and for the gap 1 the places above `j` hold the entries one place below in `q0`, which are
not below the entry. -/
structure ShiftInv (w : ByteArray) (q0 : Array Nat) (lo hi h i d : Nat) (P : List Nat)
    (b0 : Int) (s : ShiftState) : Prop where
  /-- the size -/
  size : s.1.size = q0.size
  /-- the free place is inside `lo .. i` -/
  jlo : lo ≤ s.2.2
  /-- the free place is inside `lo .. i` -/
  ji : s.2.2 ≤ i
  /-- with the entry at the free place, `q0` rearranged -/
  perm : (s.1.set! s.2.2 q0[i]!).Perm q0
  /-- the places outside `lo .. i` -/
  frame : ∀ x, (x < lo ∨ i < x) → s.1[x]! = q0[x]!
  /-- the places below the free one -/
  below : ∀ x, x < s.2.2 → s.1[x]! = q0[x]!
  /-- the places fit -/
  fits : Fits w s.1 lo hi d P
  /-- the budget only goes down -/
  budget : s.2.1 ≤ b0
  /-- for the gap 1, the places above the free one -/
  shifted : h = 1 → ∀ x, s.2.2 < x → x ≤ i →
    s.1[x]! = q0[x - 1]! ∧ rot w q0[i]! ≤ rot w q0[x - 1]!

/-- A step of the loop of an insertion that moves the entry at `j - h` up to `j` keeps
`ShiftInv`, if that entry is not below the one inserted. -/
theorem ShiftInv.step {q0 q : Array Nat} {lo hi h i : Nat} {P : List Nat} {b0 b b' : Int}
    {j : Nat} (hI : ShiftInv w q0 lo hi h i d P b0 (q, b, j)) (hh : 1 ≤ h) (hj : lo + h ≤ j)
    (hhi : hi < q0.size) (hi2 : i ≤ hi) (hb : b' ≤ b)
    (hgt : h = 1 → rot w q0[i]! ≤ rot w q0[j - h]!) :
    ShiftInv w q0 lo hi h i d P b0 (q.set! j q[j - h]!, b', j - h) := by
  have e1 := hI.size
  have e2 := hI.ji
  dsimp only at e1 e2
  have hxq : q[j - h]! = q0[j - h]! := hI.below (j - h) (show j - h < j by omega)
  refine ⟨by simp [e1], show lo ≤ j - h by omega, show j - h ≤ i by omega, ?_, fun x hx => ?_,
    fun x hx => ?_, ?_, Int.le_trans hb hI.budget, fun h1 x hx1 hx2 => ?_⟩
  · exact hole_perm q j (j - h) q0[i]! (by omega) (by omega) (by omega) hI.perm
  · rw [getElem!_set!, ite_of_false (by omega)]
    exact hI.frame x hx
  · dsimp only at hx
    rw [getElem!_set!, ite_of_false (by omega)]
    exact hI.below x (show x < j by omega)
  · exact hI.fits.set j q[j - h]! (hI.fits (j - h) (by omega) (by omega))
  · subst h1
    dsimp only at hx1 hx2 ⊢
    rw [getElem!_set!]
    by_cases hxj : x = j
    · subst hxj
      rw [ite_of_true ⟨rfl, by omega⟩, hxq]
      exact ⟨rfl, hgt rfl⟩
    · rw [ite_of_false (fun h' => hxj h'.1.symm)]
      exact hI.shifted rfl x (show j < x by omega) hx2

/-- The loop of an insertion of the entry at `i` with the gap `h` (`blocksort.c:514-520`) ends in
a state of `ShiftInv`, where for the gap 1 the entry below the free place, if there is one in
`lo .. i`, is not above the entry inserted. -/
theorem shiftLoop_spec (hC : Ctx w block quadrant d) {q0 : Array Nat} {lo hi h i : Nat}
    {P : List Nat} (hh : 1 ≤ h) (hi1 : lo + h ≤ i) (hi2 : i ≤ hi) (hhi : hi < q0.size)
    (hfit : Fits w q0 lo hi d P) (b0 : Int) :
    let r := shiftLoop block quadrant w.size lo h d q0[i]! (q0, b0, i)
    ShiftInv w q0 lo hi h i d P b0 r ∧
      (h = 1 → lo < r.2.2 → rot w q0[r.2.2 - 1]! ≤ rot w q0[i]!) := by
  have hv := hfit i (by omega) hi2
  unfold shiftLoop
  refine forIn_loop_rel (fun s => ShiftInv w q0 lo hi h i d P b0 s ∧ lo + h ≤ s.2.2)
    (fun _ s => ShiftInv w q0 lo hi h i d P b0 s ∧
      (h = 1 → lo < s.2.2 → rot w q0[s.2.2 - 1]! ≤ rot w q0[i]!))
    (fun s => s.2.2) _ ?_ ?_ (q0, b0, i) ⟨⟨rfl, by dsimp only; omega, le_rfl, ?_, fun _ _ => rfl,
      fun _ _ => rfl, hfit, Int.le_refl b0, fun _ x h1 h2 => by dsimp only at h1; omega⟩, hi1⟩
  · -- the loop ends
    rintro ⟨q, b, j⟩ v ⟨hI, hj⟩ hf
    dsimp only at hj
    have e1 := hI.size
    have e2 := hI.ji
    dsimp only at e1 e2
    have hjq : j < q.size := by omega
    have hx : q[j - h]! < w.size ∧ pre w d q[j - h]! = P := hI.fits (j - h) (by omega) (by omega)
    have hxq : q[j - h]! = q0[j - h]! := hI.below (j - h) (show j - h < j by omega)
    obtain ⟨gt1, gt2, gt3⟩ := gt_facts hC hx.1 hv.1 hx.2 hv.2 b
    unfold shiftStep at hf
    dsimp only at hf
    by_cases hg : (gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1 = true
    · have hg' : ¬ ((!(gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1) = true) := by
        simp [hg]
      rw [ite_of_false hg'] at hf
      by_cases hs : j - h ≤ lo + h - 1
      · rw [ite_of_true hs] at hf
        cases hf
        exact ⟨hI.step hh hj hhi hi2 gt3 fun h1 => hxq ▸ gt1 hg, fun h1 hlo => by
          dsimp only at hlo; omega⟩
      · rw [ite_of_false hs] at hf
        cases hf
    · have hg' : (!(gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1) = true := by
        simpa using hg
      rw [ite_of_true hg'] at hf
      cases hf
      refine ⟨{ hI with budget := Int.le_trans gt3 hI.budget }, fun h1 hlo => ?_⟩
      subst h1
      have hf' : (gt block quadrant w.size (q[j - 1]! + d) (q0[i]! + d) b).1 = false := by
        simpa using hg
      have := gt2 hf'
      rw [hxq] at this
      exact this
  · rintro ⟨q, b, j⟩ v ⟨hI, hj⟩ hf
    dsimp only at hj
    have e1 := hI.size
    have e2 := hI.ji
    dsimp only at e1 e2
    have hx : q[j - h]! < w.size ∧ pre w d q[j - h]! = P := hI.fits (j - h) (by omega) (by omega)
    have hxq : q[j - h]! = q0[j - h]! := hI.below (j - h) (show j - h < j by omega)
    obtain ⟨gt1, -, gt3⟩ := gt_facts hC hx.1 hv.1 hx.2 hv.2 b
    unfold shiftStep at hf
    dsimp only at hf
    by_cases hg : (gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1 = true
    · have hg' : ¬ ((!(gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1) = true) := by
        simp [hg]
      rw [ite_of_false hg'] at hf
      by_cases hs : j - h ≤ lo + h - 1
      · rw [ite_of_true hs] at hf
        cases hf
      · rw [ite_of_false hs] at hf
        cases hf
        exact ⟨⟨hI.step hh hj hhi hi2 gt3 fun h1 => hxq ▸ gt1 hg, by dsimp only; omega⟩,
          by dsimp only; omega, fun _ h => h⟩
    · have hg' : (!(gt block quadrant w.size (q[j - h]! + d) (q0[i]! + d) b).1) = true := by
        simpa using hg
      rw [ite_of_true hg'] at hf
      cases hf
  · rw [set!_getElem! q0 i (by omega)]

/-- What every insertion keeps of the rotation map `q`, against the map `p` the sort started from:
the size, a rearrangement of `p` that changed only the places `lo .. hi`, which fit. -/
structure Good (w : ByteArray) (p q : Array Nat) (lo hi d : Nat) (P : List Nat) : Prop where
  /-- the size -/
  size : q.size = p.size
  /-- a rearrangement -/
  perm : q.Perm p
  /-- only the places `lo .. hi` changed -/
  frame : ∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!
  /-- the places fit -/
  fits : Fits w q lo hi d P

/-- One insertion (`blocksort.c:510-522`) of the entry at `i` with the gap `h`: the result is the
array rearranged, changed only at places in `lo .. i`, still fitting, with no more budget; for
the gap 1 it adds the place `i` to the places `lo .. i - 1` in order. -/
theorem insert_spec (hC : Ctx w block quadrant d) {q : Array Nat} {lo hi h i : Nat}
    {P : List Nat} (hh : 1 ≤ h) (hi1 : lo + h ≤ i) (hi2 : i ≤ hi) (hhi : hi < q.size)
    (hfit : Fits w q lo hi d P) (b : Int) :
    let r := shiftLoop block quadrant w.size lo h d q[i]! (q, b, i)
    (r.1.set! r.2.2 q[i]!).size = q.size ∧ (r.1.set! r.2.2 q[i]!).Perm q ∧
      (∀ x, (x < lo ∨ i < x) → (r.1.set! r.2.2 q[i]!)[x]! = q[x]!) ∧
      Fits w (r.1.set! r.2.2 q[i]!) lo hi d P ∧ r.2.1 ≤ b ∧
      (h = 1 → SortedIn w q lo i → SortedIn w (r.1.set! r.2.2 q[i]!) lo (i + 1)) := by
  intro r
  obtain ⟨hI, hstop⟩ : ShiftInv w q lo hi h i d P b r ∧
      (h = 1 → lo < r.2.2 → rot w q[r.2.2 - 1]! ≤ rot w q[i]!) :=
    shiftLoop_spec hC hh hi1 hi2 hhi hfit b
  clear_value r
  have hv := hfit i (by omega) hi2
  have e1 := hI.size
  have e2 := hI.jlo
  have e3 := hI.ji
  refine ⟨by simp [e1], hI.perm, fun x hx => ?_, hI.fits.set _ _ hv, hI.budget, fun h1 hs => ?_⟩
  · rw [getElem!_set!, ite_of_false (by omega)]
    exact hI.frame x hx
  · subst h1
    have va : ∀ x, x < r.2.2 → (r.1.set! r.2.2 q[i]!)[x]! = q[x]! := fun x hx => by
      rw [getElem!_set!, ite_of_false (by omega)]
      exact hI.below x hx
    have vb : (r.1.set! r.2.2 q[i]!)[r.2.2]! = q[i]! := by
      rw [getElem!_set!, ite_of_true ⟨rfl, by omega⟩]
    have vc : ∀ x, r.2.2 < x → x ≤ i →
        (r.1.set! r.2.2 q[i]!)[x]! = q[x - 1]! ∧ rot w q[i]! ≤ rot w q[x - 1]! := fun x h1 h2 => by
      rw [getElem!_set!, ite_of_false (by omega)]
      exact hI.shifted rfl x h1 h2
    intro x y hx hxy hy
    by_cases hyj : y < r.2.2
    · rw [va x (by omega), va y hyj]
      exact hs x y hx hxy (by omega)
    by_cases hxj : x < r.2.2
    · rw [va x hxj]
      by_cases hyj' : y = r.2.2
      · rw [hyj', vb]
        exact le_trans (hs x (r.2.2 - 1) hx (by omega) (by omega)) (hstop rfl (by omega))
      · rw [(vc y (by omega) (by omega)).1]
        exact hs x (y - 1) hx (by omega) (by omega)
    by_cases hxj' : x = r.2.2
    · rw [hxj', vb]
      by_cases hyj' : y = r.2.2
      · rw [hyj', vb]
      · exact (vc y (by omega) (by omega)).1 ▸ (vc y (by omega) (by omega)).2
    · rw [(vc x (by omega) (by omega)).1, (vc y (by omega) (by omega)).1]
      exact hs (x - 1) (y - 1) (by omega) (by omega) (by omega)

/-- A loop over the places `a .. b - 1` that may end early: if every iteration keeps `I` or ends
with `Q`, the loop ends in a state of `I` for `b` (if `a ≤ b`) or of `Q` for some place. -/
theorem forIn_range_from_exit {β : Type} (f : Nat → β → Id (ForInStep β))
    (I : Nat → β → Prop) (Q : Nat → β → Prop) (a b : Nat)
    (step : ∀ i s, a ≤ i → i < b → I i s →
      (∃ s', f i s = .yield s' ∧ I (i + 1) s') ∨ (∃ s', f i s = .done s' ∧ Q i s')) :
    ∀ s, I a s → I (a + (b - a)) (forIn (m := Id) [a:b] s f) ∨
      ∃ i, a ≤ i ∧ i < b ∧ Q i (forIn (m := Id) [a:b] s f) := by
  intro s hs
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have := Gt.forIn_range'_exit f I Q a (b - a) (fun i s h1 h2 hI => step i s h1 (by omega) hI) s hs
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one] at this ⊢
  rcases this with h | ⟨i, h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, h1, by omega, h3⟩

/-- The pass with the gap `h` (`blocksort.c:507-553`): it ends with the array `Good` and no more
budget, and, for the gap 1, the places `lo .. hi` in order; or it ends early, after a group of
three insertions, with the budget negative. -/
theorem insertLoop_spec (hC : Ctx w block quadrant d) {p : Array Nat} {lo hi h : Nat}
    {P : List Nat} (hh : 1 ≤ h) (hhi : hi < p.size) (hfit : Fits w p lo hi d P) (budget : Int) :
    let r := insertLoop block quadrant w.size lo hi h d p budget
    (r.1 = none ∧ Good w p r.2.1 lo hi d P ∧ r.2.2 ≤ budget ∧
      (h = 1 → lo ≤ hi → SortedIn w r.2.1 lo (hi + 1))) ∨
    (∃ q b, r.1 = some (q, b) ∧ Good w p q lo hi d P ∧ b ≤ budget ∧ b < 0) := by
  intro r
  have key := forIn_range_from_exit (insertStep block quadrant w.size lo h d)
    (fun i s => s.1 = none ∧ Good w p s.2.1 lo hi d P ∧ s.2.2 ≤ budget ∧
      (h = 1 → SortedIn w s.2.1 lo i))
    (fun _ s => ∃ q b, s.1 = some (q, b) ∧ Good w p q lo hi d P ∧ b ≤ budget ∧ b < 0)
    (lo + h) (hi + 1) ?_ (none, p, budget)
    ⟨rfl, ⟨rfl, Array.Perm.refl _, fun _ _ => rfl, hfit⟩, Int.le_refl _, fun _ x y hx hxy hy => by
      obtain rfl : x = y := by omega
      exact le_rfl⟩
  · rcases key with ⟨h1, h2, h3, h4⟩ | ⟨_, _, _, hQ⟩
    · refine Or.inl ⟨h1, h2, h3, fun e hlo => ?_⟩
      have := h4 e
      rwa [show lo + h + (hi + 1 - (lo + h)) = hi + 1 by omega] at this
    · exact Or.inr hQ
  · rintro i ⟨x, q, b⟩ hi1 hi2 ⟨hx, hG, hb, hs⟩
    dsimp only at hx hG hb hs
    subst hx
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := insert_spec hC (q := q) hh hi1 (by omega)
      (by have := hG.size; omega) hG.fits b
    have hG' : Good w p ((shiftLoop block quadrant w.size lo h d q[i]! (q, b, i)).1.set!
        (shiftLoop block quadrant w.size lo h d q[i]! (q, b, i)).2.2 q[i]!) lo hi d P :=
      ⟨s1.trans hG.size, s2.trans hG.perm, fun x hx => by
        rw [s3 x (by omega)]
        exact hG.frame x hx, s4⟩
    unfold insertStep
    dsimp only
    by_cases hexit : ((i - (lo + h)) % 3 == 2 &&
        decide ((shiftLoop block quadrant w.size lo h d q[i]! (q, b, i)).2.1 < 0)) = true
    · rw [ite_of_true hexit]
      rw [Bool.and_eq_true, decide_eq_true_eq] at hexit
      exact Or.inr ⟨_, rfl, _, _, rfl, hG', Int.le_trans s5 hb, hexit.2⟩
    · rw [ite_of_false hexit]
      exact Or.inl ⟨_, rfl, rfl, hG', Int.le_trans s5 hb, fun e => s6 e (hs e)⟩

/-- `Good` passes on: a map that is `Good` against one that is `Good` against `p`. -/
theorem Good.trans {p q q' : Array Nat} {lo hi : Nat} {P : List Nat}
    (h : Good w p q lo hi d P) (h' : Good w q q' lo hi d P) : Good w p q' lo hi d P :=
  ⟨h'.size.trans h.size, h'.perm.trans h.perm, fun x hx => (h'.frame x hx).trans (h.frame x hx),
    h'.fits⟩

/-! ### The passes -/

/-- The loop over the gaps (`blocksort.c:504-554`), from `hp0` gaps left: it ends with the array
`Good`, no more budget and the places `lo .. hi` in order, after the pass with the gap 1; or it
ends early with the budget negative. -/
theorem passLoop_spec (hC : Ctx w block quadrant d) {p : Array Nat} {lo hi : Nat}
    {P : List Nat} (hlohi : lo ≤ hi) (hhi : hi < p.size) (hfit : Fits w p lo hi d P)
    (budget : Int) {hp0 : Nat} (h1 : 1 ≤ hp0) (h2 : hp0 ≤ 14) :
    let r := forIn (m := Id) Lean.Loop.mk ((none, p, budget, hp0) : PassState)
      (passStep block quadrant w.size lo hi d)
    (r.1 = none ∧ Good w p r.2.1 lo hi d P ∧ r.2.2.1 ≤ budget ∧ SortedIn w r.2.1 lo (hi + 1)) ∨
    (∃ q b, r.1 = some (q, b) ∧ Good w p q lo hi d P ∧ b ≤ budget ∧ b < 0) := by
  refine forIn_loop_rel (fun s : PassState => s.1 = none ∧ Good w p s.2.1 lo hi d P ∧
      s.2.2.1 ≤ budget ∧ s.2.2.2 ≤ 14 ∧ (s.2.2.2 = 0 → SortedIn w s.2.1 lo (hi + 1)))
    (fun _ (r : PassState) => (r.1 = none ∧ Good w p r.2.1 lo hi d P ∧ r.2.2.1 ≤ budget ∧
      SortedIn w r.2.1 lo (hi + 1)) ∨
      (∃ q b, r.1 = some (q, b) ∧ Good w p q lo hi d P ∧ b ≤ budget ∧ b < 0))
    (fun s : PassState => s.2.2.2) _ ?_ ?_ _ ⟨rfl, ⟨rfl, Array.Perm.refl _, fun _ _ => rfl, hfit⟩,
      Int.le_refl _, h2, fun e => by dsimp only at e; omega⟩
  · rintro ⟨x, q, b, hp⟩ v ⟨hx, hG, hb, hp14, hs⟩ hf
    dsimp only at hx hG hb hp14 hs
    subst hx
    unfold passStep at hf
    dsimp only at hf
    by_cases h0 : hp = 0
    · subst h0
      cases hf
      exact Or.inl ⟨rfl, hG, hb, hs rfl⟩
    · rw [ite_of_false (by simpa using h0)] at hf
      have hgap := gaps_pos (hp - 1) (by omega)
      rcases insertLoop_spec hC (p := q) (h := gaps[hp - 1]!) hgap
          (by have := hG.size; omega) hG.fits b with
        ⟨hr1, _, _, _⟩ | ⟨q', b', hr1, hG', hb', hneg⟩
      · rw [hr1] at hf
        cases hf
      · rw [hr1] at hf
        cases hf
        exact Or.inr ⟨q', b', rfl, hG.trans hG', Int.le_trans hb' hb, hneg⟩
  · rintro ⟨x, q, b, hp⟩ v ⟨hx, hG, hb, hp14, hs⟩ hf
    dsimp only at hx hG hb hp14 hs
    subst hx
    unfold passStep at hf
    dsimp only at hf
    by_cases h0 : hp = 0
    · subst h0
      cases hf
    · rw [ite_of_false (by simpa using h0)] at hf
      have hgap := gaps_pos (hp - 1) (by omega)
      rcases insertLoop_spec hC (p := q) (h := gaps[hp - 1]!) hgap
          (by have := hG.size; omega) hG.fits b with
        ⟨hr1, hG', hb', hs'⟩ | ⟨q', b', hr1, _, _, _⟩
      · rw [hr1] at hf
        cases hf
        refine ⟨⟨rfl, hG.trans hG', Int.le_trans hb' hb, show hp - 1 ≤ 14 by omega, fun e => ?_⟩,
          by dsimp only; omega, fun _ h => h⟩
        have e1 : hp = 1 := by dsimp only at e; omega
        subst e1
        exact hs' gaps_zero hlohi
      · rw [hr1] at hf
        cases hf

/-- The Shell sort of the places `lo .. hi` from the depth `d` (`blocksort.c:484-555`), on a
rotation map of at most 900000 places: the result is the map rearranged inside `lo .. hi`, the
budget only goes down, and if it is not negative the places `lo .. hi` are in order. -/
theorem shellSort_spec (hC : Ctx w block quadrant d) {p : Array Nat} {lo hi : Nat}
    {P : List Nat} (hlohi : lo ≤ hi) (hhi : hi < p.size) (hsz : p.size ≤ 900000)
    (hfit : Fits w p lo hi d P) (budget : Int) :
    let r := shellSort p block quadrant w.size lo hi d budget
    r.1.size = p.size ∧ r.1.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r.1[x]! = p[x]!) ∧
      r.2 ≤ budget ∧ (0 ≤ r.2 → SortedIn w r.1 lo (hi + 1)) := by
  unfold shellSort
  by_cases hsmall : (hi : Int) - lo + 1 < 2
  · rw [ite_of_true hsmall]
    refine ⟨rfl, Array.Perm.refl _, fun _ _ => rfl, Int.le_refl _, fun _ x y hx hxy hy => ?_⟩
    obtain rfl : x = y := by omega
    exact le_rfl
  · rw [ite_of_false hsmall]
    obtain ⟨g1, g2⟩ := gapSearch_spec (size := ((hi : Int) - lo + 1).toNat) (by omega) (by omega)
    rcases passLoop_spec hC hlohi hhi hfit budget g1 (by omega) with
      ⟨hr1, hG, hb, hs⟩ | ⟨q, b, hr1, hG, hb, hneg⟩
    · dsimp only
      rw [hr1]
      exact ⟨hG.size, hG.perm, hG.frame, hb, fun _ => hs⟩
    · dsimp only
      rw [hr1]
      dsimp only [Break.runK]
      exact ⟨hG.size, hG.perm, hG.frame, hb, fun h => absurd h (by omega)⟩

/-- `mainSimpleSort` (`blocksort.c:484-555`) does what `Basic.SimpleSortSpec` says. -/
theorem simpleSort_spec : SimpleSortSpec := by
  intro w block quadrant p lo hi d budget hw hext hq hd hlohi hhi hsz hagree
  rw [simpleSort_eq]
  exact shellSort_spec ⟨hw, hext, hq, hd⟩ hlohi hhi hsz
    (fun r h1 h2 => ⟨hagree.1 r h1 (by omega), hagree.2 r lo h1 (by omega) le_rfl (by omega)⟩)
    budget

end Bzip2.Proofs.Compress.MainSort.Shell
