import Bzip2.Proofs.Compress.Fallback.Partition
import Mathlib.Tactic.Linarith

/-!
# The fallback sort's quicksort

`fallbackQSort3` (`blocksort.c:92-180`) sorts the places `lo .. hi` of the rotation map by the key
`eclass[·]` of their entries, with a stack of the ranges still to sort in place of recursion. It
takes the last range off the stack (`blocksort.c:113`); a range of at most 10 places goes to
`fallbackSimpleSort` (`blocksort.c:114-117`). Otherwise it takes the key `med` of the entry at
`lo`, at the middle or at `hi`, as a generator says (`blocksort.c:126-130`), partitions the range
three ways around `med` (`blocksort.c:132-160`, `Bzip2.Proofs.Compress.Fallback.Partition`) and,
unless every key is `med` (`blocksort.c:164`), puts the entries with the key `med` between the
smaller and the larger ones with two block swaps (`blocksort.c:166-167`). It pushes the ranges of
the smaller and of the larger entries, the longer one first (`blocksort.c:169-178`).

This module proves that the oracle's `quickSort`, which is the same with an `Array` as the stack
and leaves out the empty ranges that C pushes, leaves the places `lo .. hi` sorted by the key
and rearranges only them (`quickSort_spec`).

* `body` is one iteration of the oracle's loop, with the partition and the block swaps as
  functions of their own (`Partition.partition`, `Partition.swapBlock`); `quick_eq` shows with
  `rfl` that the oracle's `quickSort` is the loop of `body`.
* `Inv` is the invariant of the loop. With `S` the ranges on the stack, the array is the starting
  one rearranged inside `lo .. hi` and nowhere else, the ranges of `S` are inside `lo .. hi` and
  `Apart`, and the entries of two places that are not in one range of `S` are in order. `inv_step`
  is the reasoning every kind of iteration shares: a range is taken off, its entries are
  rearranged, and they are in order but for the places of the ranges that replace it.
* `weight`, the sum of the squares of the sizes of the ranges on the stack, goes down with every
  iteration (`body_spec`): the ranges that replace the one taken off are smaller and
  disjoint from one another, and leave out the places of the entries with the key `med`.

The generator `r` (`blocksort.c:126`) and the size of the stack (`blocksort.c:89`, checked at
`blocksort.c:111`) play no part: whichever of its three places the generator picks, `med` is
the key of an entry of the range (`pivotKey_mem`), and the loop ends, with no range left, by the
measure alone.
-/

namespace Bzip2.Proofs.Compress.Fallback.Quick

open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Compress.Fallback.Insertion (simpleSort_spec)
open Bzip2.Proofs.Compress.Fallback.Partition
open private simpleSort quickSort swap from Bzip2.Oracle.Compress.FallbackSort

/-- The entries of an array and of a rearrangement of it that agrees with it outside `lo .. hi`
are, inside `lo .. hi`, entries of one another. -/
theorem sameIn_of_perm_frame (p q : Array Nat) (lo hi : Nat) (hhi : hi < p.size)
    (hperm : q.Perm p) (hframe : ∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) :
    SameIn p q lo hi := by
  have hsz : q.size = p.size := hperm.size_eq
  have hd : ∀ (p q : Array Nat), hi < p.size → q.Perm p → (∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) →
      Within p q lo hi := by
    intro p q hhi hperm hframe x hx1 hx2
    have hsz : q.size = p.size := hperm.size_eq
    have hlo : lo ≤ hi + 1 := by omega
    have hdec : ∀ l : List Nat,
        l = l.take lo ++ ((l.drop lo).take (hi + 1 - lo) ++ l.drop (hi + 1)) := by
      intro l
      have h1 := List.take_append_drop lo l
      have h2 := List.take_append_drop (hi + 1 - lo) (l.drop lo)
      rw [List.drop_drop, show lo + (hi + 1 - lo) = hi + 1 by omega] at h2
      rw [h2, h1]
    have hpre : q.toList.take lo = p.toList.take lo := by
      apply List.ext_getElem
      · simp [hsz]
      · intro i h1 h2
        simp only [List.length_take, Array.length_toList] at h1
        simp only [List.getElem_take, Array.getElem_toList]
        have := hframe i (Or.inl (by omega))
        rwa [getElem!_pos q i (by omega), getElem!_pos p i (by omega)] at this
    have hsuf : q.toList.drop (hi + 1) = p.toList.drop (hi + 1) := by
      apply List.ext_getElem
      · simp [hsz]
      · intro i h1 h2
        simp only [List.length_drop, Array.length_toList] at h1
        simp only [List.getElem_drop, Array.getElem_toList]
        have := hframe (hi + 1 + i) (Or.inr (by omega))
        rwa [getElem!_pos q (hi + 1 + i) (by omega), getElem!_pos p (hi + 1 + i) (by omega)]
          at this
    have key : ((q.toList.drop lo).take (hi + 1 - lo)).Perm
        ((p.toList.drop lo).take (hi + 1 - lo)) := by
      have h : (q.toList.take lo ++ ((q.toList.drop lo).take (hi + 1 - lo) ++
          q.toList.drop (hi + 1))).Perm (p.toList.take lo ++
          ((p.toList.drop lo).take (hi + 1 - lo) ++ p.toList.drop (hi + 1))) := by
        rw [← hdec p.toList, ← hdec q.toList]
        exact hperm.toList
      rw [hpre, hsuf] at h
      exact (List.perm_append_right_iff _).1 ((List.perm_append_left_iff _).1 h)
    have hmem : q[x]! ∈ (q.toList.drop lo).take (hi + 1 - lo) := by
      rw [getElem!_pos q x (by omega), List.mem_iff_getElem]
      refine ⟨x - lo, ?_, ?_⟩
      · simp only [List.length_take, List.length_drop, Array.length_toList]
        omega
      · simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
        congr 1
        omega
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.1 (key.mem_iff.1 hmem)
    simp only [List.length_take, List.length_drop, Array.length_toList] at hj
    refine ⟨lo + j, by omega, by omega, ?_⟩
    rw [getElem!_pos p (lo + j) (by omega), ← hjx]
    simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
  exact ⟨hd p q hhi hperm hframe, hd q p (by omega) hperm.symm fun x hx => (hframe x hx).symm⟩

/-- A rearrangement of the places `lo .. hi` is one of any range that holds them, if the places
outside `lo .. hi` are as they were. -/
theorem sameIn_widen {p q : Array Nat} {lo hi lo' hi' : Nat} (h : SameIn p q lo hi)
    (hframe : ∀ x, (x < lo ∨ hi < x) → q[x]! = p[x]!) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    SameIn p q lo' hi' := by
  refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 => ?_⟩
  · by_cases hx : lo ≤ x ∧ x ≤ hi
    · obtain ⟨y, hy1, hy2, hy⟩ := h.1 x hx.1 hx.2
      exact ⟨y, by omega, by omega, hy⟩
    · exact ⟨x, hx1, hx2, hframe x (by omega)⟩
  · by_cases hx : lo ≤ x ∧ x ≤ hi
    · obtain ⟨y, hy1, hy2, hy⟩ := h.2 x hx.1 hx.2
      exact ⟨y, by omega, by omega, hy⟩
    · exact ⟨x, hx1, hx2, (hframe x (by omega)).symm⟩

/-- Two ranges of places, `(a, b)` for `a .. b`, have no place in common. -/
def Apart (R R' : Nat × Nat) : Prop := R.2 < R'.1 ∨ R'.2 < R.1

theorem Apart.symm {R R' : Nat × Nat} (h : Apart R R') : Apart R' R := Or.symm h

/-- The squares of the sizes of the ranges: each step of the loop makes this go down. -/
def weight (S : List (Nat × Nat)) : Nat := (S.map fun R => (R.2 + 1 - R.1) ^ 2).sum

theorem weight_append (S T : List (Nat × Nat)) : weight (S ++ T) = weight S + weight T := by
  simp [weight, List.sum_append]

/-- What holds of the array `p` and the ranges `S` still to sort, when `p0` is the array the sort
started with, on the places `loSt .. hiSt`: `p` is `p0` rearranged inside `loSt .. hiSt` only;
the ranges of `S` are inside it, and none has a place in common with another; and the entries of
two places not in a range of `S` together are in order. -/
def Inv (eclass p0 : Array Nat) (loSt hiSt : Nat) (p : Array Nat) (S : List (Nat × Nat)) : Prop :=
  p.size = p0.size ∧ p.Perm p0 ∧ SameIn p0 p loSt hiSt ∧
    (∀ x, (x < loSt ∨ hiSt < x) → p[x]! = p0[x]!) ∧
    (∀ R ∈ S, loSt ≤ R.1 ∧ R.1 ≤ R.2 ∧ R.2 ≤ hiSt) ∧ S.Pairwise Apart ∧
    (∀ x y, loSt ≤ x → x < y → y ≤ hiSt → (∀ R ∈ S, ¬ (R.1 ≤ x ∧ y ≤ R.2)) →
      eclass[p[x]!]! ≤ eclass[p[y]!]!)

/-- The order of the ranges does not matter. -/
theorem Inv.perm {eclass p0 : Array Nat} {loSt hiSt : Nat} {p : Array Nat}
    {S T : List (Nat × Nat)} (h : Inv eclass p0 loSt hiSt p S) (hST : S.Perm T) :
    Inv eclass p0 loSt hiSt p T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, fun R hR => h5 R (hST.mem_iff.2 hR),
    (hST.pairwise_iff Apart.symm).1 h6, ?_⟩
  intro x y hx hxy hy hn
  exact h7 x y hx hxy hy fun R hR => hn R (hST.mem_iff.1 hR)

/-- One range `(lo, hi)` taken off the ranges still to sort, and replaced by ranges `N` inside it,
after the entries of `lo .. hi` have been rearranged so that two places not in a range of `N`
together are in order. -/
theorem inv_step {eclass p0 : Array Nat} {loSt hiSt : Nat} {p p' : Array Nat}
    {S N : List (Nat × Nat)} {lo hi : Nat}
    (hI : Inv eclass p0 loSt hiSt p (S ++ [(lo, hi)]))
    (hsz : p'.size = p.size) (hperm : p'.Perm p) (hsame : SameIn p p' lo hi)
    (hframe : ∀ x, (x < lo ∨ hi < x) → p'[x]! = p[x]!)
    (hN : ∀ R ∈ N, lo ≤ R.1 ∧ R.1 ≤ R.2 ∧ R.2 ≤ hi) (hNa : N.Pairwise Apart)
    (hsorted : ∀ x y, lo ≤ x → x < y → y ≤ hi → (∀ R ∈ N, ¬ (R.1 ≤ x ∧ y ≤ R.2)) →
      eclass[p'[x]!]! ≤ eclass[p'[y]!]!) :
    Inv eclass p0 loSt hiSt p' (S ++ N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  have hR : loSt ≤ lo ∧ lo ≤ hi ∧ hi ≤ hiSt := h5 (lo, hi) (by simp)
  have hpw := List.pairwise_append.1 h6
  have hSR : ∀ R ∈ S, R.2 < lo ∨ hi < R.1 := fun R hR => hpw.2.2 R hR (lo, hi) (by simp)
  refine ⟨hsz.trans h1, hperm.trans h2, h3.trans (sameIn_widen hsame hframe hR.1 hR.2.2), ?_, ?_,
    ?_, ?_⟩
  · intro x hx
    rw [hframe x (by omega), h4 x hx]
  · intro R hR'
    rcases List.mem_append.1 hR' with hR' | hR'
    · exact h5 R (List.mem_append_left _ hR')
    · obtain ⟨a, b, c⟩ := hN R hR'
      exact ⟨by omega, b, by omega⟩
  · rw [List.pairwise_append]
    refine ⟨hpw.1, hNa, fun a ha b hb => ?_⟩
    obtain ⟨hb1, hb2, hb3⟩ := hN b hb
    rcases hSR a ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro x y hx hxy hy hn
    by_cases hxin : lo ≤ x ∧ x ≤ hi <;> by_cases hyin : lo ≤ y ∧ y ≤ hi
    · exact hsorted x y hxin.1 hxy hyin.2 fun R hR' => hn R (List.mem_append_right S hR')
    · obtain ⟨x', hx1', hx2', hx'⟩ := hsame.1 x hxin.1 hxin.2
      rw [hx', hframe y (by omega)]
      refine h7 x' y (by omega) (by omega) hy ?_
      intro R hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · rcases hSR R hR' with h | h <;> omega
      · rw [List.mem_singleton] at hR'
        subst hR'
        simp only at hcon
        omega
    · obtain ⟨y', hy1', hy2', hy'⟩ := hsame.1 y hyin.1 hyin.2
      rw [hy', hframe x (by omega)]
      refine h7 x y' hx (by omega) (by omega) ?_
      intro R hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · rcases hSR R hR' with h | h <;> omega
      · rw [List.mem_singleton] at hR'
        subst hR'
        simp only at hcon
        omega
    · rw [hframe x (by omega), hframe y (by omega)]
      refine h7 x y hx hxy hy ?_
      intro R hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · exact hn R (List.mem_append_left N hR') hcon
      · rw [List.mem_singleton] at hR'
        subst hR'
        simp only at hcon
        omega

/-- The state of the loop of `quickSort`: the array, the stack of ranges and the generator. -/
abbrev State := Array Nat × Array (Nat × Nat) × Nat

/-- Pushing a range, if there is one. -/
def pushOpt (stack : Array (Nat × Nat)) (o : Option (Nat × Nat)) : Array (Nat × Nat) :=
  match o with
  | some v => stack.push v
  | none => stack

theorem toList_pushOpt (stack : Array (Nat × Nat)) (o : Option (Nat × Nat)) :
    (pushOpt stack o).toList = stack.toList ++ o.toList := by
  cases o <;> simp [pushOpt]

/-- The range of `L`, if it has a place. -/
def leftRange (lo unLo ltLo : Nat) : Option (Nat × Nat) :=
  let leftHi : Int := (lo : Int) + unLo - ltLo - 1
  if leftHi ≥ (lo : Int) then some (lo, leftHi.toNat) else none

/-- The range of `G`, if it has a place. -/
def rightRange (hi : Nat) (unHi gtHi : Int) : Option (Nat × Nat) :=
  let rightLo := hi - (gtHi - unHi).toNat + 1
  if rightLo ≤ hi then some (rightLo, hi) else none

/-- The two pushes, in the order given. -/
def finish (p : Array Nat) (stack : Array (Nat × Nat)) (r : Nat)
    (first second : Option (Nat × Nat)) : Id (ForInStep State) :=
  let jp := fun (_ : Unit) (stack : Array (Nat × Nat)) =>
    match second with
    | some v => (pure (ForInStep.yield (p, stack.push v, r)) : Id (ForInStep State))
    | _ => pure (ForInStep.yield (p, stack, r))
  match first with
  | some v => jp () (stack.push v)
  | _ => jp () stack

theorem finish_eq (p : Array Nat) (stack : Array (Nat × Nat)) (r : Nat)
    (first second : Option (Nat × Nat)) :
    finish p stack r first second =
      pure (ForInStep.yield (p, pushOpt (pushOpt stack first) second, r)) := by
  cases first <;> cases second <;> rfl

/-- The key the partition is around: the one of the entry at `lo`, at the middle or at `hi`, as the
generator `r` says (`blocksort.c:126-130`). -/
def pivotKey (p eclass : Array Nat) (r lo hi : Nat) : Nat :=
  eclass[p[if r % 3 == 0 then lo else if r % 3 == 1 then (lo + hi) / 2 else hi]!]!

theorem pivotKey_mem (p eclass : Array Nat) (r lo hi : Nat) (h : lo ≤ hi) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ eclass[p[x]!]! = pivotKey p eclass r lo hi :=
  ⟨if r % 3 == 0 then lo else if r % 3 == 1 then (lo + hi) / 2 else hi,
    by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩

/-- What the loop does after the partition. -/
def afterPartition (q : Array Nat) (lo hi : Nat) (stack : Array (Nat × Nat)) (r : Nat)
    (unLo ltLo : Nat) (unHi gtHi : Int) : Id (ForInStep State) :=
  if gtHi < (ltLo : Int) then pure (ForInStep.yield (q, stack, r))
  else
    let n := min (ltLo - lo) (unLo - ltLo)
    let m := min ((hi : Int) - gtHi).toNat (gtHi - unHi).toNat
    let p := swapBlock (swapBlock q lo (unLo - n) n) unLo (hi - m + 1) m
    let leftHi : Int := (lo : Int) + unLo - ltLo - 1
    let rightLo := hi - (gtHi - unHi).toNat + 1
    let left := leftRange lo unLo ltLo
    let right := rightRange hi unHi gtHi
    if leftHi - (lo : Int) > (hi : Int) - rightLo then finish p stack r left right
    else finish p stack r right left

/-- One iteration of the loop of `quickSort`. -/
def body (eclass : Array Nat) (_ : Unit) (s : State) : Id (ForInStep State) :=
  let p := s.1
  let stack := s.2.1
  let r := s.2.2
  if !stack.isEmpty then
    match stack.back! with
    | (lo, hi) =>
      let stack := stack.pop
      if hi - lo < 10 then pure (ForInStep.yield (simpleSort p eclass lo hi, stack, r))
      else
        let r := (r * 7621 + 1) % 32768
        let med := pivotKey p eclass r lo hi
        match partition p eclass lo hi med with
        | (p', unLo, ltLo, unHi, gtHi) => afterPartition p' lo hi stack r unLo ltLo unHi gtHi
  else pure (ForInStep.done (p, stack, r))

/-- The oracle's `quickSort`, as the loop of `body`. -/
def quick (p eclass : Array Nat) (loSt hiSt : Nat) : Array Nat :=
  (Id.run (forIn (m := Id) Lean.Loop.mk (p, #[(loSt, hiSt)], 0) (body eclass))).1

theorem quick_eq (p eclass : Array Nat) (loSt hiSt : Nat) :
    quickSort p eclass loSt hiSt = quick p eclass loSt hiSt := by
  unfold quickSort quick body afterPartition finish pivotKey
  rfl

theorem leftRange_eq (lo unLo ltLo : Nat) (h : ltLo ≤ unLo) :
    leftRange lo unLo ltLo =
      if 1 ≤ unLo - ltLo then some (lo, lo + (unLo - ltLo) - 1) else none := by
  unfold leftRange
  by_cases h1 : 1 ≤ unLo - ltLo
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by omega),
      Bzip2.Proofs.Huffman.Loops.ite_of_true h1]
    congr 2
    omega
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
      Bzip2.Proofs.Huffman.Loops.ite_of_false h1]

theorem rightRange_eq (hi : Nat) (unHi gtHi : Int) (hb : (gtHi - unHi).toNat ≤ hi) :
    rightRange hi unHi gtHi =
      if 1 ≤ (gtHi - unHi).toNat then some (hi + 1 - (gtHi - unHi).toNat, hi) else none := by
  unfold rightRange
  by_cases h1 : 1 ≤ (gtHi - unHi).toNat
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by omega),
      Bzip2.Proofs.Huffman.Loops.ite_of_true h1]
    congr 2
    omega
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
      Bzip2.Proofs.Huffman.Loops.ite_of_false h1]

theorem pairwise_toList {α : Type} (o : Option α) (r : α → α → Prop) : o.toList.Pairwise r := by
  cases o <;> simp

/-- What a partition does to the ranges, in terms of the sizes `a` of `L` and `b` of `G`: after
it the array `A` has, from `lo`, `a` entries with keys below `med`, then entries with the key
`med`, and `b` entries with keys above it at the end; `L` and `G` are the ranges of those that
are not empty. -/
theorem inv_split {eclass p0 : Array Nat} {loSt hiSt : Nat} {p A : Array Nat}
    {S : List (Nat × Nat)} {lo hi a b med : Nat}
    (hI : Inv eclass p0 loSt hiSt p (S ++ [(lo, hi)]))
    (hsz : A.size = p.size) (hperm : A.Perm p) (hsame : SameIn p A lo hi)
    (hframe : ∀ x, (x < lo ∨ hi < x) → A[x]! = p[x]!) (hab : a + b + 1 ≤ hi + 1 - lo)
    (hlow : ∀ x, lo ≤ x → x < lo + a → eclass[A[x]!]! < med)
    (hmid : ∀ x, lo + a ≤ x → x + b < hi + 1 → eclass[A[x]!]! = med)
    (hhigh : ∀ x, hi + 1 ≤ x + b → x ≤ hi → med < eclass[A[x]!]!)
    (L G : Option (Nat × Nat)) (hL : L = if 1 ≤ a then some (lo, lo + a - 1) else none)
    (hG : G = if 1 ≤ b then some (hi + 1 - b, hi) else none) :
    Inv eclass p0 loSt hiSt A (S ++ (L.toList ++ G.toList)) ∧
      weight (L.toList ++ G.toList) = a ^ 2 + b ^ 2 := by
  have hLm : ∀ R ∈ L.toList, 1 ≤ a ∧ R = (lo, lo + a - 1) := by
    intro R hR
    rw [hL] at hR
    by_cases h : 1 ≤ a
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h] at hR
      simp only [Option.toList_some, List.mem_singleton] at hR
      exact ⟨h, hR⟩
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h] at hR
      simp at hR
  have hGm : ∀ R ∈ G.toList, 1 ≤ b ∧ R = (hi + 1 - b, hi) := by
    intro R hR
    rw [hG] at hR
    by_cases h : 1 ≤ b
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h] at hR
      simp only [Option.toList_some, List.mem_singleton] at hR
      exact ⟨h, hR⟩
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h] at hR
      simp at hR
  have hLs : 1 ≤ a → (lo, lo + a - 1) ∈ L.toList := by
    intro h
    rw [hL, Bzip2.Proofs.Huffman.Loops.ite_of_true h]
    simp
  have hGs : 1 ≤ b → (hi + 1 - b, hi) ∈ G.toList := by
    intro h
    rw [hG, Bzip2.Proofs.Huffman.Loops.ite_of_true h]
    simp
  refine ⟨inv_step hI hsz hperm hsame hframe ?_ ?_ ?_, ?_⟩
  · intro R hR
    rcases List.mem_append.1 hR with hR | hR
    · obtain ⟨h1, rfl⟩ := hLm R hR
      exact ⟨Nat.le_refl _, by simp only; omega, by simp only; omega⟩
    · obtain ⟨h1, rfl⟩ := hGm R hR
      exact ⟨by simp only; omega, by simp only; omega, Nat.le_refl _⟩
  · rw [List.pairwise_append]
    refine ⟨pairwise_toList L _, pairwise_toList G _, fun R hR R' hR' => ?_⟩
    obtain ⟨h1, rfl⟩ := hLm R hR
    obtain ⟨h2, rfl⟩ := hGm R' hR'
    left
    show lo + a - 1 < hi + 1 - b
    omega
  · intro x y hx hxy hy hn
    by_cases hya : y < lo + a
    · exfalso
      exact hn (lo, lo + a - 1) (List.mem_append_left _ (hLs (by omega)))
        ⟨by simp only; omega, by simp only; omega⟩
    · by_cases hxa : x < lo + a
      · have h1 := hlow x hx hxa
        by_cases hyb : y + b < hi + 1
        · have := hmid y (by omega) hyb
          omega
        · have := hhigh y (by omega) hy
          omega
      · by_cases hxb : x + b < hi + 1
        · have h1 := hmid x (by omega) hxb
          by_cases hyb : y + b < hi + 1
          · have := hmid y (by omega) hyb
            omega
          · have := hhigh y (by omega) hy
            omega
        · exfalso
          exact hn (hi + 1 - b, hi) (List.mem_append_right _ (hGs (by omega)))
            ⟨by simp only; omega, by simp only; omega⟩
  · rw [weight_append]
    have hwL : weight L.toList = a ^ 2 := by
      rw [hL]
      by_cases h : 1 ≤ a
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h]
        simp only [weight, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        rw [show lo + a - 1 + 1 - lo = a by omega]
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h, show a = 0 by omega]
        simp [weight]
    have hwG : weight G.toList = b ^ 2 := by
      rw [hG]
      by_cases h : 1 ≤ b
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true h]
        simp only [weight, Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        rw [show hi + 1 - (hi + 1 - b) = b by omega]
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false h, show b = 0 by omega]
        simp [weight]
    rw [hwL, hwG]


theorem weight_snoc (S : List (Nat × Nat)) (lo hi : Nat) :
    weight (S ++ [(lo, hi)]) = weight S + (hi + 1 - lo) ^ 2 := by
  rw [weight_append]
  simp [weight]

/-- Both orders of the two pushes (`blocksort.c:172-178`) leave the invariant, and a smaller
measure. -/
theorem finish_spec {eclass p0 : Array Nat} {loSt hiSt : Nat} {p A : Array Nat}
    {S : List (Nat × Nat)} {lo hi a b med : Nat}
    (hI : Inv eclass p0 loSt hiSt p (S ++ [(lo, hi)]))
    (hsz : A.size = p.size) (hperm : A.Perm p) (hsame : SameIn p A lo hi)
    (hframe : ∀ x, (x < lo ∨ hi < x) → A[x]! = p[x]!) (hab : a + b + 1 ≤ hi + 1 - lo)
    (hlow : ∀ x, lo ≤ x → x < lo + a → eclass[A[x]!]! < med)
    (hmid : ∀ x, lo + a ≤ x → x + b < hi + 1 → eclass[A[x]!]! = med)
    (hhigh : ∀ x, hi + 1 ≤ x + b → x ≤ hi → med < eclass[A[x]!]!)
    (L G : Option (Nat × Nat)) (hL : L = if 1 ≤ a then some (lo, lo + a - 1) else none)
    (hG : G = if 1 ≤ b then some (hi + 1 - b, hi) else none)
    (stack : Array (Nat × Nat)) (hS : stack.toList = S) (r : Nat) :
    (∃ s', (finish A stack r L G).run = ForInStep.yield s' ∧
      Inv eclass p0 loSt hiSt s'.1 s'.2.1.toList ∧
        weight s'.2.1.toList < weight (S ++ [(lo, hi)])) ∧
    (∃ s', (finish A stack r G L).run = ForInStep.yield s' ∧
      Inv eclass p0 loSt hiSt s'.1 s'.2.1.toList ∧
        weight s'.2.1.toList < weight (S ++ [(lo, hi)])) := by
  obtain ⟨hInv, hWt⟩ := inv_split hI hsz hperm hsame hframe hab hlow hmid hhigh L G hL hG
  have hfinal : ∀ T : List (Nat × Nat), T.Perm (L.toList ++ G.toList) →
      Inv eclass p0 loSt hiSt A (S ++ T) ∧ weight (S ++ T) < weight (S ++ [(lo, hi)]) := by
    intro T hT
    refine ⟨hInv.perm (List.Perm.append_left S hT.symm), ?_⟩
    have hwT : weight T = weight (L.toList ++ G.toList) := by
      unfold weight
      exact (hT.map _).sum_nat
    have hsq : (a + b + 1) ^ 2 ≤ (hi + 1 - lo) ^ 2 := Nat.pow_le_pow_left hab 2
    rw [weight_append, hwT, hWt, weight_snoc]
    nlinarith [hsq]
  refine ⟨?_, ?_⟩
  · rw [finish_eq]
    refine ⟨_, rfl, ?_⟩
    simp only [toList_pushOpt, hS, List.append_assoc]
    exact hfinal _ (List.Perm.refl _)
  · rw [finish_eq]
    refine ⟨_, rfl, ?_⟩
    simp only [toList_pushOpt, hS, List.append_assoc]
    exact hfinal _ List.perm_append_comm

/-- The loop's step after the partition (`blocksort.c:164-178`): what it leaves is a state that
satisfies the invariant, with a smaller measure. -/
theorem afterPartition_spec {eclass p0 : Array Nat} {loSt hiSt : Nat} {p q : Array Nat}
    {S : List (Nat × Nat)} {lo hi med unLo ltLo : Nat} {unHi gtHi : Int}
    (hhiSt : hiSt < p0.size) (hI : Inv eclass p0 loSt hiSt p (S ++ [(lo, hi)]))
    (hP : Partition.Inv p eclass lo hi med q unLo ltLo unHi gtHi)
    (hu : (unLo : Int) = unHi + 1) (hne : lo < ltLo ∨ gtHi < hi)
    (stack : Array (Nat × Nat)) (hS : stack.toList = S) (r : Nat) :
    ∃ s', (afterPartition q lo hi stack r unLo ltLo unHi gtHi).run = ForInStep.yield s' ∧
      Inv eclass p0 loSt hiSt s'.1 s'.2.1.toList ∧
        weight s'.2.1.toList < weight (S ++ [(lo, hi)]) := by
  obtain ⟨hp1, hp2, hp3, hp4, hlo, hlt, hu1, hug, hgh, hE, hL, hC, hD⟩ := hP
  have hRg : loSt ≤ lo ∧ lo ≤ hi ∧ hi ≤ hiSt := hI.2.2.2.2.1 (lo, hi) (by simp)
  have hhi : hi < q.size := by
    have := hI.1
    omega
  have hpos : 0 < (hi + 1 - lo) ^ 2 := Nat.pow_pos (by omega)
  by_cases hgl : gtHi < (ltLo : Int)
  · unfold afterPartition
    rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hgl]
    refine ⟨(q, stack, r), rfl, ?_, ?_⟩
    · have key := inv_step (N := []) hI hp1 hp2 hp3 hp4 (by simp) List.Pairwise.nil ?_
      · simpa [hS] using key
      · intro x y hx hxy hy _
        have hk : ∀ z : Nat, lo ≤ z → z ≤ hi → eclass[q[z]!]! = med := by
          intro z hz1 hz2
          by_cases hzl : z < ltLo
          · exact hE z hz1 hzl
          · exact hD z (by omega) hz2
        rw [hk x hx (by omega), hk y (by omega) hy]
    · simp only [hS, weight_snoc]
      omega
  · have hgl' : (ltLo : Int) ≤ gtHi := by omega
    have hlay := layout q eclass lo hi med unLo ltLo unHi gtHi hhi hlo hlt hu hug hgl' hgh hE hL
      hC hD
    obtain ⟨hs, hpm, hsm, hfr, hlow, hmid, hhigh⟩ := hlay
    unfold afterPartition
    rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hgl]
    dsimp only
    have hbd : (gtHi - unHi).toNat ≤ hi := by omega
    have hab : (unLo - ltLo) + (gtHi - unHi).toNat + 1 ≤ hi + 1 - lo := by omega
    have hfs := finish_spec (a := unLo - ltLo) (b := (gtHi - unHi).toNat) (med := med) (S := S) hI
      (hs.trans hp1) (hpm.trans hp2) (hp3.trans hsm) (fun x hx => (hfr x hx).trans (hp4 x hx))
      hab hlow hmid hhigh (leftRange lo unLo ltLo) (rightRange hi unHi gtHi)
      (leftRange_eq lo unLo ltLo hlt) (rightRange_eq hi unHi gtHi hbd) stack hS r
    split
    · exact hfs.1
    · exact hfs.2


theorem toList_pop_back (stack : Array (Nat × Nat)) (h : stack.isEmpty = false) :
    stack.toList = stack.pop.toList ++ [stack.back!] := by
  have hne : stack.toList ≠ [] := by
    intro hc
    have : stack.size = 0 := by simpa using congrArg List.length hc
    simp [Array.isEmpty, this] at h
  rw [Array.toList_pop, Array.back!_eq_back?, Array.back?_eq_getElem?]
  have hsz : 0 < stack.size := by
    rcases Nat.eq_zero_or_pos stack.size with h0 | h0
    · simp [Array.isEmpty, h0] at h
    · exact h0
  simp only [Array.getElem?_eq_getElem (show stack.size - 1 < stack.size by omega),
    Option.getD_some]
  have hlast : stack[stack.size - 1] = stack.toList.getLast hne := by
    rw [List.getLast_eq_getElem]
    simp
  rw [hlast, List.dropLast_append_getLast hne]

/-- One iteration of the loop of `quickSort` keeps the invariant and makes the measure go down,
or the loop ends with no range left to sort. -/
theorem body_spec {eclass p0 : Array Nat} {loSt hiSt : Nat} (hhiSt : hiSt < p0.size) (s : State)
    (hs : Inv eclass p0 loSt hiSt s.1 s.2.1.toList) :
    match (body eclass () s).run with
    | ForInStep.yield s' => Inv eclass p0 loSt hiSt s'.1 s'.2.1.toList ∧
        weight s'.2.1.toList < weight s.2.1.toList
    | ForInStep.done s' => Inv eclass p0 loSt hiSt s'.1 s'.2.1.toList ∧ s'.2.1.toList = [] := by
  obtain ⟨p, stack, r⟩ := s
  unfold body
  dsimp only at hs ⊢
  by_cases hne : stack.isEmpty = true
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by simp [hne])]
    exact ⟨hs, by simpa using hne⟩
  · have hne' : stack.isEmpty = false := by simpa using hne
    rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by simp [hne'])]
    have hpb := toList_pop_back stack hne'
    generalize hR : stack.back! = R at hpb ⊢
    obtain ⟨lo, hi⟩ := R
    dsimp only
    rw [hpb] at hs ⊢
    have hRg : loSt ≤ lo ∧ lo ≤ hi ∧ hi ≤ hiSt := hs.2.2.2.2.1 (lo, hi) (by simp)
    have hhi : hi < p.size := by
      have := hs.1
      omega
    have hpos : 0 < (hi + 1 - lo) ^ 2 := Nat.pow_pos (by omega)
    by_cases hsm : hi - lo < 10
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hsm]
      obtain ⟨h1, h2, h3, h4⟩ := simpleSort_spec p eclass lo hi hhi
      have key := inv_step (N := []) hs h1 h2 (sameIn_of_perm_frame p _ lo hi hhi h2 h3) h3
        (by simp) List.Pairwise.nil ?_
      · refine ⟨by simpa using key, ?_⟩
        show weight stack.pop.toList < _
        rw [weight_snoc]
        omega
      · intro x y hx hxy hy _
        exact h4 x y hx (Nat.le_of_lt hxy) hy
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hsm]
      have hpm := pivotKey_mem p eclass ((r * 7621 + 1) % 32768) lo hi hRg.2.1
      generalize pivotKey p eclass ((r * 7621 + 1) % 32768) lo hi = med at hpm ⊢
      generalize hpart : partition p eclass lo hi med = part
      obtain ⟨q, unLo, ltLo, unHi, gtHi⟩ := part
      obtain ⟨hP, hu, hne2⟩ := partition_spec p eclass lo hi med hRg.2.1 hhi hpm q unLo ltLo unHi
        gtHi hpart
      obtain ⟨s', hs'eq, hInv', hw'⟩ := afterPartition_spec hhiSt hs hP hu hne2 stack.pop rfl
        ((r * 7621 + 1) % 32768)
      dsimp only
      rw [hs'eq]
      exact ⟨hInv', hw'⟩

/-- The loop of `quick` sorts the places `loSt .. hiSt` by the key, and only rearranges them. -/
theorem quick_spec (p eclass : Array Nat) (loSt hiSt : Nat) (hlh : loSt ≤ hiSt)
    (hhi : hiSt < p.size) :
    (quick p eclass loSt hiSt).size = p.size ∧ (quick p eclass loSt hiSt).Perm p ∧
      SameIn p (quick p eclass loSt hiSt) loSt hiSt ∧
      (∀ x, (x < loSt ∨ hiSt < x) → (quick p eclass loSt hiSt)[x]! = p[x]!) ∧
      SortedOn eclass (quick p eclass loSt hiSt) loSt hiSt := by
  have key := Bzip2.Proofs.Bwt.Loops.while_inv (body eclass)
    (fun s => Inv eclass p loSt hiSt s.1 s.2.1.toList) (fun s => weight s.2.1.toList)
    (fun s => Inv eclass p loSt hiSt s.1 s.2.1.toList ∧ s.2.1.toList = [])
    (fun s hs => by
      have h := body_spec hhi s hs
      revert h
      cases (body eclass () s).run <;> exact id)
    (p, #[(loSt, hiSt)], 0) ?_
  · unfold quick
    obtain ⟨hinv, hnil⟩ := key
    rw [hnil] at hinv
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hinv
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro x y hx hxy hy
    rcases Nat.lt_or_eq_of_le hxy with h | h
    · exact h7 x y hx h hy (by simp)
    · subst h
      exact Nat.le_refl _
  · refine ⟨rfl, Array.Perm.refl p, SameIn.refl p loSt hiSt, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro R hR
      rw [List.mem_singleton] at hR
      subst hR
      exact ⟨Nat.le_refl _, hlh, Nat.le_refl _⟩
    · exact List.pairwise_singleton _ _
    · intro x y hx hxy hy hn
      exact absurd ⟨hx, hy⟩ (hn (loSt, hiSt) (List.mem_singleton_self _))

/-- The oracle's `quickSort` (`fallbackQSort3`, `blocksort.c:92-180`) sorts the places `lo .. hi`
of the rotation map by the key `eclass[·]!`, rearranging only those places. -/
theorem quickSort_spec (p eclass : Array Nat) (lo hi : Nat) (hlh : lo ≤ hi)
    (hhi : hi < p.size) :
    (quickSort p eclass lo hi).size = p.size ∧ (quickSort p eclass lo hi).Perm p ∧
      SameIn p (quickSort p eclass lo hi) lo hi ∧
      (∀ x, (x < lo ∨ hi < x) → (quickSort p eclass lo hi)[x]! = p[x]!) ∧
      SortedOn eclass (quickSort p eclass lo hi) lo hi := by
  rw [quick_eq]
  exact quick_spec p eclass lo hi hlh hhi

end Bzip2.Proofs.Compress.Fallback.Quick
