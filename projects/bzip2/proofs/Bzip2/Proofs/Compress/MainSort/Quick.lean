import Bzip2.Proofs.Compress.MainSort.Partition
import Bzip2.Proofs.Compress.MainSort.Shell

/-!
# The main sort's quicksort

`mainQSort3` (`blocksort.c:620-717`) sorts the places `lo .. hi` of the rotation map, whose
rotations agree on their first `d` bytes, with a stack of the ranges still to sort in place of
recursion (`blocksort.c:641-642`). It takes the last range off the stack (`blocksort.c:648`); a
range of at most 20 places, or one at a depth above 14, goes to the Shell sort
(`blocksort.c:649-653`), and the sort stops there if the budget is used up
(`blocksort.c:652`). Otherwise it partitions the range three ways around the median `med` of
three bytes at the depth (`blocksort.c:656-687`, `MainSort.Partition`). If every entry has the
byte `med`, the range goes back on the stack one byte deeper (`blocksort.c:691-694`); else the
block exchanges put the entries with the byte `med` between the smaller and the larger ones
(`blocksort.c:696-697`), and the three ranges are pushed, the one of the entries with the byte
`med` one byte deeper (`blocksort.c:699-715`).

This module proves `Basic.QuickSortSpec` (`quickSort_spec`) on the oracle's `quickSort` as the
loops of `MainSort.QuickModel` (`QuickModel.quick_eq`), with the Shell sort proved by
`MainSort.Shell.simpleSort_spec`.

* `Inv` is the invariant of the loop. With `S` the ranges on the stack, the array is the one the
  sort started with rearranged inside `lo .. hi` only, the budget has not gone up, each range of
  `S` is `RangeOk` (inside `lo .. hi`, maybe empty, at a depth of at most 15, with rotations that
  agree on as many bytes as its depth) and they are `Apart`, and the rotations at two places
  that are not in one range of `S` are in order. `inv_step` is the reasoning every kind of
  iteration shares: a range is taken off, its entries are rearranged, and they are in order but
  for the places of the ranges that replace it.
* `rangeStep_spec` is one iteration, in its three cases. The sum of the `weight`s of the ranges
  on the stack, `(size ^ 2 + 1) * (16 - d)` for a range of `size` places at the depth `d`, goes
  down with each: a range pushed again one byte deeper keeps its size, and the three ranges of a
  split are smaller (`weight3`).
* `body_spec`, `loop_spec` and `quickSort_spec` put the loop together.

Choices: the ranges are `Int` as in C, and the range of the smaller or of the larger entries can
be empty (`hi = lo - 1`); the Shell sort leaves such a range alone (`simpleSort_short`,
`blocksort.c:497-498`). The check on the size of the stack (`blocksort.c:646`) plays no part,
since the oracle's stack is an `Array` and the loop ends by the measure alone, and neither does
the order in which the three ranges are pushed (`blocksort.c:706-708`): `finish_spec` shows that
they are pushed in some order.
-/

namespace Bzip2.Proofs.Compress.MainSort.Quick

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.QuickModel
open Bzip2.Proofs.Compress.MainSort.Gt (pre_succ read_byte rot_le_of_byte_lt)
open Bzip2.Proofs.Compress.Fallback.Partition (SameIn)
open Bzip2.Proofs.Bwt.Prefixes (pre)
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false forIn_loop_rel)
open private simpleSort quickSort med3 quickSort.swapNext quickSort.sizeOf
  from Bzip2.Oracle.Compress.MainSort

/-! ### The pieces of an iteration -/

/-- The Shell sort leaves a range of fewer than two places alone (`blocksort.c:497-498`). -/
theorem simpleSort_short (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n : Nat)
    (lo hi : Int) (d : Nat) (budget : Int) (h : hi - lo + 1 < 2) :
    simpleSort p block quadrant n lo hi d budget = (p, budget) := by
  unfold simpleSort
  simp only [Id.run, h, ↓reduceIte]
  rfl

/-- The median of three is one of the three. -/
theorem med3_mem (a b c : Nat) : med3 a b c = a ∨ med3 a b c = b ∨ med3 a b c = c := by
  unfold med3
  omega

/-- The pivot `med` is the key of an entry of the range (`blocksort.c:656-659`). -/
theorem med_mem (p : Array Nat) (key : Nat → Nat) (l h : Nat) (hlh : l ≤ h) :
    ∃ x, l ≤ x ∧ x ≤ h ∧ key p[x]! = med3 (key p[(l : Int).toNat]!) (key p[(h : Int).toNat]!)
      (key p[(((l : Int) + h) / 2).toNat]!) := by
  rcases med3_mem (key p[(l : Int).toNat]!) (key p[(h : Int).toNat]!)
    (key p[(((l : Int) + h) / 2).toNat]!) with hm | hm | hm
  · exact ⟨l, le_rfl, hlh, by rw [hm, Int.toNat_natCast]⟩
  · exact ⟨h, hlh, le_rfl, by rw [hm, Int.toNat_natCast]⟩
  · exact ⟨(((l : Int) + h) / 2).toNat, by omega, by omega, by rw [hm]⟩

/-- Exchanging the first two of three ranges (`blocksort.c:609-613`). -/
theorem swapNext01 (x y z : Int × Int × Nat) : quickSort.swapNext #[x, y, z] 0 1 = #[y, x, z] :=
  rfl

/-- Exchanging the last two of three ranges. -/
theorem swapNext12 (x y z : Int × Int × Nat) : quickSort.swapNext #[x, y, z] 1 2 = #[x, z, y] :=
  rfl

/-- Pushing three ranges, one after the other. -/
theorem push3 (p : Array Nat) (budget : Int) (stack : Array (Int × Int × Nat))
    (x y z : Int × Int × Nat) :
    (do
      let s ← forIn (m := Id) #[x, y, z] stack fun v s => pure (ForInStep.yield (s.push v))
      pure (ForInStep.yield ((none, p, budget, s) : State)) : Id (ForInStep State)) =
      pure (ForInStep.yield ((none, p, budget, ((stack.push x).push y).push z) : State)) :=
  rfl

/-- The stack after three pushes, as a list. -/
theorem push3_eq (stack : Array (Int × Int × Nat)) (x y z : Int × Int × Nat) :
    ((stack.push x).push y).push z = ⟨stack.toList ++ [x, y, z]⟩ := by
  apply Array.ext'
  simp

/-- `finish` pushes the three ranges in some order. -/
theorem finish_spec (p : Array Nat) (budget : Int) (stack : Array (Int × Int × Nat))
    (a b c : Int × Int × Nat) :
    ∃ L : List (Int × Int × Nat), L.Perm [a, b, c] ∧
      finish p budget stack #[a, b, c] =
        pure (ForInStep.yield ((none, p, budget, ⟨stack.toList ++ L⟩) : State)) := by
  unfold finish
  dsimp only
  simp only [swapNext01, swapNext12, push3, push3_eq]
  split_ifs
  all_goals
    first
      | exact ⟨_, List.Perm.refl _, rfl⟩
      | exact ⟨_, List.Perm.swap _ _ _, rfl⟩
      | exact ⟨_, (List.Perm.swap _ _ _).cons _, rfl⟩
      | exact ⟨_, List.reverse_perm [a, b, c], rfl⟩
      | exact ⟨_, List.perm_append_comm (l₁ := [b, c]) (l₂ := [a]), rfl⟩
      | exact ⟨_, List.perm_append_comm (l₁ := [c]) (l₂ := [a, b]), rfl⟩

/-- A stack that is not empty is what `pop` leaves with `back!` after it. -/
theorem toList_pop_back {α : Type} [Inhabited α] (stack : Array α) (h : stack.isEmpty = false) :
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

/-! ### The stack's ranges -/

/-- The range `R = (lo, hi, d)` of the stack holds the place `x`. -/
def In (R : Int × Int × Nat) (x : Nat) : Prop := R.1 ≤ x ∧ (x : Int) ≤ R.2.1

/-- `In` for a range given by its parts. -/
theorem in_mk {lo hi : Int} {d x : Nat} : In (lo, hi, d) x ↔ lo ≤ x ∧ (x : Int) ≤ hi := Iff.rfl

/-- Two ranges have no place in common: one ends before the other starts. -/
def Apart (R R' : Int × Int × Nat) : Prop := R.2.1 < R'.1 ∨ R'.2.1 < R.1

/-- `Apart` does not depend on the order. -/
theorem Apart.symm {R R' : Int × Int × Nat} (h : Apart R R') : Apart R' R := Or.symm h

/-- A range of the stack as the loop keeps it: inside `loSt .. hiSt`, empty or with `lo ≤ hi`,
to be sorted from a depth `d ≤ 15`, and holding starts of rotations that agree on their first `d`
bytes. -/
def RangeOk (w : ByteArray) (loSt hiSt : Nat) (p : Array Nat) (R : Int × Int × Nat) : Prop :=
  (loSt : Int) ≤ R.1 ∧ R.1 ≤ R.2.1 + 1 ∧ R.2.1 ≤ hiSt ∧ R.2.2 ≤ 15 ∧
    (∀ x, In R x → p[x]! < w.size) ∧
    (∀ x y, In R x → In R y → pre w R.2.2 p[x]! = pre w R.2.2 p[y]!)

/-- The weight of a range: one more than the square of its size, times the depths left to
`16`. Each iteration lowers the sum of the weights of the stack. -/
def weight (R : Int × Int × Nat) : Nat := ((R.2.1 + 1 - R.1).toNat ^ 2 + 1) * (16 - R.2.2)

/-- The sum of the weights of the ranges. -/
def total (S : List (Int × Int × Nat)) : Nat := (S.map weight).sum

/-- The weight of two lists of ranges. -/
theorem total_append (S T : List (Int × Int × Nat)) : total (S ++ T) = total S + total T := by
  simp [total, List.sum_append]

/-- The weight of one range. -/
theorem total_single (R : Int × Int × Nat) : total [R] = weight R := by
  simp [total]

/-- What holds of the array `p`, the budget and the ranges `S` on the stack, when `p0` and
`budget0` are what the sort started with on the places `loSt .. hiSt`: `p` is `p0` rearranged
inside `loSt .. hiSt` only, the budget has not gone up, the ranges are `RangeOk` and have no
place in common, and two places not in one range of `S` hold rotations in order. -/
def Inv (w : ByteArray) (p0 : Array Nat) (loSt hiSt : Nat) (budget0 : Int) (p : Array Nat)
    (budget : Int) (S : List (Int × Int × Nat)) : Prop :=
  p.size = p0.size ∧ p.Perm p0 ∧ (∀ x, (x < loSt ∨ hiSt < x) → p[x]! = p0[x]!) ∧
    budget ≤ budget0 ∧ (∀ R ∈ S, RangeOk w loSt hiSt p R) ∧ S.Pairwise Apart ∧
    (∀ x y, loSt ≤ x → x < y → y ≤ hiSt → (∀ R ∈ S, ¬ (In R x ∧ In R y)) →
      rot w p[x]! ≤ rot w p[y]!)

/-- Taking the range `R` off the stack and putting the ranges `N` in its place keeps `Inv`: the
array is rearranged inside `R` only, the ranges of `N` are inside `R` and apart, and two places
of `R` not in one range of `N` hold rotations in order. -/
theorem inv_step {w : ByteArray} {p0 : Array Nat} {loSt hiSt : Nat} {budget0 : Int}
    {p p' : Array Nat} {budget budget' : Int} {S N : List (Int × Int × Nat)}
    {R : Int × Int × Nat} (hI : Inv w p0 loSt hiSt budget0 p budget (S ++ [R]))
    (hsz : p'.size = p.size) (hperm : p'.Perm p) (hframe : ∀ x, ¬ In R x → p'[x]! = p[x]!)
    (hwithin : ∀ x, In R x → ∃ y, In R y ∧ p'[x]! = p[y]!) (hb : budget' ≤ budget)
    (hN : ∀ R' ∈ N, RangeOk w loSt hiSt p' R' ∧ R.1 ≤ R'.1 ∧ R'.2.1 ≤ R.2.1)
    (hNa : N.Pairwise Apart)
    (hsorted : ∀ x y, In R x → x < y → In R y → (∀ R' ∈ N, ¬ (In R' x ∧ In R' y)) →
      rot w p'[x]! ≤ rot w p'[y]!) :
    Inv w p0 loSt hiSt budget0 p' budget' (S ++ N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  have hR : RangeOk w loSt hiSt p R := h5 R (by simp)
  obtain ⟨r1, r2, r3, -, -, -⟩ := hR
  have hpw := List.pairwise_append.1 h6
  have hSR : ∀ R'' ∈ S, Apart R'' R := fun R'' hR'' => hpw.2.2 R'' hR'' R (by simp)
  refine ⟨hsz.trans h1, hperm.trans h2, ?_, Int.le_trans hb h4, ?_, ?_, ?_⟩
  · intro x hx
    rw [hframe x (fun hc => by unfold In at hc; omega), h3 x hx]
  · intro R' hR'
    rcases List.mem_append.1 hR' with hR' | hR'
    · -- a range apart from `R`: its places are as they were
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h5 R' (List.mem_append_left _ hR')
      have hap := hSR R' hR'
      have hun : ∀ x, In R' x → p'[x]! = p[x]! := fun x hx =>
        hframe x (fun hc => by unfold In at hx hc; unfold Apart at hap; omega)
      refine ⟨a1, a2, a3, a4, fun x hx => ?_, fun x y hx hy => ?_⟩
      · rw [hun x hx]; exact a5 x hx
      · rw [hun x hx, hun y hy]; exact a6 x y hx hy
    · exact (hN R' hR').1
  · rw [List.pairwise_append]
    refine ⟨hpw.1, hNa, fun a ha b hb => ?_⟩
    obtain ⟨-, hb1, hb2⟩ := hN b hb
    rcases hSR a ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro x y hx hxy hy hn
    by_cases hxin : In R x <;> by_cases hyin : In R y
    · exact hsorted x y hxin hxy hyin fun R' hR' => hn R' (List.mem_append_right S hR')
    · -- `x` in `R`, `y` after it
      obtain ⟨x', hx', hxe⟩ := hwithin x hxin
      have hyR : R.2.1 < y := by unfold In at hxin hyin; omega
      rw [hxe, hframe y hyin]
      refine h7 x' y (by unfold In at hx'; omega) (by unfold In at hx'; omega) hy ?_
      intro R' hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · have := hSR R' hR'
        unfold In at hcon hx'
        unfold Apart at this
        omega
      · rw [List.mem_singleton] at hR'
        subst hR'
        exact hyin hcon.2
    · -- `y` in `R`, `x` before it
      obtain ⟨y', hy', hye⟩ := hwithin y hyin
      have hxR : (x : Int) < R.1 := by unfold In at hxin hyin; omega
      rw [hye, hframe x hxin]
      refine h7 x y' hx (by unfold In at hy'; omega) (by unfold In at hy'; omega) ?_
      intro R' hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · have := hSR R' hR'
        unfold In at hcon hy'
        unfold Apart at this
        omega
      · rw [List.mem_singleton] at hR'
        subst hR'
        exact hxin hcon.1
    · rw [hframe x hxin, hframe y hyin]
      refine h7 x y hx hxy hy ?_
      intro R' hR' hcon
      rcases List.mem_append.1 hR' with hR' | hR'
      · exact hn R' (List.mem_append_left N hR') hcon
      · rw [List.mem_singleton] at hR'
        subst hR'
        exact hxin hcon.1

/-! ### One iteration -/

/-- The state of the loop is one it can go on from: no early exit, and `Inv`. -/
def Good (w : ByteArray) (p0 : Array Nat) (loSt hiSt : Nat) (budget0 : Int) (s : State) : Prop :=
  s.1 = none ∧ Inv w p0 loSt hiSt budget0 s.2.1 s.2.2.1 s.2.2.2.toList

/-- What `quickSort` is to return, read off the state the loop ends in (the early exit if there
is one, else the array and the budget): `p0` rearranged inside `loSt .. hiSt` only, a budget no
higher, and the rotations in order if the budget is not used up. -/
def Res (w : ByteArray) (p0 : Array Nat) (loSt hiSt : Nat) (budget0 : Int) (s : State) : Prop :=
  (s.1.getD (s.2.1, s.2.2.1)).1.size = p0.size ∧ (s.1.getD (s.2.1, s.2.2.1)).1.Perm p0 ∧
    (∀ x, (x < loSt ∨ hiSt < x) → (s.1.getD (s.2.1, s.2.2.1)).1[x]! = p0[x]!) ∧
    (s.1.getD (s.2.1, s.2.2.1)).2 ≤ budget0 ∧
    (0 ≤ (s.1.getD (s.2.1, s.2.2.1)).2 →
      SortedIn w (s.1.getD (s.2.1, s.2.2.1)).1 loSt (hiSt + 1))

/-- What an iteration of the loop is to do: go on in a `Good` state with the measure below `m`,
or stop in a state with `Res`. -/
def StepOk (w : ByteArray) (p0 : Array Nat) (loSt hiSt : Nat) (budget0 : Int) (m : Nat) :
    ForInStep State → Prop
  | .yield s => Good w p0 loSt hiSt budget0 s ∧ total s.2.2.2.toList < m
  | .done s => Res w p0 loSt hiSt budget0 s

/-- `finish` as a rule: what holds after pushing the three ranges in any order holds after
`finish`. -/
theorem finish_cases (p : Array Nat) (budget : Int) (stack : Array (Int × Int × Nat))
    (a b c : Int × Int × Nat) (Q : ForInStep State → Prop)
    (h : ∀ L : List (Int × Int × Nat), L.Perm [a, b, c] →
      Q (ForInStep.yield (none, p, budget, ⟨stack.toList ++ L⟩))) :
    Q (finish p budget stack #[a, b, c]) := by
  obtain ⟨L, hL, he⟩ := finish_spec p budget stack a b c
  rw [he]
  exact h L hL

/-- The byte the partition compares, read in the copy of the block, is the byte of the rotation
`d` places on. -/
theorem key_eq {w block : ByteArray} (hext : Ext w block) {u d : Nat} (hu : u < w.size)
    (hd : d ≤ 15) : (block.get! (u + d)).toNat = byte w (u + d) :=
  read_byte hext (i := u + d) (m := u + d) (by omega) rfl

/-- Rotations that agree on the first `d` bytes are in the order of their next bytes. -/
theorem rot_le_of_key {w block : ByteArray} (hext : Ext w block) {u v d : Nat} (hu : u < w.size)
    (hv : v < w.size) (hd : d ≤ 15) (hpre : pre w d u = pre w d v)
    (hk : (block.get! (u + d)).toNat < (block.get! (v + d)).toNat) : rot w u ≤ rot w v := by
  rw [key_eq hext hu hd, key_eq hext hv hd] at hk
  exact rot_le_of_byte_lt hpre hk

/-- Rotations that agree on the first `d` bytes and on the next one agree on `d + 1`. -/
theorem pre_succ_of_key {w block : ByteArray} (hext : Ext w block) {u v d : Nat}
    (hu : u < w.size) (hv : v < w.size) (hd : d ≤ 15) (hpre : pre w d u = pre w d v)
    (hk : (block.get! (u + d)).toNat = (block.get! (v + d)).toNat) :
    pre w (d + 1) u = pre w (d + 1) v := by
  rw [key_eq hext hu hd, key_eq hext hv hd] at hk
  rw [pre_succ, pre_succ, hpre, hk]

/-- The three ranges that replace one of `nL + nG + nE ≥ 21` places weigh less than it: the
smaller and the larger entries at the same depth, those with the byte `med` one byte deeper. -/
theorem weight3 (nL nG nE d : Nat) (hd : d ≤ 14) (hE : 1 ≤ nE) (hLG : 1 ≤ nL + nG)
    (hn : 21 ≤ nL + nG + nE) :
    (nL ^ 2 + 1) * (16 - d) + (nG ^ 2 + 1) * (16 - d) + (nE ^ 2 + 1) * (16 - (d + 1)) <
      ((nL + nG + nE) ^ 2 + 1) * (16 - d) := by
  obtain ⟨k, hk⟩ : ∃ k, 16 - d = k + 2 := ⟨14 - d, by omega⟩
  have hk' : 16 - (d + 1) = k + 1 := by omega
  rw [hk, hk']
  have h2 : 2 ≤ nE * (nL + nG) := by
    rcases Nat.lt_or_ge nE 2 with h | h
    · have : nE = 1 := by omega
      subst this
      omega
    · calc 2 = 2 * 1 := rfl
        _ ≤ nE * (nL + nG) := Nat.mul_le_mul h hLG
  have hsq : (nL + nG + nE) ^ 2 =
      nL ^ 2 + nG ^ 2 + nE ^ 2 + 2 * (nL * nG) + 2 * (nE * (nL + nG)) := by ring1
  have h4 : nL ^ 2 + nG ^ 2 + nE ^ 2 + 3 < (nL + nG + nE) ^ 2 + 1 := by omega
  have h5 : (nE ^ 2 + 1) * (k + 1) ≤ (nE ^ 2 + 1) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
  have h6 : (nL ^ 2 + nG ^ 2 + nE ^ 2 + 3) * (k + 2) < ((nL + nG + nE) ^ 2 + 1) * (k + 2) :=
    Nat.mul_lt_mul_of_pos_right h4 (by omega)
  have h7 : (nL ^ 2 + nG ^ 2 + nE ^ 2 + 3) * (k + 2) =
      (nL ^ 2 + 1) * (k + 2) + (nG ^ 2 + 1) * (k + 2) + (nE ^ 2 + 1) * (k + 2) := by ring1
  omega

/-- A place of a range inside `R` is a place of `R`. -/
theorem in_of_sub {R R' : Int × Int × Nat} {x : Nat} (h1 : R.1 ≤ R'.1) (h2 : R'.2.1 ≤ R.2.1)
    (hx : In R' x) : In R x := by
  unfold In at *
  omega

/-- One iteration for the range `lo .. hi` at the depth `d` taken off the stack, with `stack`
what is left of it: the Shell sort (`blocksort.c:649-653`), the range again one byte deeper
(`blocksort.c:691-694`), or the three ranges of a split (`blocksort.c:696-715`). It goes on in a
`Good` state with less weight on the stack, or stops, with the budget used up, in a state with
`Res`. -/
theorem rangeStep_spec {w block : ByteArray} {quadrant p0 : Array Nat} {loSt hiSt : Nat}
    {budget0 : Int} (hw : 10000 ≤ w.size) (hext : Ext w block) (hq : QuadOk w quadrant)
    (hsz0 : p0.size ≤ 900000) (hhiSt : hiSt < p0.size) (p : Array Nat) (budget : Int)
    (stack : Array (Int × Int × Nat)) (lo hi : Int) (d : Nat)
    (hI : Inv w p0 loSt hiSt budget0 p budget (stack.toList ++ [(lo, hi, d)])) :
    StepOk w p0 loSt hiSt budget0 (total stack.toList + weight (lo, hi, d))
      (rangeStep block quadrant w.size p budget stack lo hi d) := by
  have hR : RangeOk w loSt hiSt p (lo, hi, d) := hI.2.2.2.2.1 _ (by simp)
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := hR
  dsimp only at hr1 hr2 hr3 hr4 hr6
  have hpsz : p.size = p0.size := hI.1
  have hwpos : 0 < weight (lo, hi, d) := Nat.mul_pos (Nat.succ_pos _) (by dsimp only; omega)
  unfold rangeStep
  by_cases hsmall : (decide (hi - lo < 20) || decide (d > 14)) = true
  · rw [ite_of_true hsmall]
    have hss : (simpleSort p block quadrant w.size lo hi d budget).1.size = p.size ∧
        (simpleSort p block quadrant w.size lo hi d budget).1.Perm p ∧
        (∀ x, ¬ In (lo, hi, d) x →
          (simpleSort p block quadrant w.size lo hi d budget).1[x]! = p[x]!) ∧
        (∀ x, In (lo, hi, d) x → ∃ y, In (lo, hi, d) y ∧
          (simpleSort p block quadrant w.size lo hi d budget).1[x]! = p[y]!) ∧
        (simpleSort p block quadrant w.size lo hi d budget).2 ≤ budget ∧
        (0 ≤ (simpleSort p block quadrant w.size lo hi d budget).2 →
          ∀ x y, In (lo, hi, d) x → x < y → In (lo, hi, d) y →
            rot w (simpleSort p block quadrant w.size lo hi d budget).1[x]! ≤
              rot w (simpleSort p block quadrant w.size lo hi d budget).1[y]!) := by
      by_cases hem : hi < lo
      · rw [simpleSort_short p block quadrant w.size lo hi d budget (by omega)]
        refine ⟨rfl, Array.Perm.refl p, fun _ _ => rfl, fun x hx => ⟨x, hx, rfl⟩,
          Int.le_refl _, ?_⟩
        intro _ x y hx _ _
        have := in_mk.1 hx
        omega
      · obtain ⟨l, rfl⟩ : ∃ l : Nat, lo = l := ⟨lo.toNat, by omega⟩
        obtain ⟨h, rfl⟩ : ∃ h : Nat, hi = h := ⟨hi.toNat, by omega⟩
        have hss := Shell.simpleSort_spec w block quadrant p l h d budget hw hext hq hr4
          (by omega) (by omega) (by omega)
          ⟨fun r h1 h2 => hr5 r (in_mk.2 ⟨by omega, by omega⟩),
            fun r s h1 h2 h3 h4 => hr6 r s (in_mk.2 ⟨by omega, by omega⟩)
              (in_mk.2 ⟨by omega, by omega⟩)⟩
        dsimp only at hss
        obtain ⟨s1, s2, s3, s4, s5⟩ := hss
        have hsame := Fallback.Quick.sameIn_of_perm_frame p _ l h (by omega) s2 s3
        refine ⟨s1, s2, fun x hx => s3 x ?_, fun x hx => ?_, s4, fun hb x y hx hxy hy => ?_⟩
        · rw [in_mk] at hx
          omega
        · rw [in_mk] at hx
          obtain ⟨y, hy1, hy2, hy⟩ := hsame.1 x (by omega) (by omega)
          exact ⟨y, in_mk.2 ⟨by omega, by omega⟩, hy⟩
        · rw [in_mk] at hx hy
          exact s5 hb x y (by omega) (Nat.le_of_lt hxy) (by omega)
    generalize simpleSort p block quadrant w.size lo hi d budget = r at hss ⊢
    obtain ⟨p', b'⟩ := r
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hss
    dsimp only at s1 s2 s3 s4 s5 s6 ⊢
    by_cases hneg : b' < 0
    · rw [ite_of_true hneg]
      refine ⟨s1.trans hpsz, s2.trans hI.2.1, fun x hx => ?_, Int.le_trans s5 hI.2.2.2.1,
        fun h => absurd (show 0 ≤ b' from h) (by omega)⟩
      show p'[x]! = p0[x]!
      rw [s3 x (fun hc => by rw [in_mk] at hc; omega), hI.2.2.1 x hx]
    · rw [ite_of_false hneg]
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · have := inv_step (N := []) hI s1 s2 s3 s4 s5 (by simp) List.Pairwise.nil
          (fun x y hx hxy hy _ => s6 (by omega) x y hx hxy hy)
        simpa using this
      · show total stack.toList < total stack.toList + weight (lo, hi, d)
        omega
  · rw [ite_of_false hsmall]
    dsimp only
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hsmall
    obtain ⟨l, rfl⟩ : ∃ l : Nat, lo = l := ⟨lo.toNat, by omega⟩
    obtain ⟨h, rfl⟩ : ∃ h : Nat, hi = h := ⟨hi.toNat, by omega⟩
    have hmed := med_mem p (fun v => (block.get! (v + d)).toNat) l h (by omega)
    generalize med3 _ _ _ = med at hmed ⊢
    have hps := Partition.partition_spec p (fun v => (block.get! (v + d)).toNat) l h med
      (by omega) (by omega) hmed
    dsimp only at hps
    generalize partition p (fun v => (block.get! (v + d)).toNat) (l : Int) (h : Int) med = r
      at hps ⊢
    obtain ⟨q, unLo, ltLo, unHi, gtHi⟩ := r
    dsimp only at hps ⊢
    obtain ⟨⟨q1, q2, q3, q4, i1, i2, i3, i4, i5, iE, iL, iC, iD⟩, hu, hends⟩ := hps
    by_cases hall : gtHi < ltLo
    · rw [ite_of_true hall]
      have hwithin : ∀ x, In ((l : Int), (h : Int), d) x →
          ∃ y, In ((l : Int), (h : Int), d) y ∧ q[x]! = p[y]! := by
        intro x hx
        rw [in_mk] at hx
        obtain ⟨y, hy1, hy2, hy⟩ := q3.1 x (by omega) (by omega)
        exact ⟨y, in_mk.2 ⟨by omega, by omega⟩, hy⟩
      have hfit : ∀ x, In ((l : Int), (h : Int), d) x →
          q[x]! < w.size ∧ pre w d q[x]! = pre w d p[l]! := by
        intro x hx
        obtain ⟨y, hy, e⟩ := hwithin x hx
        rw [e]
        exact ⟨hr5 y hy, hr6 y l hy (in_mk.2 ⟨by omega, by omega⟩)⟩
      have hkey : ∀ x, In ((l : Int), (h : Int), d) x → (block.get! (q[x]! + d)).toNat = med := by
        intro x hx
        rw [in_mk] at hx
        by_cases hxl : (x : Int) < ltLo
        · exact iE x (by omega) hxl
        · exact iD x (by omega) (by omega)
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · show Inv w p0 loSt hiSt budget0 q budget (stack.push ((l : Int), (h : Int), d + 1)).toList
        rw [Array.toList_push]
        refine inv_step hI q1 q2 (fun x hx => q4 x ?_) hwithin (Int.le_refl _) ?_
          (List.pairwise_singleton _ _) ?_
        · rw [in_mk] at hx
          omega
        · intro R' hR'
          rw [List.mem_singleton] at hR'
          subst hR'
          refine ⟨⟨hr1, hr2, hr3, by dsimp only; omega, fun x hx => (hfit x hx).1,
            fun x y hx hy => ?_⟩, Int.le_refl _, Int.le_refl _⟩
          exact pre_succ_of_key hext (hfit x hx).1 (hfit y hy).1 hr4
            ((hfit x hx).2.trans (hfit y hy).2.symm) ((hkey x hx).trans (hkey y hy).symm)
        · intro x y hx hxy hy hn
          exact absurd ⟨hx, hy⟩ (hn _ (List.mem_singleton_self _))
      · show total (stack.push ((l : Int), (h : Int), d + 1)).toList <
          total stack.toList + weight ((l : Int), (h : Int), d)
        rw [Array.toList_push, total_append, total_single]
        unfold weight
        dsimp only
        have hk : 16 - (d + 1) < 16 - d := by omega
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hk (Nat.succ_pos _)) _
    · rw [ite_of_false hall]
      have hlay := Partition.layout q (fun v => (block.get! (v + d)).toNat) l h med unLo ltLo
        unHi gtHi (by omega) i1 i2 hu i4 (by omega) i5 iE iL iC iD
      generalize swaps q (l : Int) (h : Int) unLo ltLo unHi gtHi = q' at hlay ⊢
      obtain ⟨y1, y2, y3, y4, yA, yM, yB⟩ := hlay
      have hsame := q3.trans y3
      have hwithin : ∀ x, In ((l : Int), (h : Int), d) x →
          ∃ y, In ((l : Int), (h : Int), d) y ∧ q'[x]! = p[y]! := by
        intro x hx
        rw [in_mk] at hx
        obtain ⟨y, hy1, hy2, hy⟩ := hsame.1 x (by omega) (by omega)
        exact ⟨y, in_mk.2 ⟨by omega, by omega⟩, hy⟩
      have hfit : ∀ x, In ((l : Int), (h : Int), d) x →
          q'[x]! < w.size ∧ pre w d q'[x]! = pre w d p[l]! := by
        intro x hx
        obtain ⟨y, hy, e⟩ := hwithin x hx
        rw [e]
        exact ⟨hr5 y hy, hr6 y l hy (in_mk.2 ⟨by omega, by omega⟩)⟩
      refine finish_cases q' budget stack _ _ _
        (StepOk w p0 loSt hiSt budget0 (total stack.toList + weight ((l : Int), (h : Int), d))) ?_
      intro L hL
      have hmem : ∀ R', R' ∈ L → R' = ((l : Int), (l : Int) + unLo - ltLo - 1, d) ∨
          R' = ((h : Int) - (gtHi - unHi) + 1, (h : Int), d) ∨
          R' = ((l : Int) + unLo - ltLo - 1 + 1, (h : Int) - (gtHi - unHi) + 1 - 1, d + 1) := by
        intro R' hR'
        simpa using hL.mem_iff.1 hR'
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · show Inv w p0 loSt hiSt budget0 q' budget (stack.toList ++ L)
        refine inv_step hI (y1.trans q1) (y2.trans q2) (fun x hx => ?_) hwithin (Int.le_refl _)
          ?_ ?_ ?_
        · rw [in_mk] at hx
          rw [y4 x (by omega), q4 x (by omega)]
        · intro R' hR'
          rcases hmem R' hR' with rfl | rfl | rfl
          · -- the entries below `med`
            refine ⟨⟨hr1, by dsimp only; omega, by dsimp only; omega, hr4, fun x hx => ?_,
              fun x y hx hy => ?_⟩, Int.le_refl _, by dsimp only; omega⟩
            · exact (hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)).1
            · exact (hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)).2.trans
                (hfit y (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hy)).2.symm
          · -- the entries above `med`
            refine ⟨⟨by dsimp only; omega, by dsimp only; omega, hr3, hr4, fun x hx => ?_,
              fun x y hx hy => ?_⟩, by dsimp only; omega, Int.le_refl _⟩
            · exact (hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)).1
            · exact (hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)).2.trans
                (hfit y (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hy)).2.symm
          · -- the entries with the byte `med`, one byte deeper
            refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              by dsimp only; omega, fun x hx => ?_, fun x y hx hy => ?_⟩, by dsimp only; omega,
              by dsimp only; omega⟩
            · exact (hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)).1
            · have hx' := in_mk.1 hx
              have hy' := in_mk.1 hy
              have hfx := hfit x (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hx)
              have hfy := hfit y (in_of_sub (by dsimp only; omega) (by dsimp only; omega) hy)
              have kx : (block.get! (q'[x]! + d)).toNat = med := yM x (by omega) (by omega)
              have ky : (block.get! (q'[y]! + d)).toNat = med := yM y (by omega) (by omega)
              exact pre_succ_of_key hext hfx.1 hfy.1 hr4 (hfx.2.trans hfy.2.symm)
                (kx.trans ky.symm)
        · refine (List.Perm.pairwise_iff Apart.symm hL).2 ?_
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
          unfold Apart
          dsimp only
          omega
        · intro x y hx hxy hy hn
          have hna : ¬ (In ((l : Int), (l : Int) + unLo - ltLo - 1, d) x ∧
              In ((l : Int), (l : Int) + unLo - ltLo - 1, d) y) := hn _ (hL.mem_iff.2 (by simp))
          have hnb : ¬ (In ((h : Int) - (gtHi - unHi) + 1, (h : Int), d) x ∧
              In ((h : Int) - (gtHi - unHi) + 1, (h : Int), d) y) := hn _ (hL.mem_iff.2 (by simp))
          have hnc : ¬ (In ((l : Int) + unLo - ltLo - 1 + 1, (h : Int) - (gtHi - unHi) + 1 - 1,
              d + 1) x ∧ In ((l : Int) + unLo - ltLo - 1 + 1, (h : Int) - (gtHi - unHi) + 1 - 1,
              d + 1) y) := hn _ (hL.mem_iff.2 (by simp))
          have hux := hfit x hx
          have huy := hfit y hy
          have hpre := hux.2.trans huy.2.symm
          rw [in_mk] at hx hy
          by_cases hxA : (x : Int) < (l : Int) + (unLo - ltLo)
          · have kx : (block.get! (q'[x]! + d)).toNat < med := yA x (by omega) hxA
            by_cases hyA : (y : Int) < (l : Int) + (unLo - ltLo)
            · exact absurd ⟨in_mk.2 ⟨by omega, by omega⟩, in_mk.2 ⟨by omega, by omega⟩⟩ hna
            · have ky : med ≤ (block.get! (q'[y]! + d)).toNat := by
                by_cases hyB : (h : Int) - (gtHi - unHi) < (y : Int)
                · exact Nat.le_of_lt (yB y hyB (by omega))
                · exact Nat.le_of_eq (yM y (by omega) (by omega)).symm
              exact rot_le_of_key hext hux.1 huy.1 hr4 hpre (by omega)
          · by_cases hxB : (h : Int) - (gtHi - unHi) < (x : Int)
            · exact absurd ⟨in_mk.2 ⟨by omega, by omega⟩, in_mk.2 ⟨by omega, by omega⟩⟩ hnb
            · have kx : (block.get! (q'[x]! + d)).toNat = med := yM x (by omega) (by omega)
              by_cases hyB : (h : Int) - (gtHi - unHi) < (y : Int)
              · have ky : med < (block.get! (q'[y]! + d)).toNat := yB y hyB (by omega)
                exact rot_le_of_key hext hux.1 huy.1 hr4 hpre (by omega)
              · exact absurd ⟨in_mk.2 ⟨by omega, by omega⟩, in_mk.2 ⟨by omega, by omega⟩⟩ hnc
      · show total (stack.toList ++ L) < total stack.toList + weight ((l : Int), (h : Int), d)
        have hLw : total L = weight ((l : Int), (l : Int) + unLo - ltLo - 1, d) +
            weight ((h : Int) - (gtHi - unHi) + 1, (h : Int), d) +
            weight ((l : Int) + unLo - ltLo - 1 + 1, (h : Int) - (gtHi - unHi) + 1 - 1, d + 1) := by
          unfold total
          rw [(hL.map weight).sum_nat]
          simp [Nat.add_assoc]
        rw [total_append, hLw]
        have key := weight3 (unLo - ltLo).toNat (gtHi - unHi).toNat
          ((h : Int) - (gtHi - unHi) + 1 - 1 + 1 - ((l : Int) + unLo - ltLo - 1 + 1)).toNat d
          hsmall.2 (by omega) (by omega) (by omega)
        have e : ((h : Int) + 1 - l).toNat = (unLo - ltLo).toNat + (gtHi - unHi).toNat +
            ((h : Int) - (gtHi - unHi) + 1 - 1 + 1 - ((l : Int) + unLo - ltLo - 1 + 1)).toNat := by
          omega
        have ea : ((l : Int) + unLo - ltLo - 1 + 1 - l).toNat = (unLo - ltLo).toNat := by omega
        have eb : ((h : Int) + 1 - ((h : Int) - (gtHi - unHi) + 1)).toNat =
            (gtHi - unHi).toNat := by
          omega
        unfold weight
        dsimp only
        rw [e, ea, eb]
        omega

/-! ### The loop -/

/-- One iteration of the loop of `quickSort`: the last range is taken off the stack and
`rangeStep` does its part, or the loop ends with no range left and the rotations in order. -/
theorem body_spec {w block : ByteArray} {quadrant p0 : Array Nat} {loSt hiSt : Nat}
    {budget0 : Int} (hw : 10000 ≤ w.size) (hext : Ext w block) (hq : QuadOk w quadrant)
    (hsz0 : p0.size ≤ 900000) (hhiSt : hiSt < p0.size) (s : State)
    (hs : Good w p0 loSt hiSt budget0 s) :
    StepOk w p0 loSt hiSt budget0 (total s.2.2.2.toList) (body block quadrant w.size () s) := by
  obtain ⟨e, p, budget, stack⟩ := s
  obtain ⟨he, hI⟩ := hs
  dsimp only at he hI ⊢
  subst he
  unfold body
  dsimp only
  by_cases hne : stack.isEmpty = true
  · rw [ite_of_false (by simp [hne])]
    have hnil : stack.toList = [] := by simpa using hne
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI
    refine ⟨h1, h2, h3, h4, fun _ x y hx hxy hy => ?_⟩
    rcases Nat.lt_or_ge x y with hlt | hge
    · exact h7 x y hx hlt (by omega) (by rw [hnil]; simp)
    · obtain rfl : x = y := by omega
      exact le_refl _
  · have hne' : stack.isEmpty = false := by simpa using hne
    rw [ite_of_true (by simp [hne'])]
    have hpb := toList_pop_back stack hne'
    rw [hpb] at hI
    have hm : total stack.toList = total stack.pop.toList +
        weight (stack.back!.1, stack.back!.2.1, stack.back!.2.2) := by
      rw [hpb, total_append, total_single]
    rw [hm]
    exact rangeStep_spec hw hext hq hsz0 hhiSt p budget stack.pop _ _ _ hI

/-- The loop of `quickSort` from the stack that holds the range `lo .. hi` at the depth `d` ends
in a state with `Res`. -/
theorem loop_spec {w block : ByteArray} {quadrant p : Array Nat} {lo hi d : Nat} {budget : Int}
    (hw : 10000 ≤ w.size) (hext : Ext w block) (hq : QuadOk w quadrant) (hd : d ≤ 15)
    (hlohi : lo ≤ hi) (hhi : hi < p.size) (hsz : p.size ≤ 900000)
    (hagree : Agree w p lo (hi + 1) d) :
    Res w p lo hi budget (loop block quadrant w.size p lo hi d budget) := by
  have hinit : Good w p lo hi budget
      ((none, p, budget, #[((lo : Int), (hi : Int), d)]) : State) := by
    refine ⟨rfl, rfl, Array.Perm.refl p, fun _ _ => rfl, Int.le_refl _, ?_,
      List.pairwise_singleton _ _, ?_⟩
    · intro R hR
      have hR' : R = ((lo : Int), (hi : Int), d) := by simpa using hR
      subst hR'
      refine ⟨Int.le_refl _, by dsimp only; omega, Int.le_refl _, hd, fun x hx => ?_,
        fun x y hx hy => ?_⟩
      · rw [in_mk] at hx
        exact hagree.1 x (by omega) (by omega)
      · rw [in_mk] at hx hy
        exact hagree.2 x y (by omega) (by omega) (by omega) (by omega)
    · intro x y hx hxy hy hn
      exact (hn ((lo : Int), (hi : Int), d) (by simp)
        ⟨in_mk.2 ⟨by omega, by omega⟩, in_mk.2 ⟨by omega, by omega⟩⟩).elim
  unfold loop
  refine forIn_loop_rel (Good w p lo hi budget) (fun _ s => Res w p lo hi budget s)
    (fun s : State => total s.2.2.2.toList) (body block quadrant w.size) ?_ ?_ _ hinit
  · intro b v hb hv
    have := body_spec hw hext hq hsz hhi b hb
    rw [hv] at this
    exact this
  · intro b v hb hv
    have := body_spec hw hext hq hsz hhi b hb
    rw [hv] at this
    exact ⟨this.1, this.2, fun _ h => h⟩

/-- `mainQSort3` (`blocksort.c:620-717`) rearranges the places `lo .. hi` only, and if the budget
is not used up they are in order. -/
theorem quickSort_spec : QuickSortSpec := by
  intro w block quadrant p lo hi d budget hw hext hq hd hlohi hhi hsz hagree
  dsimp only
  rw [quick_eq, quick_eq_getD]
  exact loop_spec hw hext hq hd hlohi hhi hsz hagree

end Bzip2.Proofs.Compress.MainSort.Quick
