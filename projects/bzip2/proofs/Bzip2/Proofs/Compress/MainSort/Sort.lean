import Bzip2.Proofs.Compress.Exact
import Bzip2.Proofs.Compress.Fallback.Sort
import Bzip2.Proofs.Compress.MainSort.Basic
import Bzip2.Proofs.Compress.MainSort.Buckets
import Bzip2.Proofs.Compress.MainSort.Gt
import Bzip2.Proofs.Compress.MainSort.Order
import Bzip2.Proofs.Compress.MainSort.Quadrant
import Bzip2.Proofs.Compress.MainSort.Radix
import Bzip2.Proofs.Compress.MainSort.Rot

/-!
# The main sort sorts the rotations, given its parts

The loop over the big buckets of `mainSort` (`blocksort.c:868-1006`, `Model.mainLoop`) put
together from what its parts are proved to do: `mainSortSorts_of_parts` shows
`Exact.MainSortSorts`, that `MainSort.sort?` lists the rotations of a block of 10000 to 900000
bytes in order whenever it does not give up, from `QuickSortSpec` (`mainQSort3` on a small
bucket, proved in `MainSort.Quick`), `Step2Spec` (the scan of step 2, proved in `MainSort.Step2`),
and from the radix pass (`Radix.radix_spec`, `Radix.ext_extend`), the order of the big buckets
(`Order.order_spec`) and step 3 (`Quadrant.step3_spec`).

* `Step1Inv`, `step1_spec`: step 1 for the big bucket `ss` (`blocksort.c:886-907`) sorts each
  small bucket `[ss, j]`, `j ≠ ss`, that is not marked done and has two places or more, with
  `quickSort` from the depth 2, and marks every `[ss, j]` done (`blocksort.c:905`); it ends
  early when the budget is used up (`blocksort.c:902`). Afterwards every `[ss, j]`, `j ≠ ss`,
  is in order (the ones marked done must be in order before), and only the places of the ones
  that were not marked done have changed.
* `markSmall_spec`: the small buckets `[c, ss]` are marked done (`blocksort.c:946`).
* `MainInv`, `main_step`, `mainLoop_spec`: after `oi` big buckets the ones done are the first `oi`
  of the order, each of them is in order, and so is each small bucket `[c, j]` of a `j` done; a
  small bucket `[c, j]` is marked done exactly when `c` or `j` is done. Step 2 for `ss`
  (`blocksort.c:918-935`) orders the big bucket `ss` and the small buckets `[c, ss]`; neither
  step 1 nor step 2 changes a place of a bucket that is in order already: step 1 writes to the
  `[ss, j]` not marked done, step 2 to the `[c, ss]` of the `c` not done.
* `sorted_of_mainInv`, `mainSortSorts_of_parts`: after the 256 big buckets every big bucket is in
  order, and the rotation map holds the big buckets in the order of their byte (`KeySorted`),
  so the whole map is in order, which is `Exact.SortsRotations` as for the fallback sort
  (`Fallback.Sort.key_rotation`).

Choices: `omega` is kept away from goals with two bounds like `count[ss * 256 + j]!` and
`count[ss * 256 + j + 1]!`: telling the two atoms apart unfolds the product by 256 deep enough to
reach the recursion limit. The arithmetic it would do there is in small lemmas on plain numbers
(`range_facts`, `idx_lt`, `idx_ne` and the like), applied to the bounds.
-/

namespace Bzip2.Proofs.Compress.MainSort.Sort

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Bwt.Prefixes (pre)
open Bzip2.Proofs.Huffman.Loops (getElem!_set! ite_of_true ite_of_false)
open Bzip2.Proofs.Compress.Fallback.Marks (isPerm_of_toList_perm)
open private quickSort from Bzip2.Oracle.Compress.MainSort

variable {w : ByteArray} {count p q p0 : Array Nat}

/-! ### Ranges in order -/

/-- A range in order stays in order if its places hold what they held. -/
theorem SortedIn.congr {a b : Nat} (h : SortedIn w p a b)
    (hq : ∀ x, a ≤ x → x < b → q[x]! = p[x]!) : SortedIn w q a b := by
  intro r s hr hrs hs
  rw [hq r hr (by omega), hq s (by omega) hs]
  exact h r s hr hrs hs

/-- A range of at most one place is in order. -/
theorem sortedIn_of_le {a b : Nat} (h : b ≤ a + 1) : SortedIn w p a b := by
  intro r s hr hrs hs
  obtain rfl : r = s := by omega
  exact le_refl _

/-! ### Arithmetic on the bounds -/

/-- The bounds `quickSort` gets for a bucket of two places or more: the first and the last
place. -/
theorem range_facts {lo hi n : Nat} (hle : hi ≤ n) (hcnt : hi - 1 > lo) :
    lo ≤ hi - 1 ∧ hi - 1 < n ∧ hi - 1 + 1 = hi := by omega

/-- A place outside the bounds `lo ≤ x < hi` is outside `lo ≤ x ≤ hi - 1`, if `lo < hi`. -/
theorem outside_of_not_mem {lo hi x : Nat} (hlt : lo < hi) (h : ¬ (lo ≤ x ∧ x < hi)) :
    x < lo ∨ hi - 1 < x := by omega

/-- A place below `lo` or from `hi` on is outside `lo ≤ x ≤ hi - 1`, if `lo < hi`. -/
theorem outside_of_or {lo hi x : Nat} (hlt : lo < hi) (h : x < lo ∨ hi ≤ x) :
    x < lo ∨ hi - 1 < x := by omega

/-- A bucket of at most one place. -/
theorem le_add_one_of_not_gt {lo hi : Nat} (h : ¬ hi - 1 > lo) : hi ≤ lo + 1 := by omega

/-- The index of the small bucket `[c, j]`. -/
theorem idx_lt {c j : Nat} (hc : c < 256) (hj : j < 256) : c * 256 + j < 65536 := by omega

/-- The small buckets `[c, j]` and `[c', j']` are different if `j ≠ j'`. -/
theorem idx_ne {c c' j j' : Nat} (hj : j < 256) (hj' : j' < 256) (h : j ≠ j') :
    c * 256 + j ≠ c' * 256 + j' := by omega

/-- The small buckets `[c, j]` and `[c', j']` are different if `c ≠ c'`. -/
theorem idx_ne_of_ne {c c' j j' : Nat} (hj : j < 256) (hj' : j' < 256) (h : c ≠ c') :
    c * 256 + j ≠ c' * 256 + j' := by omega

/-- The big bucket of the small bucket `[c, j]` is `c`. -/
theorem idx_div {c j : Nat} (hj : j < 256) : (c * 256 + j) / 256 = c := by omega

/-- The second byte of the small bucket `[c, j]` is `j`. -/
theorem idx_mod {c j : Nat} (hj : j < 256) : (c * 256 + j) % 256 = j := by omega

/-- The end of the big bucket `c` is a bound of the table. -/
theorem big_le {c : Nat} (hc : c < 256) : (c + 1) * 256 ≤ 65536 := by omega

/-! ### The buckets -/

/-- The places of two different buckets are different. -/
theorem bucket_disjoint (hc : Counts w count) {ce ce' x : Nat} (hce : ce < 65536)
    (hce' : ce' < 65536) (hne : ce ≠ ce') (h : count[ce]! ≤ x ∧ x < count[ce + 1]!) :
    ¬ (count[ce']! ≤ x ∧ x < count[ce' + 1]!) := by
  intro h'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hm := counts_mono hc (a := ce + 1) (b := ce') hlt (by omega)
    exact absurd (lt_of_lt_of_le h.2 hm) (not_lt.2 h'.1)
  · have hm := counts_mono hc (a := ce' + 1) (b := ce) hlt (by omega)
    exact absurd (lt_of_lt_of_le h'.2 hm) (not_lt.2 h.1)

/-- The places of a small bucket `[c, j]` are places of the big bucket `c`. -/
theorem mem_big_of_mem_small (hc : Counts w count) {c j x : Nat} (hc256 : c < 256)
    (hj : j < 256) (h : count[c * 256 + j]! ≤ x ∧ x < count[c * 256 + j + 1]!) :
    count[c * 256]! ≤ x ∧ x < count[(c + 1) * 256]! := by
  have h1 := counts_big_le hc hc256 (e := j) (by omega)
  have h2 := counts_big_le hc hc256 (e := j + 1) (by omega)
  rw [← Nat.add_assoc] at h2
  exact ⟨le_trans h1.1 h.1, lt_of_lt_of_le h.2 h2.2⟩

/-- A place of the big bucket `c` is a place of none of the small buckets `[c', j]` of another
big bucket. -/
theorem not_mem_small_of_mem_big (hc : Counts w count) {c c' j x : Nat} (hc256 : c < 256)
    (hc' : c' < 256) (hj : j < 256) (hne : c ≠ c')
    (h : count[c * 256]! ≤ x ∧ x < count[(c + 1) * 256]!) :
    ¬ (count[c' * 256 + j]! ≤ x ∧ x < count[c' * 256 + j + 1]!) := by
  intro h'
  have hb := mem_big_of_mem_small hc hc' hj h'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hm := counts_mono hc (a := (c + 1) * 256) (b := c' * 256)
      (Nat.mul_le_mul_right 256 hlt) (by omega)
    exact absurd (lt_of_lt_of_le h.2 hm) (not_lt.2 hb.1)
  · have hm := counts_mono hc (a := (c' + 1) * 256) (b := c * 256)
      (Nat.mul_le_mul_right 256 hlt) (by omega)
    exact absurd (lt_of_lt_of_le hb.2 hm) (not_lt.2 h.1)

/-! ### Step 1 -/

/-- What step 1 for the big bucket `ss` has done after the small buckets `[ss, j']`, `j' < j`, if
the budget is not used up: the rotation map is `KeySorted`, the small buckets `[ss, j']` are
marked done and in order, the budget is not negative, and the places outside the small buckets
`[ss, j']` that were not done are as they were. -/
structure Step1Inv (w : ByteArray) (count p0 : Array Nat) (sd0 : Array Bool) (ss j : Nat)
    (s : Model.Step1State) : Prop where
  /-- no early exit -/
  exit : s.1 = none
  /-- the rotation map lists the rotations in the order of their buckets -/
  keySorted : KeySorted w s.2.1
  /-- the table of the small buckets done has its size -/
  sdSize : s.2.2.1.size = 65536
  /-- the small buckets `[ss, j']`, `j' < j`, `j' ≠ ss`, are marked done -/
  sd : ∀ x, x < 65536 →
    s.2.2.1[x]! = if x / 256 = ss ∧ x % 256 < j ∧ x % 256 ≠ ss then true else sd0[x]!
  /-- the budget is not used up -/
  budget : 0 ≤ s.2.2.2
  /-- the small buckets `[ss, j']`, `j' < j`, `j' ≠ ss`, are in order -/
  sorted : ∀ j', j' < j → j' ≠ ss →
    SortedIn w s.2.1 count[ss * 256 + j']! count[ss * 256 + j' + 1]!
  /-- the places outside the small buckets `[ss, j']`, `j' < j`, that were not done are as they
  were -/
  frame : ∀ x, (∀ j', j' < j → j' ≠ ss → sd0[ss * 256 + j']! = false →
    ¬ (count[ss * 256 + j']! ≤ x ∧ x < count[ss * 256 + j' + 1]!)) → s.2.1[x]! = p0[x]!

/-- The step for `j = ss`, which step 1 skips. -/
theorem Step1Inv.self {sd0 : Array Bool} {ss j : Nat} {s : Model.Step1State}
    (h : Step1Inv w count p0 sd0 ss j s) (hjs : j = ss) :
    Step1Inv w count p0 sd0 ss (j + 1) (none, s.2.1, s.2.2.1, s.2.2.2) := by
  subst hjs
  refine ⟨rfl, h.keySorted, h.sdSize, fun x hx => ?_, h.budget,
    fun j' hj' hne => h.sorted j' (by omega) hne,
    fun x hx => h.frame x fun j' hj' hne => hx j' (by omega) hne⟩
  show s.2.2.1[x]! = _
  rw [h.sd x hx]
  by_cases hcnd : x / 256 = j ∧ x % 256 < j ∧ x % 256 ≠ j
  · rw [ite_of_true hcnd, ite_of_true (by omega)]
  · rw [ite_of_false hcnd, ite_of_false (by omega)]

/-- The step for a small bucket `[ss, j]`, `j ≠ ss`: if the rotation map `p'` after it is
`KeySorted`, holds the bucket in order, differs from the one before only inside the bucket, and
not at all if the bucket was done, the invariant holds for `j + 1`. -/
theorem Step1Inv.next (hc : Counts w count) {sd0 : Array Bool} {ss j : Nat} {s : Model.Step1State}
    (h : Step1Inv w count p0 sd0 ss j s) (hss : ss < 256) (hj : j < 256) (hjs : j ≠ ss)
    {p' : Array Nat} {b' : Int} (hks : KeySorted w p') (hb : 0 ≤ b')
    (hsorted : SortedIn w p' count[ss * 256 + j]! count[ss * 256 + j + 1]!)
    (hout : ∀ x, ¬ (count[ss * 256 + j]! ≤ x ∧ x < count[ss * 256 + j + 1]!) →
      p'[x]! = s.2.1[x]!)
    (hdone : sd0[ss * 256 + j]! = true → p' = s.2.1) :
    Step1Inv w count p0 sd0 ss (j + 1) (none, p', s.2.2.1.set! (ss * 256 + j) true, b') := by
  refine ⟨rfl, hks, by simp [h.sdSize], fun x hx => ?_, hb, fun j' hj' hne => ?_, fun x hx => ?_⟩
  · show (s.2.2.1.set! (ss * 256 + j) true)[x]! = _
    rw [getElem!_set!, h.sd x hx]
    by_cases hxe : x = ss * 256 + j
    · subst hxe
      rw [ite_of_true ⟨rfl, by rw [h.sdSize]; omega⟩, ite_of_true (by omega)]
    · rw [ite_of_false (fun h' => hxe h'.1.symm)]
      by_cases hcnd : x / 256 = ss ∧ x % 256 < j ∧ x % 256 ≠ ss
      · rw [ite_of_true hcnd, ite_of_true (by omega)]
      · rw [ite_of_false hcnd, ite_of_false (by omega)]
  · show SortedIn w p' _ _
    by_cases hjj : j' = j
    · subst hjj
      exact hsorted
    · refine SortedIn.congr (h.sorted j' (by omega) hne) fun x hx1 hx2 => hout x ?_
      exact bucket_disjoint hc (idx_lt hss (by omega)) (idx_lt hss hj) (idx_ne (by omega) hj hjj)
        ⟨hx1, hx2⟩
  · show p'[x]! = p0[x]!
    cases hd : sd0[ss * 256 + j]!
    · rw [hout x (hx j (by omega) hjs hd)]
      exact h.frame x fun j' hj' hne hd' => hx j' (by omega) hne hd'
    · rw [hdone hd]
      exact h.frame x fun j' hj' hne hd' => hx j' (by omega) hne hd'

/-- Step 1 for the big bucket `ss` (`blocksort.c:886-907`) either ends early, with the budget used
up, or leaves `Step1Inv` for all the small buckets `[ss, j]`. The small buckets marked done must
be in order already. -/
theorem step1_spec (hQ : QuickSortSpec) {block : ByteArray} {quadrant : Array Nat}
    {sd0 : Array Bool} {ss : Nat} {budget : Int} (hw : 10000 ≤ w.size) (hmax : w.size ≤ 900000)
    (hext : Ext w block) (hq : QuadOk w quadrant) (hc : Counts w count) (hp : KeySorted w p0)
    (hss : ss < 256) (hsd : sd0.size = 65536) (hb : 0 ≤ budget)
    (hsd0 : ∀ j, j < 256 → sd0[ss * 256 + j]! = true →
      SortedIn w p0 count[ss * 256 + j]! count[ss * 256 + j + 1]!) :
    Step1Inv w count p0 sd0 ss 256 (Model.step1 block quadrant count w.size ss p0 sd0 budget) ∨
      ∃ i, i < 256 ∧ (Model.step1 block quadrant count w.size ss p0 sd0 budget).1 = some none := by
  unfold Model.step1
  refine Gt.forIn_range_exit _ (Step1Inv w count p0 sd0 ss) (fun _ s => s.1 = some none) 256
    (fun j s hj h => ?_) _ ⟨rfl, hp, hsd, fun x hx => ?_, hb,
      fun j' hj' => absurd hj' (Nat.not_lt_zero _), fun x _ => rfl⟩
  · dsimp only
    by_cases hjs : j = ss
    · rw [ite_of_false (by simp [hjs])]
      exact Or.inl ⟨_, rfl, h.self hjs⟩
    rw [ite_of_true (by simp [hjs])]
    have hsdj : s.2.2.1[ss * 256 + j]! = sd0[ss * 256 + j]! := by
      rw [h.sd _ (idx_lt hss hj), ite_of_false (by omega)]
    have hidx := idx_lt hss hj
    have hle : count[ss * 256 + j + 1]! ≤ w.size := counts_le hc hidx
    have hsize : s.2.1.size = w.size := h.keySorted.1
    cases hd : sd0[ss * 256 + j]!
    · rw [ite_of_true (by simp [hsdj, hd])]
      by_cases hcnt : count[ss * 256 + j + 1]! - 1 > count[ss * 256 + j]!
      · rw [ite_of_true hcnt]
        obtain ⟨hlohi, hhin, e⟩ := range_facts hle hcnt
        have hag := agree_bucket hc h.keySorted hidx
        rw [← e] at hag
        obtain ⟨hrsz, hrperm, hrout, hrb, hrsorted⟩ := hQ w block quadrant s.2.1
          count[ss * 256 + j]! (count[ss * 256 + j + 1]! - 1) 2 s.2.2.2 hw hext hq (by omega)
          hlohi (hsize ▸ hhin) (hsize ▸ hmax) hag
        rw [e] at hrsorted
        have hlt : count[ss * 256 + j]! < count[ss * 256 + j + 1]! := by
          rw [← e]; exact Nat.lt_succ_of_le hlohi
        by_cases hneg : (quickSort s.2.1 block quadrant w.size count[ss * 256 + j]!
            (count[ss * 256 + j + 1]! - 1) 2 s.2.2.2).2 < 0
        · rw [ite_of_true hneg]
          exact Or.inr ⟨_, rfl, rfl⟩
        · rw [ite_of_false hneg]
          refine Or.inl ⟨_, rfl, h.next hc hss hj hjs ?_ (Int.le_of_not_gt hneg)
            (hrsorted (Int.le_of_not_gt hneg)) (fun x hx => hrout x (outside_of_not_mem hlt hx))
            (fun h' => by simp [hd] at h')⟩
          exact keySorted_of_perm_outside hc h.keySorted hidx hrperm
            fun x hx => hrout x (outside_of_or hlt hx)
      · rw [ite_of_false hcnt]
        exact Or.inl ⟨_, rfl, h.next hc hss hj hjs h.keySorted h.budget
          (sortedIn_of_le (le_add_one_of_not_gt hcnt)) (fun x _ => rfl) (fun _ => rfl)⟩
    · rw [ite_of_false (by simp [hsdj, hd])]
      refine Or.inl ⟨_, rfl, h.next hc hss hj hjs h.keySorted h.budget ?_ (fun x _ => rfl)
        (fun _ => rfl)⟩
      exact SortedIn.congr (hsd0 j hj hd) fun x hx1 hx2 => h.frame x fun j' hj' hne _ =>
        bucket_disjoint hc hidx (idx_lt hss (by omega)) (idx_ne hj (by omega) (by omega))
          ⟨hx1, hx2⟩
  · show sd0[x]! = _
    rw [ite_of_false (by omega)]

/-! ### Marking the small buckets `[c, ss]` -/

/-- `markSmall` (`blocksort.c:946`) marks the small buckets `[c, ss]` done, for every `c`. -/
theorem markSmall_spec {sd : Array Bool} {ss : Nat} (hsd : sd.size = 65536) (hss : ss < 256) :
    (Model.markSmall sd ss).size = 65536 ∧ ∀ x, x < 65536 →
      ((Model.markSmall sd ss)[x]! = true ↔ sd[x]! = true ∨ x % 256 = ss) := by
  have hstep : ∀ c (t : Array Bool), c < 256 →
      (t.size = 65536 ∧ ∀ x, x < 65536 →
        (t[x]! = true ↔ sd[x]! = true ∨ (x % 256 = ss ∧ x / 256 < c))) →
      ∃ t', (pure (ForInStep.yield (t.set! (c * 256 + ss) true)) : Id (ForInStep (Array Bool))) =
          .yield t' ∧ (t'.size = 65536 ∧ ∀ x, x < 65536 →
            (t'[x]! = true ↔ sd[x]! = true ∨ (x % 256 = ss ∧ x / 256 < c + 1))) := by
    intro c t hc hI
    refine ⟨_, rfl, by simp [hI.1], fun x hx => ?_⟩
    rw [getElem!_set!, hI.1]
    by_cases hxe : x = c * 256 + ss
    · rw [ite_of_true ⟨hxe.symm, by omega⟩]
      exact ⟨fun _ => Or.inr ⟨by omega, by omega⟩, fun _ => rfl⟩
    · rw [ite_of_false (fun h' => hxe h'.1.symm), hI.2 x hx]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        exacts [Or.inl h, Or.inr ⟨h1, by omega⟩]
      · rintro (h | ⟨h1, h2⟩)
        exacts [Or.inl h, Or.inr ⟨h1, by omega⟩]
  have key : (Model.markSmall sd ss).size = 65536 ∧ ∀ x, x < 65536 →
      ((Model.markSmall sd ss)[x]! = true ↔ sd[x]! = true ∨ (x % 256 = ss ∧ x / 256 < 256)) :=
    Fallback.Arrays.forIn_range_inv
      (fun c (t : Array Bool) => (pure (ForInStep.yield (t.set! (c * 256 + ss) true)) :
        Id (ForInStep (Array Bool))))
      (fun c t => t.size = 65536 ∧ ∀ x, x < 65536 →
        (t[x]! = true ↔ sd[x]! = true ∨ (x % 256 = ss ∧ x / 256 < c))) 256 hstep sd
      ⟨hsd, fun x _ => by simp⟩
  refine ⟨key.1, fun x hx => ?_⟩
  rw [key.2 x hx]
  exact ⟨fun h => h.imp id And.left, fun h => h.imp id fun h' => ⟨h', by omega⟩⟩

/-! ### The loop over the big buckets -/

/-- What the loop over the big buckets (`blocksort.c:868-1006`) keeps after `oi` of them, in the
order `order`, if the budget is not used up: the quadrant values are `QuadOk` and the rotation
map `KeySorted`; the big buckets done are the first `oi` of the order; a small bucket `[c, j]` is
marked done exactly if the big bucket `c` or `j` is done; the budget is not negative; and the big
buckets done, and the small buckets `[c, j]` of every done `j`, are in order. -/
structure MainInv (w : ByteArray) (count order : Array Nat) (oi : Nat) (s : Model.MainState) :
    Prop where
  /-- no early exit -/
  exit : s.1 = none
  /-- the quadrant values are right -/
  quad : QuadOk w s.2.1
  /-- the rotation map lists the rotations in the order of their buckets -/
  keySorted : KeySorted w s.2.2.1
  /-- the table of the big buckets done has its size -/
  bigSize : s.2.2.2.1.size = 256
  /-- the big buckets done are the first `oi` of the order -/
  big : ∀ c, c < 256 → (s.2.2.2.1[c]! = true ↔ ∃ k, k < oi ∧ order[k]! = c)
  /-- the table of the small buckets done has its size -/
  smallSize : s.2.2.2.2.1.size = 65536
  /-- the small bucket `[c, j]` is done exactly if the big bucket `c` or `j` is -/
  small : ∀ x, x < 65536 →
    (s.2.2.2.2.1[x]! = true ↔ s.2.2.2.1[x / 256]! = true ∨ s.2.2.2.1[x % 256]! = true)
  /-- the budget is not used up -/
  budget : 0 ≤ s.2.2.2.2.2
  /-- the big buckets done are in order -/
  bigSorted : ∀ c, c < 256 → s.2.2.2.1[c]! = true →
    SortedIn w s.2.2.1 count[c * 256]! count[(c + 1) * 256]!
  /-- the small buckets `[c, j]` of the big buckets `j` done are in order -/
  colSorted : ∀ c j, c < 256 → j < 256 → s.2.2.2.1[j]! = true →
    SortedIn w s.2.2.1 count[c * 256 + j]! count[c * 256 + j + 1]!

/-- The state the radix pass leaves has `MainInv` for no big bucket done (`blocksort.c:769-866`). -/
theorem mainInv_init (hw : 10000 ≤ w.size) (order : Array Nat) :
    MainInv w (Model.counts w) order 0
      ((none, Array.replicate (w.size + 34) 0, Model.radixed w, Array.replicate 256 false,
        Array.replicate 65536 false, (w.size : Int) * 9) : Model.MainState) := by
  obtain ⟨-, hp⟩ := Radix.radix_spec w (by omega)
  have hb : ∀ c, (Array.replicate 256 false)[c]! = false := fun c => by
    rw [Huffman.Loops.getElem!_replicate]
    split <;> rfl
  have hs : ∀ x, (Array.replicate 65536 false)[x]! = false := fun x => by
    rw [Huffman.Loops.getElem!_replicate]
    split <;> rfl
  refine ⟨rfl, Quadrant.quadOk_init w (by omega), hp, by simp, fun c _ => ?_, by simp,
    fun x _ => ?_, by show (0 : Int) ≤ (w.size : Int) * 9; omega, fun c _ hd => ?_,
    fun c j _ _ hd => ?_⟩
  · show (Array.replicate 256 false)[c]! = true ↔ _
    rw [hb]
    exact ⟨fun h => absurd h (by simp), fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩
  · show (Array.replicate 65536 false)[x]! = true ↔
      (Array.replicate 256 false)[x / 256]! = true ∨ (Array.replicate 256 false)[x % 256]! = true
    rw [hs, hb, hb]
    simp
  · exact absurd ((hb c).symm.trans hd) (by simp)
  · exact absurd ((hb j).symm.trans hd) (by simp)

/-- The big buckets done after one more: `ss` and the ones before. -/
theorem bigDone_set {bd : Array Bool} {ss c : Nat} (hsz : bd.size = 256) (hss : ss < 256) :
    (bd.set! ss true)[c]! = true ↔ c = ss ∨ bd[c]! = true := by
  rw [getElem!_set!]
  by_cases hc : c = ss
  · subst hc
    rw [ite_of_true ⟨rfl, by omega⟩]
    simp
  · rw [ite_of_false (fun h => hc h.1.symm)]
    simp [hc]

/-- One iteration of the loop over the big buckets, from what steps 1 to 3 do: if step 1 did not
end early and left `p1` and `sd1`, step 2 left `p2` and the quadrant values are now `q'`, the
invariant holds for `oi + 1`. -/
theorem MainInv.next (hc : Counts w count) {order : Array Nat} {oi ss : Nat}
    (hord : order[oi]! = ss) {s : Model.MainState} (h : MainInv w count order oi s)
    (hss : ss < 256) (hnd : s.2.2.2.1[ss]! = false)
    {p1 p2 q' : Array Nat} {sd1 : Array Bool} {b1 : Int}
    (h1 : Step1Inv w count s.2.2.1 s.2.2.2.2.1 ss 256 (none, p1, sd1, b1))
    (hq' : QuadOk w q') (hk2 : KeySorted w p2)
    (hbig2 : SortedIn w p2 count[ss * 256]! count[(ss + 1) * 256]!)
    (hcol2 : ∀ c, c < 256 → SortedIn w p2 count[c * 256 + ss]! count[c * 256 + ss + 1]!)
    (hout2 : ∀ r, r < w.size → (∀ c, c < 256 → s.2.2.2.1[c]! = false →
      ¬ (count[c * 256 + ss]! ≤ r ∧ r < count[c * 256 + ss + 1]!)) → p2[r]! = p1[r]!) :
    MainInv w count order (oi + 1)
      (none, q', p2, s.2.2.2.1.set! ss true, Model.markSmall sd1 ss, b1) := by
  have hms := markSmall_spec h1.sdSize hss
  have hbd := fun c => bigDone_set (c := c) h.bigSize hss
  refine ⟨rfl, hq', hk2, by simp [h.bigSize], fun c hc256 => ?_, hms.1, fun x hx => ?_, h1.budget,
    fun c hc256 hd => ?_, fun c j hc256 hj hd => ?_⟩
  · show (s.2.2.2.1.set! ss true)[c]! = true ↔ _
    rw [hbd, h.big c hc256]
    constructor
    · rintro (rfl | ⟨k, hk, hkc⟩)
      exacts [⟨oi, Nat.lt_succ_self oi, hord⟩, ⟨k, by omega, hkc⟩]
    · rintro ⟨k, hk, hkc⟩
      by_cases hko : k = oi
      · subst hko
        exact Or.inl (hkc.symm.trans hord)
      · exact Or.inr ⟨k, by omega, hkc⟩
  · show (Model.markSmall sd1 ss)[x]! = true ↔
      (s.2.2.2.1.set! ss true)[x / 256]! = true ∨ (s.2.2.2.1.set! ss true)[x % 256]! = true
    rw [hms.2 x hx, h1.sd x hx, hbd, hbd]
    by_cases hA : x / 256 = ss ∧ x % 256 < 256 ∧ x % 256 ≠ ss
    · rw [ite_of_true hA]
      exact ⟨fun _ => Or.inl (Or.inl hA.1), fun _ => Or.inl rfl⟩
    · rw [ite_of_false hA, h.small x hx]
      have hm : x % 256 < 256 := Nat.mod_lt _ (by omega)
      constructor
      · rintro ((h' | h') | h')
        exacts [Or.inl (Or.inr h'), Or.inr (Or.inr h'), Or.inr (Or.inl h')]
      · rintro ((h' | h') | (h' | h'))
        · by_cases hm' : x % 256 = ss
          · exact Or.inr hm'
          · exact absurd ⟨h', hm, hm'⟩ hA
        · exact Or.inl (Or.inl h')
        · exact Or.inr h'
        · exact Or.inl (Or.inr h')
  · show SortedIn w p2 _ _
    rcases (hbd c).1 hd with rfl | hd'
    · exact hbig2
    have hcs : c ≠ ss := fun e => by rw [e, hnd] at hd'; exact absurd hd' (by simp)
    have hle : count[(c + 1) * 256]! ≤ w.size := counts_le hc (big_le hc256)
    refine SortedIn.congr (p := p1) (SortedIn.congr (q := p1) (h.bigSorted c hc256 hd')
      fun x hx1 hx2 => ?_) fun x hx1 hx2 => ?_
    · exact h1.frame x fun j' hj' _ _ =>
        not_mem_small_of_mem_big hc hc256 hss hj' hcs ⟨hx1, hx2⟩
    · refine hout2 x (Nat.lt_of_lt_of_le hx2 hle) fun c' hc' hnd' => ?_
      have hcc : c ≠ c' := fun e => by rw [e, hnd'] at hd'; exact absurd hd' (by simp)
      exact not_mem_small_of_mem_big hc hc256 hc' hss hcc ⟨hx1, hx2⟩
  · show SortedIn w p2 _ _
    rcases (hbd j).1 hd with rfl | hd'
    · exact hcol2 c hc256
    have hjs : j ≠ ss := fun e => by rw [e, hnd] at hd'; exact absurd hd' (by simp)
    have hidx := idx_lt hc256 hj
    have hle : count[c * 256 + j + 1]! ≤ w.size := counts_le hc hidx
    refine SortedIn.congr (p := p1) (SortedIn.congr (q := p1) (h.colSorted c j hc256 hj hd')
      fun x hx1 hx2 => ?_) fun x hx1 hx2 => ?_
    · refine h1.frame x fun j' hj' _ hsd' => bucket_disjoint hc hidx (idx_lt hss hj') ?_ ⟨hx1, hx2⟩
      by_cases hcs : c = ss
      · subst hcs
        refine idx_ne hj hj' fun e => ?_
        subst e
        have := (h.small _ hidx).2 (Or.inr (by rw [idx_mod hj]; exact hd'))
        rw [this] at hsd'
        exact absurd hsd' (by simp)
      · exact idx_ne_of_ne hj hj' hcs
    · exact hout2 x (Nat.lt_of_lt_of_le hx2 hle) fun c' hc' _ =>
        bucket_disjoint hc hidx (idx_lt hc' hss) (idx_ne hj hss hjs) ⟨hx1, hx2⟩

/-- One iteration of the loop over the big buckets (`blocksort.c:868-1006`) either ends the loop
early, with the budget used up, or carries `MainInv` from `oi` to `oi + 1`. -/
theorem main_step (hQ : QuickSortSpec) (h2 : Step2Spec) {block : ByteArray}
    {order : Array Nat} (hw : 10000 ≤ w.size) (hmax : w.size ≤ 900000) (hext : Ext w block)
    (hc : Counts w count) (ho : OrderPerm order) {oi : Nat} (hoi : oi < 256)
    {s : Model.MainState} (h : MainInv w count order oi s) :
    (∃ s', Model.mainBody w block w.size count order oi s = .yield s' ∧
      MainInv w count order (oi + 1) s') ∨
    (∃ s', Model.mainBody w block w.size count order oi s = .done s' ∧ s'.1 = some none) := by
  have hiso := isPerm_of_toList_perm ho.1 ho.2
  have hss : order[oi]! < 256 := hiso.1 oi hoi
  have hnd : s.2.2.2.1[order[oi]!]! = false := by
    cases hb : s.2.2.2.1[order[oi]!]!
    · rfl
    · obtain ⟨k, hk, hko⟩ := (h.big _ hss).1 hb
      have := hiso.2 k oi (by omega) hoi hko
      omega
  have hsd0 : ∀ j, j < 256 → s.2.2.2.2.1[order[oi]! * 256 + j]! = true →
      SortedIn w s.2.2.1 count[order[oi]! * 256 + j]! count[order[oi]! * 256 + j + 1]! := by
    intro j hj hd
    have hx := (h.small _ (idx_lt hss hj)).1 hd
    rw [idx_div hj, idx_mod hj, hnd] at hx
    exact h.colSorted _ j hss hj (hx.resolve_left (by simp))
  have hst := step1_spec hQ hw hmax hext h.quad hc h.keySorted hss h.smallSize h.budget hsd0
  unfold Model.mainBody
  generalize Model.step1 block s.2.1 count w.size order[oi]! s.2.2.1 s.2.2.2.2.1
    s.2.2.2.2.2 = r1 at hst ⊢
  obtain ⟨r1x, p1, sd1, b1⟩ := r1
  rcases hst with h1 | ⟨_, _, h1⟩
  · obtain rfl : r1x = none := h1.exit
    have hbig1 : ∀ c, c < 256 → s.2.2.2.1[c]! = true →
        SortedIn w p1 count[c * 256]! count[(c + 1) * 256]! := by
      intro c hc256 hd
      have hcs : c ≠ order[oi]! := fun e => by rw [e, hnd] at hd; exact absurd hd (by simp)
      exact SortedIn.congr (h.bigSorted c hc256 hd) fun x hx1 hx2 => h1.frame x fun j' hj' _ _ =>
        not_mem_small_of_mem_big hc hc256 hss hj' hcs ⟨hx1, hx2⟩
    obtain ⟨hk2, hbig2, hcol2, hout2⟩ := h2 w count p1 s.2.2.2.1 order[oi]! (by omega) hc
      h1.keySorted hss h.bigSize hnd hbig1 fun j hj hne => h1.sorted j hj hne
    by_cases h255 : oi < 255
    · refine Or.inl ⟨_, ?_, MainInv.next hc rfl h hss hnd h1
        (Quadrant.step3_spec w count _ s.2.1 order[oi]! hw hc hk2 hss h.quad hbig2) hk2 hbig2
        hcol2 hout2⟩
      simp only [Break.runK, h255, ↓reduceIte]
      rfl
    · refine Or.inl ⟨_, ?_, MainInv.next hc rfl h hss hnd h1 h.quad hk2 hbig2 hcol2 hout2⟩
      simp only [Break.runK, h255, ↓reduceIte]
      rfl
  · obtain rfl : r1x = some none := h1
    exact Or.inr ⟨_, rfl, rfl⟩

/-- The loop over the big buckets either ends early or leaves `MainInv` for all 256 of them. -/
theorem mainLoop_spec (hQ : QuickSortSpec) (h2 : Step2Spec) (hw : 10000 ≤ w.size)
    (hmax : w.size ≤ 900000) :
    MainInv w (Model.counts w) (Model.runOrder (Model.counts w)) 256 (Model.mainLoop w) ∨
      ∃ i, i < 256 ∧ (Model.mainLoop w).1 = some none := by
  obtain ⟨hc, -⟩ := Radix.radix_spec w (by omega)
  have hext := Radix.ext_extend w (by omega)
  have ho := Order.order_spec (Model.counts w)
  unfold Model.mainLoop
  exact Gt.forIn_range_exit _ (MainInv w (Model.counts w) (Model.runOrder (Model.counts w)))
    (fun _ s => s.1 = some none) 256
    (fun oi s hoi h => main_step hQ h2 hw hmax hext hc ho hoi h) _ (mainInv_init hw _)

/-- After all the big buckets the rotation map is in order: places with different first bytes are
in the order of the bytes (`KeySorted`), and every big bucket is done and in order. -/
theorem sorted_of_mainInv (hc : Counts w count) {order : Array Nat} (ho : OrderPerm order)
    (hw : 0 < w.size) {s : Model.MainState} (h : MainInv w count order 256 s) {r t : Nat}
    (hrt : r ≤ t) (ht : t < w.size) : rot w s.2.2.1[r]! ≤ rot w s.2.2.1[t]! := by
  have hp := h.keySorted
  have hk := hp.2.2 r t hrt ht
  have hdr := key2_div w hw s.2.2.1[r]!
  have hdt := key2_div w hw s.2.2.1[t]!
  have hbr := byte_lt w hw s.2.2.1[r]!
  have hle : byte w s.2.2.1[r]! ≤ byte w s.2.2.1[t]! := by
    rw [← hdr, ← hdt]
    exact Nat.div_le_div_right hk
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Gt.rot_le_of_byte_lt (o := 0) rfl (by simpa using hlt)
  · have hdone : s.2.2.2.1[byte w s.2.2.1[r]!]! = true :=
      (h.big _ hbr).2 ((isPerm_of_toList_perm ho.1 ho.2).surj _ hbr)
    have hin_r := (mem_bigBucket hc hp hbr (r := r) (by omega)).2 rfl
    have hin_t := (mem_bigBucket hc hp hbr ht).2 heq.symm
    exact h.bigSorted _ hbr hdone r t hin_r.1 hrt hin_t.2

/-- The main sort lists the rotations of every block of 10000 to 900000 bytes in order, if it
does not give up, given that the quicksort of the small buckets (`QuickSortSpec`) and the scan
of step 2 (`Step2Spec`) do what they are to do. -/
theorem mainSortSorts_of_parts (hQ : QuickSortSpec) (h2 : Step2Spec) : Exact.MainSortSorts := by
  intro w o hw hmax h
  rw [Model.sort_eq] at h
  unfold Model.sortM at h
  have hz : ¬ ((w.size == 0) = true) := by rw [beq_iff_eq]; omega
  rw [ite_of_false hz] at h
  rcases mainLoop_spec hQ h2 hw hmax with hI | ⟨_, _, hx⟩
  · rw [hI.exit] at h
    obtain rfl : (Model.mainLoop w).2.2.1 = o := Option.some.inj h
    obtain ⟨hc, -⟩ := Radix.radix_spec w (by omega)
    have hord := Order.order_spec (Model.counts w)
    have hks := hI.keySorted
    refine ⟨hks.2.1, ?_⟩
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < w.size := by simpa [hks.1] using hi
    have hj' : j < w.size := by simpa [hks.1] using hj
    show ¬ Spec.Bwt.key _ < Spec.Bwt.key _
    rw [Fallback.Sort.key_rotation, Fallback.Sort.key_rotation]
    apply not_lt.2
    have := sorted_of_mainInv hc hord (by omega) hI (le_of_lt hij) hj'
    simpa [rot, getElem!_pos (Model.mainLoop w).2.2.1 i (by omega),
      getElem!_pos (Model.mainLoop w).2.2.1 j (by omega)] using this
  · rw [hx] at h
    exact absurd h (by simp)

end Bzip2.Proofs.Compress.MainSort.Sort
