module

public import fn.BZ2_hbMakeCodeLengths.Tree
public import fn.BZ2_hbMakeCodeLengths.Lengths
public import fn.BZ2_hbMakeCodeLengths.Scale

/-!
# `BZ2_hbMakeCodeLengths`: why the outer loop ends (`huffman.c:82-147`)

The argument of `proofs/Bzip2/Proofs/Huffman/Outer.lean` (Lean 4.36 + Mathlib there), in core
Lean:

* the heap build gives the merge loop's starting state (`heapFold_spec`, from `push_spec`);
* the parent walk climbs at least one height per step (`walk_height`), so when every leaf count is
  1 or 2 (`Light`) no length exceeds 15 (`light_walk_le`, from `SmallInv` and `height_le_15`);
* so a trip that finds `tooLong` (`huffman.c:120`) with `maxLen ≥ 15` had a leaf of count at
  least 3 (`pass_spec`), and the scaling (`huffman.c:142-146`) then lowers the leaves' total count
  (`flatten_dec`); it never raises it, and keeps every weight below `2 ^ 31` (`flatten_ok`).

The outer loop is the model's `outer` as a `while` loop over `(weight, len)` (`outer_eq`).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

/-! ## The outer loop as a `while` loop -/

/-- The body of the outer loop (`huffman.c:82-147`) on `(weight, len)`. -/
@[expose] def outerBody (α maxLen : Nat) (_ : Unit) (s : Array Nat × Array Nat) :
    Id (ForInStep (Array Nat × Array Nat)) :=
  if (!(pass s.1 α maxLen s.2).2.2) = true then
    pure (ForInStep.done ((pass s.1 α maxLen s.2).1, (pass s.1 α maxLen s.2).2.1))
  else pure (ForInStep.yield (flatten (pass s.1 α maxLen s.2).1 α, (pass s.1 α maxLen s.2).2.1))

/-- The outer loop from `(weight, len)`. -/
abbrev outerLoop (α maxLen : Nat) (W L : Array Nat) : Array Nat × Array Nat :=
  forIn (m := Id) Lean.Loop.mk ((W, L) : Array Nat × Array Nat) (outerBody α maxLen)

theorem outer_eq (freq : Array Nat) (maxLen : Nat) :
    outer freq maxLen =
      (outerLoop freq.size maxLen (initWeight freq) (Array.replicate freq.size 0)).2 := by
  unfold outer
  rfl

/-- A trip that finds every length within `maxLen` ends the loop. -/
theorem outerLoop_done (α maxLen : Nat) (W L : Array Nat) (h : (pass W α maxLen L).2.2 = false) :
    outerLoop α maxLen W L = ((pass W α maxLen L).1, (pass W α maxLen L).2.1) :=
  forIn_loop_done _ _ _ (by simp only [outerBody, h, Bool.not_false, ↓reduceIte]; rfl)

/-- A trip that finds a length above `maxLen` scales the leaves and goes on. -/
theorem outerLoop_next (α maxLen : Nat) (W L : Array Nat) (h : (pass W α maxLen L).2.2 = true) :
    outerLoop α maxLen W L =
      outerLoop α maxLen (flatten (pass W α maxLen L).1 α) (pass W α maxLen L).2.1 :=
  forIn_loop_yield _ _ _ (by
    simp only [outerBody, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl)

/-! ## The heap build -/

/-- The heap build from `k` leaves with `n` more to put in: the heap holds the leaves `1 .. k + n`
once each, in heap order. -/
theorem heapFold_spec (w : Array Nat) (α : Nat) (hw0 : w[0]! = 0) :
    ∀ n k (H : Array Nat), k + n ≤ α → H.size = α + 2 → H[0]! = 0 → HeapOrd H w k →
      (∀ x, cnt H k x = if 1 ≤ x ∧ x ≤ k then 1 else 0) →
      ((List.range' (k + 1) n).foldl (heapStep w) (k, H)).1 = k + n ∧
      ((List.range' (k + 1) n).foldl (heapStep w) (k, H)).2.size = α + 2 ∧
      ((List.range' (k + 1) n).foldl (heapStep w) (k, H)).2[0]! = 0 ∧
      HeapOrd ((List.range' (k + 1) n).foldl (heapStep w) (k, H)).2 w (k + n) ∧
      (∀ x, cnt ((List.range' (k + 1) n).foldl (heapStep w) (k, H)).2 (k + n) x =
        if 1 ≤ x ∧ x ≤ k + n then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro k H _ hs h0 hord hcnt
    exact ⟨rfl, hs, h0, hord, hcnt⟩
  | succ n ih =>
    intro k H hkn hs h0 hord hcnt
    rw [List.range'_succ, List.foldl_cons]
    have hsent : w[H[0]!]! = 0 := by rw [h0, hw0]
    obtain ⟨p1, p2, p3, p4⟩ := push_spec H w k (k + 1) (by omega) hsent hord
    have hstep : heapStep w (k, H) (k + 1) =
        (k + 1, upHeap (H.set! (k + 1) (k + 1)) w (k + 1)) := rfl
    rw [hstep]
    have hcnt' : ∀ x, cnt (upHeap (H.set! (k + 1) (k + 1)) w (k + 1)) (k + 1) x =
        if 1 ≤ x ∧ x ≤ k + 1 then 1 else 0 := by
      intro x
      rw [p3 x, hcnt x]
      by_cases hx : x = k + 1
      · subst hx
        simp
      · by_cases hx' : 1 ≤ x ∧ x ≤ k
        · rw [ite_of_true hx', ite_of_false (fun h => hx h.symm),
            ite_of_true ⟨hx'.1, by omega⟩]
        · rw [ite_of_false hx', ite_of_false (fun h => hx h.symm),
            ite_of_false (fun h => hx' ⟨h.1, by omega⟩)]
    obtain ⟨q1, q2, q3, q4, q5⟩ := ih (k + 1) _ (by omega) (by rw [p1, hs]) (by rw [p4, h0]) p2
      hcnt'
    refine ⟨by rw [q1]; omega, q2, q3, ?_, ?_⟩
    · rw [show k + (n + 1) = k + 1 + n by omega]; exact q4
    · rw [show k + (n + 1) = k + 1 + n by omega]; exact q5

/-- The heap build (`huffman.c:91-96`) puts the leaves `1 .. α` in the heap once each, in heap
order. -/
theorem heapBuild_spec (w : Array Nat) (α : Nat) (hw0 : w[0]! = 0) :
    (heapBuild w α).1 = α ∧ (heapBuild w α).2.size = α + 2 ∧ (heapBuild w α).2[0]! = 0 ∧
    HeapOrd (heapBuild w α).2 w α ∧
    (∀ x, cnt (heapBuild w α).2 α x = if 1 ≤ x ∧ x ≤ α then 1 else 0) := by
  rw [heapBuild_eq]
  have h := heapFold_spec w α hw0 α 0 (Array.replicate (α + 2) 0) (by omega) (by simp)
    (by rw [getElem!_replicate]; split <;> rfl) (by unfold HeapOrd; intro i h1 h2; omega)
    (fun x => by rw [cnt_zero]; rw [ite_of_false (fun h => by omega)])
  simp only [Nat.zero_add] at h
  exact h

/-! ## The lengths in the light case -/

/-- The parent walk climbs: the steps taken plus the start's height are at most the end's height,
and the walk ends at a node without a parent. `h x` is the low byte of `W[x]` (`huffman.c:29-31`). -/
theorem walk_height (P W : Array Nat) (N : Nat)
    (hval : ∀ x : Nat, P[x]! ≠ 0 → x < P[x]! ∧ P[x]! ≤ N)
    (hh : ∀ x : Nat, P[x]! ≠ 0 → W[x]! % 256 + 1 ≤ W[P[x]!]! % 256) :
    ∀ d j k : Nat, N - k = d → k ≤ N →
      (walkLoop P j k).1 + W[k]! % 256 ≤ j + W[(walkLoop P j k).2]! % 256 ∧
      P[(walkLoop P j k).2]! = 0 ∧ k ≤ (walkLoop P j k).2 ∧ (walkLoop P j k).2 ≤ N := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro j k hd hkN
    by_cases hP0 : P[k]! = 0
    · have hdone : walkLoop P j k = (j, k) :=
        forIn_loop_done _ _ _ (by simp only [walkBody, hP0, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte]; rfl)
      rw [hdone]
      exact ⟨Nat.le_refl _, hP0, Nat.le_refl _, hkN⟩
    · have hv := hval k hP0
      have hstep : walkLoop P j k = walkLoop P (j + 1) P[k]! :=
        forIn_loop_yield _ _ _ (by simp only [walkBody, hP0, bne_iff_ne, ne_eq,
          not_false_eq_true, ↓reduceIte]; rfl)
      have hk := hh k hP0
      obtain ⟨a1, a2, a3, a4⟩ := ih (N - P[k]!) (by omega) (j + 1) P[k]! rfl hv.2
      rw [hstep]
      exact ⟨by omega, a2, by omega, a4⟩

/-- When the leaves are light, the merged tree has no leaf deeper than 15. -/
theorem light_walk_le (α T : Nat) (w0 W : Array Nat) (N : Nat) (heap P : Array Nat)
    (hα258 : α ≤ 258) (h : MInv α T w0 W N 1 heap P) (hl : Light α w0) (i : Nat) (hi1 : 1 ≤ i)
    (hiα : i ≤ α) : walk P i ≤ 15 := by
  have hs := h.small hl
  obtain ⟨hN, hroot⟩ := final_root α T w0 W N heap P h
  have hval : ∀ x : Nat, P[x]! ≠ 0 → x < P[x]! ∧ P[x]! ≤ N :=
    fun x hx => ⟨(h.valid x hx).2.2.1, (h.valid x hx).2.2.2⟩
  obtain ⟨a1, a2, a3, a4⟩ := walk_height P W N hval hs.height (N - i) 0 i rfl (by omega)
  have hr : IsRoot N P (walkLoop P 0 i).2 := ⟨by omega, a4, a2⟩
  have hrN := (hroot _).mp hr
  have hNr : IsRoot N P N := (hroot N).mpr rfl
  have hg := hs.growth N hNr
  have hW : W[N]! / 256 ≤ 516 := by
    have h1 := le_rsum (fun x => if P[x]! = 0 then W[x]! / 256 else 0) N N (by omega)
      (Nat.le_refl _)
    simp only [hNr.2.2, ↓reduceIte] at h1
    have h2 := hs.total
    unfold rootCnt at h2
    have := h.hle
    omega
  have h15 := height_le_15 _ _ hg hW
  unfold walk
  rw [hrN] at a1
  have hleaf : W[i]! % 256 = 0 := by rw [h.leaves i hi1 hiα]; exact (hl i hi1 hiα).2.1
  omega

/-- The lengths loop's flag stays as it was when no leaf's length exceeds `maxLen`. -/
theorem lenFold_flag (P : Array Nat) (maxLen : Nat) :
    ∀ (n s : Nat) (L : Array Nat) (b : Bool), (∀ i, s ≤ i → i < s + n → walk P i ≤ maxLen) →
      ((List.range' s n).foldl (lenStep P maxLen) (L, b)).2 = b := by
  intro n
  induction n with
  | zero => intro s L b _; rfl
  | succ n ih =>
    intro s L b hw
    rw [List.range'_succ, List.foldl_cons]
    have h1 : lenStep P maxLen (L, b) s = ((lenStep P maxLen (L, b) s).1, b) := by
      have := hw s (Nat.le_refl _) (by omega)
      unfold lenStep
      simp only [show ¬ (walk P s > maxLen) by omega, ↓reduceIte]
    rw [h1]
    exact ih (s + 1) _ b (fun i h2 h3 => hw i (by omega) (by omega))

/-! ## The leaves and the scaling -/

/-- Leaf weights: a count of at least 1, shifted left by 8 (`huffman.c:80`, `huffman.c:145`). -/
@[expose] def Leaves (α : Nat) (W : Array Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ α → 256 ≤ W[i]! ∧ W[i]! % 256 = 0

/-- The leaves' total count, the measure of the outer loop. -/
@[expose] def leafSum (W : Array Nat) (α : Nat) : Nat := rsum (fun x => W[x]! / 256) α

/-- What holds of the weights at the head of every trip of the outer loop, for `α` leaves whose
counts add up to at most `T`. -/
structure OK (α T : Nat) (W : Array Nat) : Prop where
  size : W.size = 2 * α + 2
  wlt : ∀ j : Nat, W[j]! < 2 ^ 31
  leaves : Leaves α W
  sum : leafSum W α ≤ T

theorem flattenFold_size : ∀ (n s : Nat) (W : Array Nat),
    ((List.range' s n).foldl flattenStep W).size = W.size := by
  intro n
  induction n with
  | zero => intro s W; rfl
  | succ n ih =>
    intro s W
    rw [List.range'_succ, List.foldl_cons, ih]
    simp [flattenStep]

/-- The scaling step of one leaf (`huffman.c:143-145`). -/
@[expose] def scaleW (w : Nat) : Nat := (1 + (w >>> 8) / 2) <<< 8

theorem flattenFold_get : ∀ (n s : Nat) (W : Array Nat), s + n ≤ W.size → ∀ x,
    ((List.range' s n).foldl flattenStep W)[x]! =
      if s ≤ x ∧ x < s + n then scaleW W[x]! else W[x]! := by
  intro n
  induction n with
  | zero =>
    intro s W _ x
    rw [ite_of_false (fun h => by omega)]
    rfl
  | succ n ih =>
    intro s W hs x
    rw [List.range'_succ, List.foldl_cons]
    have hsz : (flattenStep W s).size = W.size := by simp [flattenStep]
    rw [ih (s + 1) _ (by rw [hsz]; omega) x]
    have hset : ∀ y, (flattenStep W s)[y]! = if y = s then scaleW W[s]! else W[y]! := by
      intro y
      unfold flattenStep
      rw [getElem!_set!]
      by_cases hy : y = s
      · subst hy
        rw [ite_of_true ⟨rfl, by omega⟩, ite_of_true rfl]
        rfl
      · rw [ite_of_false (fun h => hy h.1.symm), ite_of_false hy]
    rw [hset x]
    by_cases hx : x = s
    · subst hx
      rw [ite_of_false (fun h => by omega), ite_of_true rfl, ite_of_true ⟨Nat.le_refl _, by omega⟩]
    · rw [ite_of_false hx]
      by_cases hc : s + 1 ≤ x ∧ x < s + 1 + n
      · rw [ite_of_true hc, ite_of_true ⟨by omega, by omega⟩]
      · rw [ite_of_false hc, ite_of_false (fun h => hc ⟨by omega, by omega⟩)]

theorem flatten_size (W : Array Nat) (α : Nat) : (flatten W α).size = W.size := by
  rw [flatten_eq, flattenFold_size]

theorem flatten_get (W : Array Nat) (α : Nat) (hs : α + 1 ≤ W.size) (x : Nat) :
    (flatten W α)[x]! = if 1 ≤ x ∧ x ≤ α then scaleW W[x]! else W[x]! := by
  rw [flatten_eq, flattenFold_get α 1 W (by omega) x]
  by_cases h : 1 ≤ x ∧ x ≤ α
  · rw [ite_of_true ⟨h.1, by omega⟩, ite_of_true h]
  · rw [ite_of_false (fun h' => h ⟨h'.1, by omega⟩), ite_of_false h]

theorem scaleW_div (w : Nat) : scaleW w / 256 = 1 + w / 256 / 2 := by
  unfold scaleW
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem scaleW_mod (w : Nat) : scaleW w % 256 = 0 := by
  unfold scaleW
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The scaling keeps what holds at the head of a trip. -/
theorem flatten_ok (α T : Nat) (W : Array Nat) (h : OK α T W) : OK α T (flatten W α) := by
  have hs : α + 1 ≤ W.size := by rw [h.size]; omega
  have hget := flatten_get W α hs
  refine ⟨by rw [flatten_size, h.size], fun j => ?_, fun i h1 h2 => ?_, ?_⟩
  · rw [hget j]
    split
    · exact scale_lt _ (h.wlt j)
    · exact h.wlt j
  · rw [hget i, ite_of_true ⟨h1, h2⟩]
    have := scaleW_div W[i]!
    exact ⟨by have := scaleW_mod W[i]!; omega, scaleW_mod _⟩
  · have := h.sum
    unfold leafSum at this ⊢
    have hle := rsum_le (fun x => (flatten W α)[x]! / 256) (fun x => W[x]! / 256) α
      (fun x h1 h2 => by
        rw [hget x, ite_of_true ⟨h1, h2⟩, scaleW_div]
        have := h.leaves x h1 h2
        omega)
    omega

/-- The scaling lowers the leaves' total count when one leaf's count is at least 3. -/
theorem flatten_dec (α T : Nat) (W : Array Nat) (h : OK α T W) (i : Nat) (h1 : 1 ≤ i)
    (h2 : i ≤ α) (hbig : 512 < W[i]!) : leafSum (flatten W α) α < leafSum W α := by
  have hs : α + 1 ≤ W.size := by rw [h.size]; omega
  have hget := flatten_get W α hs
  unfold leafSum
  refine rsum_lt (fun x => (flatten W α)[x]! / 256) (fun x => W[x]! / 256) α i h1 h2
    (fun x h1 h2 => ?_) ?_
  · show (flatten W α)[x]! / 256 ≤ W[x]! / 256
    rw [hget x, ite_of_true ⟨h1, h2⟩, scaleW_div]
    have := h.leaves x h1 h2
    omega
  · show (flatten W α)[i]! / 256 < W[i]! / 256
    rw [hget i, ite_of_true ⟨h1, h2⟩, scaleW_div]
    have := h.leaves i h1 h2
    omega

/-- Leaves that are not light have one of count at least 3. -/
theorem not_light (α : Nat) (W : Array Nat) (hL : Leaves α W) (hn : ¬ Light α W) :
    ∃ i, 1 ≤ i ∧ i ≤ α ∧ 512 < W[i]! := by
  refine Classical.byContradiction fun hno => hn fun i h1 h2 => ?_
  have := hL i h1 h2
  have hle : W[i]! ≤ 512 := Nat.le_of_not_lt fun hlt => hno ⟨i, h1, h2, hlt⟩
  exact ⟨this.1, this.2, hle⟩

/-! ## One trip of the outer loop -/

theorem replicate_comm (α : Nat) :
    (Array.replicate (α * 2 + 2) 0 : Array Nat) = Array.replicate (2 * α + 2) 0 := by
  rw [Nat.mul_comm]

/-- The merge loop's start of a trip (`huffman.c:84-96`): the invariant `MInv` of `Tree.lean`
for the weights `W` with `weight[0] = 0`. -/
theorem pass_start (α T : Nat) (W : Array Nat) (hα : 1 ≤ α) (h : OK α T W) :
    MInv α T (W.set! 0 0) (W.set! 0 0) α α (heapBuild (W.set! 0 0) α).2
      (Array.replicate (2 * α + 2) 0) := by
  have hw0 : (W.set! 0 0)[0]! = 0 := by
    rw [getElem!_set!, ite_of_true ⟨rfl, by rw [h.size]; omega⟩]
  have hget : ∀ j, 1 ≤ j → (W.set! 0 0)[j]! = W[j]! := by
    intro j hj
    rw [getElem!_set!, ite_of_false (fun h => by omega)]
  obtain ⟨b1, b2, b3, b4, b5⟩ := heapBuild_spec (W.set! 0 0) α hw0
  refine MInv_init α T (W.set! 0 0) hα (by simp [h.size]) hw0 (fun j => ?_) ?_ _ b2 b3 b4 b5
  · rw [getElem!_set!]
    split
    · decide
    · exact h.wlt j
  · have := h.sum
    unfold leafSum at this
    rw [rsum_congr (fun x => (W.set! 0 0)[x]! / 256) (fun x => W[x]! / 256) α
      (fun x h1 _ => by rw [hget x h1])]
    exact this

/-- One trip of the outer loop (`huffman.c:84-123`) from weights `W` with `OK α T W`: the merge
loop ends with the invariant and one root, the new weights still satisfy `OK` and have the same
leaves, and a trip that finds `tooLong` with `maxLen ≥ 15` had a leaf of count at least 3. -/
theorem pass_spec (α T maxLen : Nat) (W L : Array Nat) (hα : 1 ≤ α) (hα258 : α ≤ 258)
    (hT : T + α ≤ 2 ^ 23) (h : OK α T W) :
    let ml := mergeLoop (W.set! 0 0) α (heapBuild (W.set! 0 0) α).1 (heapBuild (W.set! 0 0) α).2
      (Array.replicate (α * 2 + 2) 0)
    MInv α T (W.set! 0 0) ml.1 ml.2.1 1 ml.2.2.2.1 ml.2.2.2.2 ∧ ml.2.2.1 = 1 ∧
    OK α T (pass W α maxLen L).1 ∧
    (∀ i, 1 ≤ i → i ≤ α → (pass W α maxLen L).1[i]! = W[i]!) ∧
    ((pass W α maxLen L).2.2 = true → 15 ≤ maxLen → ∃ i, 1 ≤ i ∧ i ≤ α ∧ 512 < W[i]!) := by
  intro ml
  have hst := pass_start α T W hα h
  have hb1 : (heapBuild (W.set! 0 0) α).1 = α := (heapBuild_spec (W.set! 0 0) α
    (by rw [getElem!_set!, ite_of_true ⟨rfl, by rw [h.size]; omega⟩])).1
  have hget : ∀ j, 1 ≤ j → (W.set! 0 0)[j]! = W[j]! := by
    intro j hj
    rw [getElem!_set!, ite_of_false (fun h => by omega)]
  obtain ⟨hm, hle⟩ := mergeLoop_inv α T (W.set! 0 0) (W.set! 0 0) α α
    (heapBuild (W.set! 0 0) α).2 (Array.replicate (2 * α + 2) 0) hα258 hT hst
  have hml : ml = mergeLoop (W.set! 0 0) α α (heapBuild (W.set! 0 0) α).2
      (Array.replicate (2 * α + 2) 0) := by
    show mergeLoop _ _ _ _ _ = _
    rw [hb1, replicate_comm]
  rw [← hml] at hm hle
  have hn1 : ml.2.2.1 = 1 := by have := hm.hpos; omega
  rw [hn1] at hm
  have hp1 : (pass W α maxLen L).1 = ml.1 := by
    show (mergeLoop _ _ _ _ _).1 = _
    rfl
  have hleaves : ∀ i, 1 ≤ i → i ≤ α → ml.1[i]! = W[i]! := by
    intro i h1 h2
    rw [hm.leaves i h1 h2, hget i h1]
  refine ⟨hm, hn1, ?_, ?_, ?_⟩
  · rw [hp1]
    refine ⟨hm.wsize, hm.wlt, fun i h1 h2 => ?_, ?_⟩
    · rw [hleaves i h1 h2]; exact h.leaves i h1 h2
    · unfold leafSum
      rw [rsum_congr (fun x => ml.1[x]! / 256) (fun x => W[x]! / 256) α
        (fun x h1 h2 => by rw [hleaves x h1 h2])]
      exact h.sum
  · rw [hp1]; exact hleaves
  · intro htl hmax
    have hl : ¬ Light α (W.set! 0 0) := by
      intro hl
      have hall : ∀ i, 1 ≤ i → i < 1 + α → walk ml.2.2.2.2 i ≤ maxLen := by
        intro i h1 h2
        have := light_walk_le α T (W.set! 0 0) ml.1 ml.2.1 ml.2.2.2.1 ml.2.2.2.2 hα258 hm hl i h1
          (by omega)
        omega
      have hf := lenFold_flag ml.2.2.2.2 maxLen α 1 L false hall
      have h2 : (pass W α maxLen L).2.2 =
          ((List.range' 1 α).foldl (lenStep ml.2.2.2.2 maxLen) (L, false)).2 := by
        show (lengthsLoop _ _ _ _).2 = _
        rw [lengthsLoop_eq]
      rw [h2, hf] at htl
      exact Bool.false_ne_true htl
    have hL : Leaves α (W.set! 0 0) := fun i h1 h2 => by
      rw [hget i h1]; exact h.leaves i h1 h2
    obtain ⟨i, h1, h2, hb⟩ := not_light α (W.set! 0 0) hL hl
    exact ⟨i, h1, h2, by rw [← hget i h1]; exact hb⟩

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
