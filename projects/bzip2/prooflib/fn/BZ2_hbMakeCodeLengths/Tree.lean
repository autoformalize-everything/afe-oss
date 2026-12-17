module

public import fn.BZ2_hbMakeCodeLengths.Heap
import Std.Tactic.BVDecide
public meta import Std.Tactic.BVDecide.Reflect

/-!
# `BZ2_hbMakeCodeLengths`: the merge loop builds a tree (`huffman.c:100-110`)

The merge loop (`mergeLoop`, one pass `mergeStep`, `Model.lean`) takes the two lightest roots off
the heap and makes them the children of a new node (`huffman.c:101-109`). `MInv` is what every
pass keeps, `mergeStep_inv`; `mergeLoop_inv` is the loop's end, with one root left:

* the sizes of the arrays, `nNodes + nHeap = 2 alphaSize`, the sentinels `heap[0] = weight[0] = 0`;
* the heap in heap order (`Heap.lean`), holding each root once and nothing else;
* every parent a later node, an inner node; the leaf weights untouched;
* every weight below `2 ^ 31` (the C compares weights as `Int32`s), from `rootCnt`: the counts
  (`w / 256`) of the roots add up to at most `T + (nNodes - alphaSize)`, `T` the leaves' counts,
  since `ADDWEIGHTS` (`huffman.c:29-31`) gives at most the sum of two counts plus one;
* `SmallInv` when every leaf count is 1 or 2 (`Light`), the counts the scaling of
  `huffman.c:142-146` leaves alone: a root of height `h` (the low byte of its weight) has count at
  least `(3 / 2) ^ h`, the roots' counts are within a factor of 2 of each other, a parent is
  higher than its child, and the roots' counts add up to at most `2 alphaSize`. So no height, and
  no code length, exceeds 15 (`height_le_15`). That is why the outer loop ends.

The proofs are those of the bzip2 project's `proofs/Bzip2/Proofs/Huffman/Merge.lean` and
`Weights.lean` (Lean 4.36 + Mathlib), ported to core Lean: `Finset` sums are `rsum`, the `kids`
field (each inner node has two children, which only the Kraft sum needs) is left out, and the
weight bound is that of the leanmlir track's `fn/BZ2_hbMakeCodeLengths/Bound.lean`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

/-! ## Sums over `1 .. n` -/

/-- `f 1 + ... + f n`. -/
@[expose] def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rsum f n + f (n + 1)

theorem rsum_zero (f : Nat → Nat) : rsum f 0 = 0 := rfl

theorem rsum_succ (f : Nat → Nat) (n : Nat) : rsum f (n + 1) = rsum f n + f (n + 1) := rfl

theorem rsum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ x, 1 ≤ x → x ≤ n → f x = g x) :
    rsum f n = rsum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rsum_succ, rsum_succ, ih (fun x h1 h2 => h x h1 (by omega)),
      h (n + 1) (by omega) (Nat.le_refl _)]

/-- Changing one term changes the sum by the difference. -/
theorem rsum_update (f g : Nat → Nat) (n x0 : Nat) (h1 : 1 ≤ x0) (h2 : x0 ≤ n)
    (h : ∀ x, 1 ≤ x → x ≤ n → x ≠ x0 → f x = g x) : rsum f n + g x0 = rsum g n + f x0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ, rsum_succ]
    by_cases hx : x0 = n + 1
    · subst hx
      rw [rsum_congr f g n (fun x hx1 hx2 => h x hx1 (by omega) (by omega))]
      omega
    · have := ih (by omega) (fun x hx1 hx2 hx3 => h x hx1 (by omega) hx3)
      rw [h (n + 1) (by omega) (Nat.le_refl _) (fun h' => hx h'.symm)]
      omega

theorem rsum_le (f g : Nat → Nat) (n : Nat) (h : ∀ x, 1 ≤ x → x ≤ n → f x ≤ g x) :
    rsum f n ≤ rsum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [rsum_succ, rsum_succ]
    have := ih (fun x h1 h2 => h x h1 (by omega))
    have := h (n + 1) (by omega) (Nat.le_refl _)
    omega

theorem rsum_const (c n : Nat) : rsum (fun _ => c) n = c * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih, Nat.mul_succ]

theorem rsum_lt (f g : Nat → Nat) (n x0 : Nat) (h1 : 1 ≤ x0) (h2 : x0 ≤ n)
    (h : ∀ x, 1 ≤ x → x ≤ n → f x ≤ g x) (hlt : f x0 < g x0) : rsum f n < rsum g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ, rsum_succ]
    by_cases hx : x0 = n + 1
    · subst hx
      have := rsum_le f g n (fun x hx1 hx2 => h x hx1 (by omega))
      omega
    · have := ih (by omega) (fun x hx1 hx2 => h x hx1 (by omega))
      have := h (n + 1) (by omega) (Nat.le_refl _)
      omega

theorem le_rsum (f : Nat → Nat) (n x0 : Nat) (h1 : 1 ≤ x0) (h2 : x0 ≤ n) : f x0 ≤ rsum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rsum_succ]
    by_cases hx : x0 = n + 1
    · subst hx; omega
    · have := ih (by omega); omega

/-- Two different terms are at most the sum. -/
theorem le_rsum_two (f : Nat → Nat) (n a b : Nat) (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hb1 : 1 ≤ b)
    (hb2 : b ≤ n) (hab : a ≠ b) : f a + f b ≤ rsum f n := by
  have e := rsum_update f (fun x => if x = a then 0 else f x) n a ha1 ha2
    (fun x _ _ hx => by simp only [hx, ↓reduceIte])
  have hb := le_rsum (fun x => if x = a then 0 else f x) n b hb1 hb2
  simp only [↓reduceIte, Nat.add_zero, show ¬ b = a from fun h => hab h.symm] at e hb
  omega

/-! ## Weights (`proofs/.../Huffman/Weights.lean`) -/

/-- `a ||| b ≤ a + b` for 32-bit values. -/
theorem or_le_add32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a ||| b ≤ a + b := by
  -- `a ||| b` is `a` plus the bits of `b` outside `a`, which add without carries.
  have hdis : BitVec.ofNat 32 a &&& (BitVec.ofNat 32 b &&& ~~~BitVec.ofNat 32 a) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
      Bool.true_and]
    cases (BitVec.ofNat 32 a).getLsbD i <;> simp
  have hor : BitVec.ofNat 32 a ||| (BitVec.ofNat 32 b &&& ~~~BitVec.ofNat 32 a) =
      BitVec.ofNat 32 a ||| BitVec.ofNat 32 b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases (BitVec.ofNat 32 a).getLsbD i <;> cases (BitVec.ofNat 32 b).getLsbD i <;> simp
  have h1 := BitVec.toNat_add_of_and_eq_zero hdis
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdis, hor, BitVec.toNat_or] at h1
  have h2 : (BitVec.ofNat 32 b &&& ~~~BitVec.ofNat 32 a).toNat ≤ (BitVec.ofNat 32 b).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1 h2
  omega

/-- `w &&& 0xffffff00` keeps the upper 24 bits of a 32-bit word. -/
theorem and_mask_hi (w : Nat) (hw : w < 2 ^ 32) : w &&& 0xffffff00 = 256 * (w / 256) := by
  have h : w &&& 0xffffff00 = 256 * (w >>> 8) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hc : (0xffffff00 : Nat) = (2 ^ 24 - 1) <<< 8 := by decide
    have h256 : 256 * (w >>> 8) = (w >>> 8) <<< 8 := by
      rw [Nat.shiftLeft_eq]; omega
    rw [Nat.testBit_and, h256, Nat.testBit_shiftLeft, hc, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases h1 : i < 8
    · have : ¬ (i ≥ 8) := by omega
      simp only [this, decide_false, Bool.false_and, Bool.and_false]
    · have e : 8 + (i - 8) = i := by omega
      rw [e]
      by_cases h2 : i < 32
      · have h3 : i - 8 < 24 := by omega
        simp only [ge_iff_le, show 8 ≤ i by omega, decide_true, h3, Bool.and_self, Bool.and_true,
          Bool.true_and]
      · have h3 : ¬ (i - 8 < 24) := by omega
        have hb : w.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hb, Bool.false_and, Bool.and_false]
  rw [h, Nat.shiftRight_eq_div_pow]

/-- `w &&& 0xff` is the low byte. -/
theorem and_mask_lo (w : Nat) : w &&& 0xff = w % 256 := by
  have : (0xff : Nat) = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- The weight `ADDWEIGHTS` gives (`huffman.c:29-31`) the sum of the counts shifted by 8 and one
more than the greater height in the low byte. -/
theorem addWeights_eq (w1 w2 : Nat) (hw1 : w1 < 2 ^ 32) (hw2 : w2 < 2 ^ 32)
    (hh : 1 + max (w1 % 256) (w2 % 256) < 256) :
    (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff))) =
      256 * (w1 / 256 + w2 / 256) + (1 + max (w1 % 256) (w2 % 256)) := by
  rw [and_mask_hi w1 hw1, and_mask_hi w2 hw2, and_mask_lo, and_mask_lo]
  have e : 256 * (w1 / 256) + 256 * (w2 / 256) = (w1 / 256 + w2 / 256) <<< 8 := by
    rw [Nat.shiftLeft_eq]; omega
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hh), Nat.shiftLeft_eq]
  omega

/-- Past 15 steps `(3 / 2) ^ h` is beyond `516`. -/
theorem pow_516_lt (k : Nat) (hk : 16 ≤ k) : 2 ^ k * 516 < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h16 : k = 15
    · subst h16
      show 2 ^ 16 * 516 < 3 ^ 16
      decide
    · have ih' := ih (by omega)
      have e2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
      have e3 : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ ..
      rw [e2, e3]
      clear ih e2 e3
      generalize 2 ^ k = A at *
      generalize 3 ^ k = B at *
      -- (`omega` hits the recursion limit on this goal)
      have h1 : A * 2 * 516 = 2 * (A * 516) := by rw [Nat.mul_comm A 2, Nat.mul_assoc]
      rw [h1]
      have h2 : 2 * (A * 516) < 2 * B := Nat.mul_lt_mul_of_pos_left ih' (by decide)
      have h3 : 2 * B ≤ B * 3 := by rw [Nat.mul_comm B 3]; exact Nat.mul_le_mul_right B (by decide)
      exact Nat.lt_of_lt_of_le h2 h3

/-- A node of height `h` and count `W` with `3 ^ h ≤ 2 ^ h * W` and `W ≤ 516` has height at most
15. -/
theorem height_le_15 (h W : Nat) (hg : 3 ^ h ≤ 2 ^ h * W) (hW : W ≤ 516) : h ≤ 15 := by
  refine Classical.byContradiction fun hlt => ?_
  have h1 := pow_516_lt h (by omega)
  have h2 : 2 ^ h * W ≤ 2 ^ h * 516 := Nat.mul_le_mul_left _ hW
  omega

/-- The growth inequality survives a merge of two roots whose counts are within a factor of 2. -/
theorem growth_merge (Ha Hb Wa Wb : Nat) (ha : 3 ^ Ha ≤ 2 ^ Ha * Wa) (hb : 3 ^ Hb ≤ 2 ^ Hb * Wb)
    (hab : Wa ≤ 2 * Wb) (hba : Wb ≤ 2 * Wa) :
    3 ^ (1 + max Ha Hb) ≤ 2 ^ (1 + max Ha Hb) * (Wa + Wb) := by
  rcases Nat.le_total Hb Ha with h | h
  · rw [Nat.max_eq_left h, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
    have h1 : 3 * 3 ^ Ha ≤ 3 * (2 ^ Ha * Wa) := Nat.mul_le_mul_left _ ha
    have h2 : 2 ^ Ha * (3 * Wa) ≤ 2 ^ Ha * (2 * (Wa + Wb)) := Nat.mul_le_mul_left _ (by omega)
    have e1 : 3 * (2 ^ Ha * Wa) = 2 ^ Ha * (3 * Wa) := Nat.mul_left_comm _ _ _
    have e2 : 2 * 2 ^ Ha * (Wa + Wb) = 2 ^ Ha * (2 * (Wa + Wb)) := by
      rw [Nat.mul_comm 2 (2 ^ Ha), Nat.mul_assoc]
    omega
  · rw [Nat.max_eq_right h, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.pow_one]
    have h1 : 3 * 3 ^ Hb ≤ 3 * (2 ^ Hb * Wb) := Nat.mul_le_mul_left _ hb
    have h2 : 2 ^ Hb * (3 * Wb) ≤ 2 ^ Hb * (2 * (Wa + Wb)) := Nat.mul_le_mul_left _ (by omega)
    have e1 : 3 * (2 ^ Hb * Wb) = 2 ^ Hb * (3 * Wb) := Nat.mul_left_comm _ _ _
    have e2 : 2 * 2 ^ Hb * (Wa + Wb) = 2 ^ Hb * (2 * (Wa + Wb)) := by
      rw [Nat.mul_comm 2 (2 ^ Hb), Nat.mul_assoc]
    omega

/-- `ADDWEIGHTS` adds the counts, plus at most 1 (the `|` with `1 + MYMAX(...)` carries into the
count only when the height byte is 255). -/
theorem addWeights_le (w1 w2 : Nat) (h1 : w1 < 2 ^ 31) (h2 : w2 < 2 ^ 31) :
    addWeights w1 w2 / 256 ≤ w1 / 256 + w2 / 256 + 1 := by
  unfold addWeights
  rw [and_mask_hi w1 (by omega), and_mask_hi w2 (by omega), and_mask_lo, and_mask_lo]
  have hm : max (w1 % 256) (w2 % 256) ≤ 255 := by
    have := Nat.mod_lt w1 (show 256 > 0 by decide)
    have := Nat.mod_lt w2 (show 256 > 0 by decide)
    rcases Nat.le_total (w1 % 256) (w2 % 256) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  have := or_le_add32 (256 * (w1 / 256) + 256 * (w2 / 256)) (1 + max (w1 % 256) (w2 % 256))
    (by omega) (by omega)
  omega

/-- A weight below `2 ^ 31` is below `2 ^ 32`. -/
theorem lt32_of_lt31 (w : Nat) (h : w < 2 ^ 31) : w < 2 ^ 32 := by omega

/-! ## The forest of the merge loop (`proofs/.../Huffman/Merge.lean`) -/

/-- Node `x` is a root of the forest built so far: one of the nodes `1 .. nNodes` without a
parent. -/
@[expose] def IsRoot (nNodes : Nat) (parent : Array Nat) (x : Nat) : Prop :=
  1 ≤ x ∧ x ≤ nNodes ∧ parent[x]! = 0

instance (nNodes : Nat) (parent : Array Nat) (x : Nat) : Decidable (IsRoot nNodes parent x) := by
  unfold IsRoot
  infer_instance

/-- The counts (`w / 256`) of the roots among the nodes `1 .. N`. -/
@[expose] def rootCnt (parent weight : Array Nat) (N : Nat) : Nat :=
  rsum (fun x => if parent[x]! = 0 then weight[x]! / 256 else 0) N

/-- Two different roots' counts are at most the roots' total. -/
theorem rootCnt_two (parent weight : Array Nat) (N n1 n2 : Nat) (hr1 : IsRoot N parent n1)
    (hr2 : IsRoot N parent n2) (hne : n1 ≠ n2) :
    weight[n1]! / 256 + weight[n2]! / 256 ≤ rootCnt parent weight N := by
  have h := le_rsum_two (fun x => if parent[x]! = 0 then weight[x]! / 256 else 0) N n1 n2
    hr1.1 hr1.2.1 hr2.1 hr2.2.1 hne
  simp only [hr1.2.2, hr2.2.2, ↓reduceIte] at h
  exact h

/-- One merge: the roots `n1 ≠ n2` get the parent `N + 1`, whose weight is `wc`. -/
theorem rootCnt_merge (weight weight' parent parent' : Array Nat) (N n1 n2 wc : Nat)
    (hr1 : IsRoot N parent n1) (hr2 : IsRoot N parent n2) (hne : n1 ≠ n2)
    (hw' : ∀ x, weight'[x]! = if x = N + 1 then wc else weight[x]!)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) :
    rootCnt parent' weight' (N + 1) + weight[n1]! / 256 + weight[n2]! / 256 =
      rootCnt parent weight N + wc / 256 := by
  obtain ⟨h11, h12, h13⟩ := hr1
  obtain ⟨h21, h22, h23⟩ := hr2
  unfold rootCnt
  rw [rsum_succ]
  have hp1 : parent'[N + 1]! = 0 := by
    rw [hpar, if_neg (show ¬ (N + 1 = n1 ∨ N + 1 = n2) by omega), hpc]
  have hw1 : weight'[N + 1]! = wc := by rw [hw', if_pos rfl]
  have hN1 : (if parent'[N + 1]! = 0 then weight'[N + 1]! / 256 else 0) = wc / 256 := by
    rw [hp1, hw1, if_pos rfl]
  rw [hN1]
  -- the roots' terms with `n1` taken out, then with `n2` too
  have e1 := rsum_update (fun x => if parent[x]! = 0 then weight[x]! / 256 else 0)
    (fun x => if x = n1 then 0 else if parent[x]! = 0 then weight[x]! / 256 else 0) N n1 h11 h12
    (fun x _ _ hx => by simp only [hx, ↓reduceIte])
  have e2 := rsum_update
    (fun x => if x = n1 then 0 else if parent[x]! = 0 then weight[x]! / 256 else 0)
    (fun x => if parent'[x]! = 0 then weight'[x]! / 256 else 0) N n2 h21 h22
    (fun x _ hx2 hx => by
      by_cases hx1 : x = n1
      · simp only [hx1, ↓reduceIte, hpar, true_or]
        rw [if_neg (by omega)]
      · simp only [hx1, ↓reduceIte, hpar, hx, or_self, hw', show ¬ x = N + 1 by omega])
  have hg2 : (if parent'[n2]! = 0 then weight'[n2]! / 256 else 0) = 0 := by
    rw [hpar, if_pos (Or.inr rfl), if_neg (by omega)]
  have hm1 : (if n1 = n1 then 0 else if parent[n1]! = 0 then weight[n1]! / 256 else 0) = 0 :=
    if_pos rfl
  have hf1 : (if parent[n1]! = 0 then weight[n1]! / 256 else 0) = weight[n1]! / 256 := by
    rw [h13, if_pos rfl]
  have hm2 : (if n2 = n1 then 0 else if parent[n2]! = 0 then weight[n2]! / 256 else 0) =
      weight[n2]! / 256 := by
    rw [if_neg (fun h => hne h.symm), h23, if_pos rfl]
  rw [hm1, hf1] at e1
  rw [hg2, hm2] at e2
  omega

/-- The leaves are light: every leaf weight `w0[i]` (`1 ≤ i ≤ α`) is a count of 1 or 2 shifted by
8, the counts the scaling of `huffman.c:142-146` leaves alone (`1 + 1 / 2 = 1`, `1 + 2 / 2 = 2`). -/
@[expose] def Light (α : Nat) (w0 : Array Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ α → 256 ≤ w0[i]! ∧ w0[i]! % 256 = 0 ∧ w0[i]! ≤ 512

/-- What the merging keeps true when the leaves are light: a root of height `h` (the low byte of
its weight) and count `W` (the weight divided by 256) has `(3 / 2) ^ h ≤ W`; the counts of two
roots are within a factor of 2; a parent is higher than its child; the roots' counts add up to at
most `2 α`. -/
structure SmallInv (α : Nat) (weight : Array Nat) (nNodes : Nat) (parent : Array Nat) : Prop where
  /-- A root of height `h` has count at least `(3 / 2) ^ h`. -/
  growth : ∀ x, IsRoot nNodes parent x →
    3 ^ (weight[x]! % 256) ≤ 2 ^ (weight[x]! % 256) * (weight[x]! / 256)
  /-- The counts of two roots are within a factor of 2. -/
  ratio : ∀ x y, IsRoot nNodes parent x → IsRoot nNodes parent y →
    weight[x]! / 256 ≤ 2 * (weight[y]! / 256)
  /-- A parent is higher than its child. -/
  height : ∀ x : Nat, parent[x]! ≠ 0 → weight[x]! % 256 + 1 ≤ weight[parent[x]!]! % 256
  /-- The counts of the roots add up to at most `2 α`. -/
  total : rootCnt parent weight nNodes ≤ 2 * α

/-- What the merge loop keeps true (`huffman.c:100-110`), for `α` leaves whose weights `w0` have
counts adding up to at most `T`: the sizes; `nNodes + nHeap = 2 α`; the sentinels; the leaf
weights untouched; the heap in heap order holding each root once and nothing else; the parents
later, inner nodes; every weight below `2 ^ 31` and the roots' counts at most
`T + (nNodes - α)`; and the light case's `SmallInv`. -/
structure MInv (α T : Nat) (w0 weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    Prop where
  /-- Size of `weight`. -/
  wsize : weight.size = 2 * α + 2
  /-- Size of `heap`. -/
  hsize : heap.size = α + 2
  /-- Size of `parent`. -/
  psize : parent.size = 2 * α + 2
  /-- Every merge adds one node and removes one root. -/
  count : nNodes + nHeap = 2 * α
  /-- There is always a root. -/
  hpos : 1 ≤ nHeap
  /-- There are at most `α` roots. -/
  hle : nHeap ≤ α
  /-- The sentinel of the heap. -/
  heap0 : heap[0]! = 0
  /-- The sentinel weight. -/
  weight0 : weight[0]! = 0
  /-- The weights of the leaves are those the loop started with. -/
  leaves : ∀ i, 1 ≤ i → i ≤ α → weight[i]! = w0[i]!
  /-- The heap is in heap order. -/
  order : HeapOrd heap weight nHeap
  /-- The heap holds each root once and nothing else. -/
  roots : ∀ x, cnt heap nHeap x = if IsRoot nNodes parent x then 1 else 0
  /-- A parent is a larger node, an inner node. -/
  valid : ∀ x : Nat, parent[x]! ≠ 0 → 1 ≤ x ∧ α < parent[x]! ∧ x < parent[x]! ∧ parent[x]! ≤ nNodes
  /-- Every weight is below `2 ^ 31`. -/
  wlt : ∀ j : Nat, weight[j]! < 2 ^ 31
  /-- The counts of the roots add up to at most `T + (nNodes - α)`. -/
  sum : rootCnt parent weight nNodes ≤ T + (nNodes - α)
  /-- The light case. -/
  small : Light α w0 → SmallInv α weight nNodes parent

/-- The state the merge loop starts from: the heap of the leaves (`huffman.c:91-96`), no parents
(`huffman.c:92`). -/
theorem MInv_init (α T : Nat) (w0 : Array Nat) (hα : 1 ≤ α) (hw : w0.size = 2 * α + 2)
    (hw0 : w0[0]! = 0) (hwlt : ∀ j : Nat, w0[j]! < 2 ^ 31)
    (hT : rsum (fun x => w0[x]! / 256) α ≤ T) (heap : Array Nat) (hhs : heap.size = α + 2)
    (hh0 : heap[0]! = 0) (hord : HeapOrd heap w0 α)
    (hcnt : ∀ x, cnt heap α x = if 1 ≤ x ∧ x ≤ α then 1 else 0) :
    MInv α T w0 w0 α α heap (Array.replicate (2 * α + 2) 0) := by
  have hp : ∀ x : Nat, (Array.replicate (2 * α + 2) 0)[x]! = 0 := by
    intro x
    rw [getElem!_replicate]
    split <;> rfl
  have hrc : rootCnt (Array.replicate (2 * α + 2) 0) w0 α = rsum (fun x => w0[x]! / 256) α := by
    unfold rootCnt
    exact rsum_congr _ _ α (fun x _ _ => by simp only [hp x, ↓reduceIte])
  refine ⟨hw, hhs, by simp, by omega, hα, Nat.le_refl _, hh0, hw0, fun i _ _ => rfl, hord,
    fun x => ?_, fun x h => absurd (hp x) h, hwlt, by rw [hrc]; omega, fun hl => ?_⟩
  · rw [hcnt x]
    have : IsRoot α (Array.replicate (2 * α + 2) 0) x ↔ (1 ≤ x ∧ x ≤ α) := by
      unfold IsRoot
      simp only [hp x, and_true]
    by_cases h : 1 ≤ x ∧ x ≤ α
    · rw [ite_of_true h, ite_of_true (this.mpr h)]
    · rw [ite_of_false h, ite_of_false (fun h' => h (this.mp h'))]
  · refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x hx => absurd (hp x) hx, ?_⟩
    · obtain ⟨h1, h2, _⟩ := hx
      obtain ⟨l1, l2, l3⟩ := hl x h1 h2
      have : w0[x]! / 256 ≥ 1 := by omega
      rw [l2]
      simp only [Nat.pow_zero, Nat.one_mul]
      omega
    · obtain ⟨h1, h2, _⟩ := hx
      obtain ⟨h3, h4, _⟩ := hy
      obtain ⟨l1, l2, l3⟩ := hl x h1 h2
      obtain ⟨m1, m2, m3⟩ := hl y h3 h4
      omega
    · rw [hrc]
      have := rsum_le (fun x => w0[x]! / 256) (fun _ => 2) α
        (fun x h1 h2 => by have := hl x h1 h2; omega)
      rw [rsum_const] at this
      omega

/-! ## One pass of the merge loop -/

/-- The heap-level effect of one pass of the merge loop (`huffman.c:101-109`): the root is
removed twice and the new node put in. `n1` and `n2` are the two removed nodes: roots of the
forest, different, and no heavier than any other root; `h3` is the new heap, in heap order for
the weights `w'`. -/
theorem step_heap (heap weight w' : Array Nat) (n c : Nat) (hn : 2 ≤ n) (hns : n < heap.size)
    (hsent : w'[heap[0]!]! = 0) (hord : HeapOrd heap weight n)
    (hone : ∀ x, cnt heap n x ≤ 1) (hlt : ∀ x, 0 < cnt heap n x → x < c)
    (hw' : ∀ x, x < c → w'[x]! = weight[x]!)
    (n1 n2 : Nat) (h1 h2 h3 : Array Nat) (e1 : n1 = heap[1]!)
    (e2 : h1 = downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1) (e3 : n2 = h1[1]!)
    (e4 : h2 = downHeap (h1.set! 1 h1[n - 1]!) weight (n - 1 - 1) 1)
    (e5 : h3 = upHeap (h2.set! (n - 1 - 1 + 1) c) w' (n - 1 - 1 + 1)) :
    0 < cnt heap n n1 ∧ 0 < cnt heap n n2 ∧ n1 ≠ n2 ∧
    (∀ x, 0 < cnt heap n x → weight[n1]! ≤ weight[x]!) ∧
    (∀ x, 0 < cnt heap n x → x ≠ n1 → weight[n2]! ≤ weight[x]!) ∧
    h3.size = heap.size ∧ HeapOrd h3 w' (n - 1) ∧ h3[0]! = heap[0]! ∧
    (∀ x, cnt h3 (n - 1) x + (if n1 = x then 1 else 0) + (if n2 = x then 1 else 0) =
      cnt heap n x + (if c = x then 1 else 0)) := by
  have hn' : n - 1 - 1 + 1 = n - 1 := by omega
  obtain ⟨p1s, p1o, p1c, p10⟩ := pop_spec heap weight n (by omega) hns hord
  rw [← e2, ← e1] at p1c
  rw [← e2] at p1s p1o p10
  obtain ⟨p2s, p2o, p2c, p20⟩ := pop_spec h1 weight (n - 1) (by omega) (by omega) p1o
  rw [← e3] at p2c
  rw [← e4] at p2s p2o p2c p20
  -- n1 and n2 are in the heap
  have hn1 : 0 < cnt heap n n1 :=
    (cnt_pos_iff heap n n1).mpr ⟨1, Nat.le_refl _, by omega, e1.symm⟩
  have hn2' : 0 < cnt h1 (n - 1) n2 :=
    (cnt_pos_iff h1 (n - 1) n2).mpr ⟨1, Nat.le_refl _, by omega, e3.symm⟩
  have hn2 : 0 < cnt heap n n2 := by
    have := p1c n2
    omega
  have hne : n1 ≠ n2 := by
    intro heq
    have a1 := p1c n2
    have a2 := hone n2
    rw [heq, ite_of_true rfl] at a1
    omega
  refine ⟨hn1, hn2, hne, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi1, hi2, hi3⟩ := (cnt_pos_iff heap n x).mp hx
    have := hord.key_one_le i hi1 hi2
    unfold key at this
    rw [← e1, hi3] at this
    exact this
  · intro x hx hxn
    have hc1 : 0 < cnt h1 (n - 1) x := by
      have := p1c x
      have h0 : ¬ (n1 = x) := fun h => hxn h.symm
      rw [ite_of_false h0] at this
      omega
    obtain ⟨i, hi1, hi2, hi3⟩ := (cnt_pos_iff h1 (n - 1) x).mp hc1
    have := p1o.key_one_le i hi1 hi2
    unfold key at this
    rw [← e3, hi3] at this
    exact this
  · -- the new heap
    have hbound : ∀ x, 0 < cnt h2 (n - 1 - 1) x → x < c := by
      intro x hx
      apply hlt
      have a1 := p1c x
      have a2 := p2c x
      omega
    have hord2 : HeapOrd h2 w' (n - 1 - 1) := by
      intro i hi1 hi2
      have hk := p2o i hi1 hi2
      have b1 : 0 < cnt h2 (n - 1 - 1) (h2[i / 2]!) :=
        (cnt_pos_iff h2 (n - 1 - 1) _).mpr ⟨i / 2, by omega, by omega, rfl⟩
      have b2 : 0 < cnt h2 (n - 1 - 1) (h2[i]!) :=
        (cnt_pos_iff h2 (n - 1 - 1) _).mpr ⟨i, by omega, hi2, rfl⟩
      unfold key at hk ⊢
      rw [hw' _ (hbound _ b1), hw' _ (hbound _ b2)]
      exact hk
    have hsent2 : w'[h2[0]!]! = 0 := by rw [p20, p10]; exact hsent
    obtain ⟨q1, q2, q3, q4⟩ := push_spec h2 w' (n - 1 - 1) c (by omega) hsent2 hord2
    rw [← e5] at q1 q2 q3 q4
    rw [hn'] at q2 q3
    refine ⟨by omega, q2, by rw [q4, p20, p10], fun x => ?_⟩
    have a1 := p1c x
    have a2 := p2c x
    have a3 := q3 x
    rw [← hn'] at *
    omega

/-- The roots of the forest after a merge of `n1` and `n2` into the node `N + 1`. -/
theorem isRoot_merge (N : Nat) (parent parent' : Array Nat) (n1 n2 : Nat)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) (hn1 : n1 ≤ N) (hn2 : n2 ≤ N) (x : Nat) :
    IsRoot (N + 1) parent' x ↔ x = N + 1 ∨ (IsRoot N parent x ∧ x ≠ n1 ∧ x ≠ n2) := by
  unfold IsRoot
  rw [hpar x]
  by_cases hx : x = N + 1
  · have h0 : ¬ (x = n1 ∨ x = n2) := by omega
    rw [ite_of_false h0, hx, hpc]
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      omega
  · by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12]
      constructor
      · rintro ⟨_, _, h⟩
        omega
      · rintro (h | ⟨_, h1, h2⟩)
        · exact absurd h hx
        · rcases hx12 with h | h
          · exact absurd h h1
          · exact absurd h h2
    · rw [ite_of_false hx12]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Or.inr ⟨⟨h1, by omega, h3⟩, fun h => hx12 (Or.inl h), fun h => hx12 (Or.inr h)⟩
      · rintro (h | ⟨⟨h1, h2, h3⟩, _, _⟩)
        · exact absurd h hx
        · exact ⟨h1, by omega, h3⟩

/-- One merge keeps `SmallInv`: the new node has the sum of the counts and one more than the
greater height, and the merged roots are the two lightest, so the counts stay within a factor of 2
and the growth inequality follows from that of the children. -/
theorem small_step (α : Nat) (weight weight' : Array Nat) (N : Nat) (parent parent' : Array Nat)
    (n1 n2 wc : Nat) (hα : α ≤ 258) (hsm : SmallInv α weight N parent)
    (hvalid : ∀ x : Nat, parent[x]! ≠ 0 → x < parent[x]! ∧ parent[x]! ≤ N)
    (hr1 : IsRoot N parent n1) (hr2 : IsRoot N parent n2) (hne : n1 ≠ n2)
    (hmin1 : ∀ x, IsRoot N parent x → weight[n1]! ≤ weight[x]!)
    (hmin2 : ∀ x, IsRoot N parent x → x ≠ n1 → weight[n2]! ≤ weight[x]!)
    (hwc : wc = addWeights weight[n1]! weight[n2]!)
    (hw' : ∀ x, weight'[x]! = if x = N + 1 then wc else weight[x]!)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) :
    SmallInv α weight' (N + 1) parent' := by
  have hroot := isRoot_merge N parent parent' n1 n2 hpar hpc hr1.2.1 hr2.2.1
  obtain ⟨h11, h12, h13⟩ := hr1
  obtain ⟨h21, h22, h23⟩ := hr2
  -- the counts of the two merged roots, and of the roots after the merge
  have htot := hsm.total
  have hpair := rootCnt_two parent weight N n1 n2 ⟨h11, h12, h13⟩ ⟨h21, h22, h23⟩ hne
  have hrc := rootCnt_merge weight weight' parent parent' N n1 n2 wc ⟨h11, h12, h13⟩
    ⟨h21, h22, h23⟩ hne hw' hpar hpc
  have hWsum : weight[n1]! / 256 + weight[n2]! / 256 ≤ 2 * α := by omega
  -- the bytes of the two merged roots
  have hg1 := hsm.growth n1 ⟨h11, h12, h13⟩
  have hg2 := hsm.growth n2 ⟨h21, h22, h23⟩
  have hH1 := height_le_15 _ _ hg1 (by omega)
  have hH2 := height_le_15 _ _ hg2 (by omega)
  have hlt1 : weight[n1]! < 2 ^ 32 := by omega
  have hlt2 : weight[n2]! < 2 ^ 32 := by omega
  have hwc' := addWeights_eq _ _ hlt1 hlt2 (by omega)
  rw [show ((weight[n1]! &&& 0xffffff00) + (weight[n2]! &&& 0xffffff00) |||
      1 + max (weight[n1]! &&& 0xff) (weight[n2]! &&& 0xff)) = wc by rw [hwc]; rfl] at hwc'
  have hwcd : wc / 256 = weight[n1]! / 256 + weight[n2]! / 256 := by omega
  have hwcm : wc % 256 = 1 + max (weight[n1]! % 256) (weight[n2]! % 256) := by omega
  have hmin1' : ∀ x, IsRoot N parent x → weight[n1]! / 256 ≤ weight[x]! / 256 :=
    fun x hx => Nat.div_le_div_right (hmin1 x hx)
  have hmin2' : ∀ x, IsRoot N parent x → x ≠ n1 → weight[n2]! / 256 ≤ weight[x]! / 256 :=
    fun x hx hxn => Nat.div_le_div_right (hmin2 x hx hxn)
  have hw'old : ∀ x, x ≤ N → weight'[x]! = weight[x]! := by
    intro x hx
    rw [hw' x, ite_of_false (by omega)]
  have hw'new : weight'[N + 1]! = wc := by rw [hw', ite_of_true rfl]
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x hx => ?_, ?_⟩
  · -- growth
    rcases (hroot x).mp hx with h | ⟨hx', hx1, hx2⟩
    · subst h
      rw [hw'new, hwcd, hwcm]
      exact growth_merge _ _ _ _ hg1 hg2 (hsm.ratio _ _ ⟨h11, h12, h13⟩ ⟨h21, h22, h23⟩)
        (hsm.ratio _ _ ⟨h21, h22, h23⟩ ⟨h11, h12, h13⟩)
    · rw [hw'old x hx'.2.1]
      exact hsm.growth x hx'
  · -- ratio
    rcases (hroot x).mp hx with hx0 | ⟨hx', hx1, hx2⟩ <;>
      rcases (hroot y).mp hy with hy0 | ⟨hy', hy1, hy2⟩
    · subst hx0; subst hy0; omega
    · subst hx0
      rw [hw'new, hw'old y hy'.2.1, hwcd]
      have := hmin2' y hy' hy1
      have := hmin1' n2 ⟨h21, h22, h23⟩
      omega
    · subst hy0
      rw [hw'new, hw'old x hx'.2.1, hwcd]
      have := hsm.ratio x n1 hx' ⟨h11, h12, h13⟩
      omega
    · rw [hw'old x hx'.2.1, hw'old y hy'.2.1]
      exact hsm.ratio x y hx' hy'
  · -- height
    rw [hpar x] at hx ⊢
    by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12] at hx ⊢
      rw [hw'new]
      rcases hx12 with h | h
      · subst h
        rw [hw'old _ h12, hwcm]
        omega
      · subst h
        rw [hw'old _ h22, hwcm]
        omega
    · rw [ite_of_false hx12] at hx ⊢
      obtain ⟨hv1, hv2⟩ := hvalid x hx
      rw [hw'old x (by omega), hw'old _ hv2]
      exact hsm.height x hx
  · -- total
    show rootCnt parent' weight' (N + 1) ≤ 2 * α
    omega

/-- Setting the parent of two nodes. -/
theorem parent_get (parent : Array Nat) (n1 n2 c x : Nat) (h1 : n1 < parent.size)
    (h2 : n2 < parent.size) :
    ((parent.set! n1 c).set! n2 c)[x]! = if x = n1 ∨ x = n2 then c else parent[x]! := by
  rw [getElem!_set!, Array.size_set!, getElem!_set!]
  by_cases hx2 : n2 = x
  · rw [ite_of_true ⟨hx2, h2⟩, ite_of_true (Or.inr hx2.symm)]
  · rw [ite_of_false (fun h => hx2 h.1)]
    by_cases hx1 : n1 = x
    · rw [ite_of_true ⟨hx1, h1⟩, ite_of_true (Or.inl hx1.symm)]
    · rw [ite_of_false (fun h => hx1 h.1)]
      have hn : ¬ (x = n1 ∨ x = n2) := by
        rintro (h | h)
        · exact hx1 h.symm
        · exact hx2 h.symm
      rw [ite_of_false hn]

/-- One pass of the merge loop keeps `MInv`: the two lightest roots become the children of a new
node. -/
theorem mergeStep_inv (α T : Nat) (w0 weight : Array Nat) (N n : Nat) (heap parent : Array Nat)
    (hα258 : α ≤ 258) (hT : T + α ≤ 2 ^ 23) (h : MInv α T w0 weight N n heap parent) (hn : 1 < n)
    (weight' : Array Nat) (N' n' : Nat) (heap' parent' : Array Nat)
    (heq : mergeStep weight N n heap parent = (weight', N', n', heap', parent')) :
    MInv α T w0 weight' N' n' heap' parent' := by
  simp only [mergeStep, Prod.mk.injEq] at heq
  obtain ⟨hw', hN', hn', hheap', hparent'⟩ := heq
  subst hN' hn'
  generalize hn1 : heap[1]! = n1 at hw' hheap' hparent'
  generalize hh1 : downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1 = h1 at hw' hheap' hparent'
  generalize hn2 : h1[1]! = n2 at hw' hheap' hparent'
  generalize hh2 : downHeap (h1.set! 1 h1[n - 1]!) weight (n - 1 - 1) 1 = h2 at hheap'
  generalize hwc : addWeights weight[n1]! weight[n2]! = wc at hw' hheap'
  subst hw'
  have hone : ∀ x, cnt heap n x ≤ 1 := by
    intro x
    rw [h.roots x]
    split <;> omega
  have hcr : ∀ x, 0 < cnt heap n x → IsRoot N parent x := by
    intro x hx
    refine Classical.byContradiction fun hnr => ?_
    rw [h.roots x, ite_of_false hnr] at hx
    omega
  have hcr' : ∀ x, IsRoot N parent x → 0 < cnt heap n x := by
    intro x hx
    rw [h.roots x, ite_of_true hx]
    omega
  have hlt : ∀ x, 0 < cnt heap n x → x < N + 1 := fun x hx => by
    have := (hcr x hx).2.1
    omega
  have hcw : N + 1 < weight.size := by
    have := h.wsize
    have := h.count
    omega
  have hwget : ∀ x, (weight.set! (N + 1) wc)[x]! = if x = N + 1 then wc else weight[x]! := by
    intro x
    rw [getElem!_set!]
    by_cases hx : N + 1 = x
    · rw [ite_of_true ⟨hx, hcw⟩, ite_of_true hx.symm]
    · rw [ite_of_false (fun h' => hx h'.1), ite_of_false (fun h' => hx h'.symm)]
  have hw'lt : ∀ x, x < N + 1 → (weight.set! (N + 1) wc)[x]! = weight[x]! := fun x hx => by
    rw [hwget x, ite_of_false (by omega)]
  have hsent : (weight.set! (N + 1) wc)[heap[0]!]! = 0 := by
    rw [h.heap0, hw'lt 0 (by omega)]
    exact h.weight0
  have hnle : n < heap.size := by
    rw [h.hsize]
    have := h.hle
    omega
  obtain ⟨s1, s2, sne, smin1, smin2, ssize, sord, s0, scnt⟩ := step_heap heap weight
    (weight.set! (N + 1) wc) n (N + 1) (by omega) hnle hsent h.order hone hlt hw'lt n1 n2 h1 h2
    heap' hn1.symm hh1.symm hn2.symm hh2.symm hheap'.symm
  have hr1 := hcr n1 s1
  have hr2 := hcr n2 s2
  have hpc : parent[N + 1]! = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := h.valid (N + 1) hne
    omega
  have hn1p : n1 < parent.size := by
    have := h.psize
    have := hr1.2.1
    have := h.count
    omega
  have hn2p : n2 < parent.size := by
    have := h.psize
    have := hr2.2.1
    have := h.count
    omega
  have hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]! := by
    intro x
    rw [← hparent']
    exact parent_get parent n1 n2 (N + 1) x hn1p hn2p
  have hroot := isRoot_merge N parent parent' n1 n2 hpar hpc hr1.2.1 hr2.2.1
  have hnN : α ≤ N := by
    have := h.count
    have := h.hle
    omega
  have e : n - 1 - 1 + 1 = n - 1 := by omega
  rw [e]
  have hw12 : weight[n1]! < 2 ^ 31 ∧ weight[n2]! < 2 ^ 31 := ⟨h.wlt n1, h.wlt n2⟩
  have hcount0 := h.count
  have hwcle : wc / 256 ≤ weight[n1]! / 256 + weight[n2]! / 256 + 1 := by
    rw [← hwc]
    exact addWeights_le _ _ hw12.1 hw12.2
  have hpair := rootCnt_two parent weight N n1 n2 hr1 hr2 sne
  have hrcm := rootCnt_merge weight (weight.set! (N + 1) wc) parent parent' N n1 n2 wc hr1 hr2 sne
    hwget hpar hpc
  have hsum := h.sum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sord, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_set!]
    exact h.wsize
  · rw [ssize]
    exact h.hsize
  · rw [← hparent', Array.size_set!, Array.size_set!]
    exact h.psize
  · have := h.count
    omega
  · omega
  · have := h.hle
    omega
  · rw [s0]
    exact h.heap0
  · rw [hw'lt 0 (by omega)]
    exact h.weight0
  · intro i hi1 hi2
    rw [hw'lt i (by omega)]
    exact h.leaves i hi1 hi2
  · -- the heap holds each root once
    intro x
    have a := scnt x
    rw [h.roots x] at a
    by_cases hA : x = N + 1
    · have hP : IsRoot (N + 1) parent' x := (hroot x).mpr (Or.inl hA)
      have hnr : ¬ IsRoot N parent x := by
        rintro ⟨_, h2, _⟩
        omega
      have i1 : ¬ (n1 = x) := by
        have := hr1.2.1
        omega
      have i2 : ¬ (n2 = x) := by
        have := hr2.2.1
        omega
      have i0 : N + 1 = x := hA.symm
      rw [ite_of_false hnr, ite_of_false i1, ite_of_false i2, ite_of_true i0] at a
      rw [ite_of_true hP]
      omega
    · have j0 : ¬ (N + 1 = x) := fun h' => hA h'.symm
      rw [ite_of_false j0] at a
      by_cases hB : x = n1
      · have hnr : ¬ IsRoot (N + 1) parent' x := by
          intro hr
          rcases (hroot x).mp hr with h0 | ⟨_, h3, _⟩
          · exact hA h0
          · exact h3 hB
        have i1 : n1 = x := hB.symm
        have i2 : ¬ (n2 = x) := fun h2 => sne (hB.symm.trans h2.symm)
        have hxr : IsRoot N parent x := by rw [hB]; exact hr1
        rw [ite_of_true i1, ite_of_false i2, ite_of_true hxr] at a
        rw [ite_of_false hnr]
        omega
      · have i1 : ¬ (n1 = x) := fun h' => hB h'.symm
        by_cases hC : x = n2
        · have hnr : ¬ IsRoot (N + 1) parent' x := by
            intro hr
            rcases (hroot x).mp hr with h0 | ⟨_, _, h4⟩
            · exact hA h0
            · exact h4 hC
          have i2 : n2 = x := hC.symm
          have hxr : IsRoot N parent x := by rw [hC]; exact hr2
          rw [ite_of_false i1, ite_of_true i2, ite_of_true hxr] at a
          rw [ite_of_false hnr]
          omega
        · have i2 : ¬ (n2 = x) := fun h' => hC h'.symm
          rw [ite_of_false i1, ite_of_false i2] at a
          by_cases hD : IsRoot N parent x
          · have hP : IsRoot (N + 1) parent' x := (hroot x).mpr (Or.inr ⟨hD, hB, hC⟩)
            rw [ite_of_true hD] at a
            rw [ite_of_true hP]
            omega
          · have hP : ¬ IsRoot (N + 1) parent' x := by
              intro hr
              rcases (hroot x).mp hr with h0 | ⟨h5, _, _⟩
              · exact hA h0
              · exact hD h5
            rw [ite_of_false hD] at a
            rw [ite_of_false hP]
            omega
  · -- the parents
    intro x hx
    rw [hpar x] at hx ⊢
    by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12] at hx ⊢
      have hxr : IsRoot N parent x := by
        rcases hx12 with h' | h'
        · rw [h']
          exact hr1
        · rw [h']
          exact hr2
      have := hxr.1
      have := hxr.2.1
      exact ⟨hxr.1, by omega, by omega, Nat.le_refl _⟩
    · rw [ite_of_false hx12] at hx ⊢
      obtain ⟨a1, a2, a3, a4⟩ := h.valid x hx
      exact ⟨a1, a2, a3, by omega⟩
  · -- every weight below `2 ^ 31`
    intro j
    rw [hwget j]
    split
    · have : wc / 256 ≤ T + α - 1 := by omega
      omega
    · exact h.wlt j
  · -- the roots' counts
    show rootCnt parent' (weight.set! (N + 1) wc) (N + 1) ≤ T + (N + 1 - α)
    omega
  · -- the light case
    intro hl
    exact small_step α weight (weight.set! (N + 1) wc) N parent parent' n1 n2 wc hα258
      (h.small hl) (fun x hx => ⟨(h.valid x hx).2.2.1, (h.valid x hx).2.2.2⟩) hr1 hr2 sne
      (fun x hx => smin1 x (hcr' x hx)) (fun x hx hxn => smin2 x (hcr' x hx) hxn) hwc.symm hwget
      hpar hpc

theorem mergeStep_nHeap (weight : Array Nat) (N n : Nat) (heap parent : Array Nat) :
    (mergeStep weight N n heap parent).2.2.1 = n - 1 - 1 + 1 := rfl

/-- The merge loop ends with the invariant and one root left (`huffman.c:100`). -/
theorem mergeLoop_inv (α T : Nat) (w0 weight : Array Nat) (N n : Nat) (heap parent : Array Nat)
    (hα258 : α ≤ 258) (hT : T + α ≤ 2 ^ 23) (h : MInv α T w0 weight N n heap parent) :
    MInv α T w0 (mergeLoop weight N n heap parent).1 (mergeLoop weight N n heap parent).2.1
      (mergeLoop weight N n heap parent).2.2.1 (mergeLoop weight N n heap parent).2.2.2.1
      (mergeLoop weight N n heap parent).2.2.2.2 ∧
    (mergeLoop weight N n heap parent).2.2.1 ≤ 1 := by
  rw [mergeLoop_eq]
  refine forIn_loop_rel (fun s : MState => MInv α T w0 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun _ r => MInv α T w0 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ r.2.2.1 ≤ 1)
    (fun s => s.2.2.1) mergeBody ?_ ?_ (weight, N, n, heap, parent) h
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
    · rw [ite_of_false hgt] at hv
      cases hv
      exact ⟨hb, by omega⟩
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
      refine ⟨mergeStep_inv α T w0 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 hα258 hT hb hgt _ _ _ _ _
        rfl, ?_, fun r hr => hr⟩
      rw [mergeStep_nHeap]
      omega
    · rw [ite_of_false hgt] at hv
      cases hv

/-- With one root left, that root is the last node `nNodes = 2 α - 1`. -/
theorem final_root (α T : Nat) (w0 weight : Array Nat) (N : Nat) (heap parent : Array Nat)
    (h : MInv α T w0 weight N 1 heap parent) :
    N = 2 * α - 1 ∧ ∀ x, IsRoot N parent x ↔ x = N := by
  have hN : N = 2 * α - 1 := by
    have := h.count
    have := h.hle
    omega
  have hlast : IsRoot N parent N := by
    have := h.hle
    refine ⟨by omega, Nat.le_refl _, ?_⟩
    refine Classical.byContradiction fun hne => ?_
    have := h.valid N hne
    omega
  refine ⟨hN, fun x => ⟨fun hx => ?_, fun hx => hx ▸ hlast⟩⟩
  have c1 := h.roots x
  have c2 := h.roots N
  rw [ite_of_true hx] at c1
  rw [ite_of_true hlast] at c2
  unfold cnt at c1 c2
  simp only [List.range'_one, List.filter_cons, List.filter_nil] at c1 c2
  by_cases e1 : (heap[1]! == x) = true
  · by_cases e2 : (heap[1]! == N) = true
    · simp only [beq_iff_eq] at e1 e2
      omega
    · rw [ite_of_false e2] at c2
      simp at c2
  · rw [ite_of_false e1] at c1
    simp at c1


end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
