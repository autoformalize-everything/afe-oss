import Bzip2.Proofs.Huffman.Chain
import Bzip2.Proofs.Huffman.Pass
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: reading the code lengths off the parent array

`BZ2_hbMakeCodeLengths` records the Huffman tree in `parent` and, for each leaf `i`, counts the
steps `j` from `i` up to a node without parent (`huffman.c:114-121`); `len[i-1]` is that `j`, and
`tooLong` says that one of them exceeds `maxLen` (`huffman.c:120`). This module shows that
`Pass.lengthsLoop` does that: `depth P x` is the number of steps from `x` to a root, as the
`Reaches` walks of `Chain` define it, and

* `depth_root`, `depth_step`: it is 0 at a node without parent and, when every parent is a larger
  node below `N` (`ValidParents`), one more than the parent's depth at any other node;
* `lengthsLoop_spec`: the lengths loop stores `depth parent i` as entry `i - 1` of `len` for every
  leaf `1 ≤ i ≤ alphaSize`, and its flag is set exactly when one of these depths is above
  `maxLen`.

The inner `while` is `walkLoop`, argued about as a loop that ends: every step goes to a larger
node below `N` (`walkLoop_spec`, by `Loops.forIn_loop_rel`). The outer `for` is a fold over the
leaves, argued about by induction on the number of leaves done (`lengthSteps_spec`).
-/

namespace Bzip2.Proofs.Huffman.Walk

open Bzip2.Proofs.Huffman.Chain Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Loops

/-- The number of steps from `x` to a node without parent: the `d` with `Reaches P x r d`, and an
arbitrary number if no walk from `x` ends (`reaches_depth`: on valid parents there is always a
walk, and `depth` is its number of steps). -/
noncomputable def depth (P : Array Nat) (x : Nat) : Nat :=
  Classical.epsilon (fun d => ∃ r, Reaches P x r d)

theorem depth_eq {P : Array Nat} {x r d : Nat} (h : Reaches P x r d) : depth P x = d := by
  obtain ⟨r', h'⟩ := Classical.epsilon_spec (p := fun d => ∃ r, Reaches P x r d) ⟨d, r, h⟩
  exact (Reaches.unique h' h).2

/-- On valid parents the walk from every node ends, after `depth P x` steps. -/
theorem reaches_depth {P : Array Nat} {N : Nat} (hv : ValidParents P N) (x : Nat) :
    ∃ r, Reaches P x r (depth P x) := by
  obtain ⟨r, d, h, _⟩ := reaches_exists hv (N - x) x rfl
  exact ⟨r, by rw [depth_eq h]; exact h⟩

/-- A node without parent is at depth 0. -/
theorem depth_root {P : Array Nat} {x : Nat} (h : P[x]! = 0) : depth P x = 0 :=
  depth_eq (Reaches.root h)

/-- A node with a parent is one deeper than its parent. -/
theorem depth_step {P : Array Nat} {N x : Nat} (hv : ValidParents P N) (hx : P[x]! ≠ 0) :
    depth P x = depth P P[x]! + 1 := by
  obtain ⟨r, h⟩ := reaches_depth hv P[x]!
  exact depth_eq (Reaches.step hx h)

/-! ### The walk from a leaf -/

/-- The `while` of the lengths loop: from the step count `j` and the node `k`, follow `parent`
while it is nonzero, counting the steps (`huffman.c:118`). -/
def walkLoop (parent : Array Nat) (j k : Nat) : Nat × Nat := Id.run do
  let mut j := j
  let mut k := k
  while parent[k]! != 0 do
    k := parent[k]!
    j := j + 1
  return (j, k)

/-- The body of the `while` loop of `walkLoop`: the state is the step count and the node. -/
def walkBody (parent : Array Nat) (_ : Unit) (s : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=
  if (parent[s.2]! != 0) = true then pure (ForInStep.yield (s.1 + 1, parent[s.2]!))
  else pure (ForInStep.done (s.1, s.2))

theorem walkLoop_eq (parent : Array Nat) (j k : Nat) :
    walkLoop parent j k = forIn Lean.Loop.mk (j, k) (walkBody parent) := by
  unfold walkLoop walkBody
  rfl

/-- The walk ends at the root `r` the nodes reach, and adds the number of its steps to `j`. -/
theorem walkLoop_spec {P : Array Nat} {N : Nat} (hv : ValidParents P N) (j k : Nat) :
    ∃ r d, Reaches P k r d ∧ walkLoop P j k = (j + d, r) := by
  rw [walkLoop_eq]
  refine forIn_loop_rel (β := Nat × Nat) (fun _ => True)
    (fun s r => ∃ ρ d, Reaches P s.2 ρ d ∧ r = (s.1 + d, ρ)) (fun s => N - s.2)
    (walkBody P) ?_ ?_ (j, k) trivial
  · intro b v _ h
    unfold walkBody at h
    split at h
    · cases h
    · rename_i hz
      have h0 : P[b.2]! = 0 := by simpa using hz
      have hv' : v = (b.1, b.2) := by cases h; rfl
      subst hv'
      exact ⟨b.2, 0, Reaches.root h0, rfl⟩
  · intro b v _ h
    unfold walkBody at h
    split at h
    · rename_i hnz
      have hne : P[b.2]! ≠ 0 := by simpa using hnz
      have hv' : v = (b.1 + 1, P[b.2]!) := by cases h; rfl
      subst hv'
      obtain ⟨hlt, hlt'⟩ := hv b.2 hne
      refine ⟨trivial, by simp only; omega, ?_⟩
      rintro r ⟨ρ, d, hr, rfl⟩
      exact ⟨ρ, d + 1, Reaches.step hne hr, Prod.ext (by simp only; omega) rfl⟩
    · cases h

/-- The number of steps the walk from a leaf takes is its depth. -/
theorem walkLoop_fst {P : Array Nat} {N : Nat} (hv : ValidParents P N) (j k : Nat) :
    (walkLoop P j k).1 = j + depth P k := by
  obtain ⟨r, d, hr, he⟩ := walkLoop_spec hv j k
  rw [he, depth_eq hr]

/-! ### The lengths loop -/

/-- One leaf of the lengths loop: its length is stored, and the flag is set when it is above
`maxLen` (`huffman.c:119-120`). -/
def lengthStep (parent : Array Nat) (maxLen : Nat) (b : Array Nat × Bool) (i : Nat) :
    Array Nat × Bool :=
  if (walkLoop parent 0 i).fst > maxLen then (b.fst.set! (i - 1) (walkLoop parent 0 i).fst, true)
  else (b.fst.set! (i - 1) (walkLoop parent 0 i).fst, b.snd)

/-- The lengths loop with the walk of each leaf as a function (`lengthsLoop`, as the loop of
`huffman.c:115-121` with its `while` kept apart). -/
def lengthsLoop' (parent : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    Array Nat × Bool := Id.run do
  let mut len := len
  let mut tooLong := false
  for i in [1:alphaSize + 1] do
    let r := walkLoop parent 0 i
    len := len.set! (i - 1) r.1
    if r.1 > maxLen then tooLong := true
  return (len, tooLong)

theorem lengthsLoop_eq' (parent : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    lengthsLoop parent alphaSize maxLen len = lengthsLoop' parent alphaSize maxLen len := by
  unfold lengthsLoop lengthsLoop' walkLoop
  rfl

theorem lengthsLoop_eq (parent : Array Nat) (alphaSize maxLen : Nat) (len : Array Nat) :
    lengthsLoop parent alphaSize maxLen len =
      (List.range' 1 alphaSize).foldl (lengthStep parent maxLen) (len, false) := by
  rw [lengthsLoop_eq']
  unfold lengthsLoop'
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ite_pure_yield, List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- After the first `m` leaves: the lengths so far are the depths, and the flag says whether one
of those is above `maxLen`. -/
theorem lengthSteps_spec {P : Array Nat} {N : Nat} (hv : ValidParents P N) (maxLen α : Nat)
    (len : Array Nat) (hlen : len.size = α) :
    ∀ m, m ≤ α →
      ((List.range' 1 m).foldl (lengthStep P maxLen) (len, false)).1.size = α ∧
      (∀ i, 1 ≤ i → i ≤ m →
        ((List.range' 1 m).foldl (lengthStep P maxLen) (len, false)).1[i - 1]! = depth P i) ∧
      (((List.range' 1 m).foldl (lengthStep P maxLen) (len, false)).2 = true ↔
        ∃ i, 1 ≤ i ∧ i ≤ m ∧ maxLen < depth P i) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨hlen, fun i h1 h2 => by omega, ?_⟩
    simp only [List.range'_zero, List.foldl_nil, Bool.false_eq_true, false_iff, not_exists]
    intro i h
    omega
  | succ m ih =>
    intro hm
    obtain ⟨hsz, hget, hflag⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set b := (List.range' 1 m).foldl (lengthStep P maxLen) (len, false) with hb
    have e : 1 + 1 * m = m + 1 := by omega
    rw [e]
    have hw := walkLoop_fst hv 0 (m + 1)
    rw [Nat.zero_add] at hw
    unfold lengthStep
    rw [hw]
    have hset : ∀ i, 1 ≤ i → i ≤ m + 1 →
        (b.1.set! (m + 1 - 1) (depth P (m + 1)))[i - 1]! = depth P i := by
      intro i h1 h2
      rw [getElem!_set!]
      by_cases hi : i = m + 1
      · subst hi
        rw [ite_of_true ⟨rfl, by omega⟩]
      · rw [ite_of_false (fun h => hi (by omega))]
        exact hget i h1 (by omega)
    by_cases hc : depth P (m + 1) > maxLen
    · rw [ite_of_true hc]
      refine ⟨by rw [Array.size_set!, hsz], hset, ?_⟩
      simp only [true_iff]
      exact ⟨m + 1, by omega, Nat.le_refl _, hc⟩
    · rw [ite_of_false hc]
      refine ⟨by rw [Array.size_set!, hsz], hset, ?_⟩
      rw [hflag]
      constructor
      · rintro ⟨i, h1, h2, h3⟩
        exact ⟨i, h1, by omega, h3⟩
      · rintro ⟨i, h1, h2, h3⟩
        by_cases hi : i = m + 1
        · subst hi
          exact absurd h3 hc
        · exact ⟨i, h1, by omega, h3⟩

/-- The lengths loop stores the depth of leaf `i` as entry `i - 1` for every leaf `1 ≤ i ≤ α`, and
its flag is set exactly when one of these depths is above `maxLen` (`huffman.c:114-121`). -/
theorem lengthsLoop_spec (parent : Array Nat) (N α maxLen : Nat) (len : Array Nat)
    (hv : ValidParents parent N) (hlen : len.size = α) :
    (lengthsLoop parent α maxLen len).1.size = α ∧
    (∀ i, 1 ≤ i → i ≤ α → (lengthsLoop parent α maxLen len).1[i - 1]! = depth parent i) ∧
    ((lengthsLoop parent α maxLen len).2 = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ α ∧ maxLen < depth parent i) := by
  rw [lengthsLoop_eq]
  exact lengthSteps_spec hv maxLen α len hlen α (Nat.le_refl _)

end Bzip2.Proofs.Huffman.Walk
