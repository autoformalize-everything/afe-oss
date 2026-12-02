import Bzip2.Proofs.Compress.Fallback.Radix

/-!
# The fallback sort's classes for the next round

A round of `fallbackSort` (`blocksort.c:261-313`) begins by giving every start index `a` the class
of the place that holds the rotation `h` bytes on from it (`blocksort.c:266-271`): with the places
`0 .. nblock - 1` in groups of rotations that agree on their first `h` bytes, `eclass[k]` is the
first place of the group of the rotation that starts at `k + h`. The rotations of one group are
then sorted by that class, which orders them by their first `h + h` bytes. The oracle's copy
(`FallbackSort.sort`) writes `eclass[(p[i] + n - h) % n]` for the place `i` instead of C's
`k = fmap[i] - H; if (k < 0) k += nblock`, which is the same for `h ≤ n`.

This module proves, for the loop that fills the classes (`eclassOf`), that the class of `a` is the
rank of the prefix of the rotation `h` bytes on (`eclassOf_spec`), and the arithmetic of rotating
an index that it needs.

* `eclassStep` is one iteration of the loop and `eclassOf` the loop; `Bzip2.Proofs.Compress
  .Fallback.Sort` shows by `rfl` that the oracle's code is `eclassOf`.
* `first_eq_self` and `first_eq_pred` say where a run of equal keys starts: at a place that
  starts a run, and for a place that does not, where the run of the place before starts.
* The invariant of the loop: after the places `0 .. i - 1`, the running group start is the first
  place of the group of `i - 1`, and the class of the start `h` before the one at each place
  `j < i` is the first place of the group of `j`.
-/

namespace Bzip2.Proofs.Compress.Fallback.Eclass

open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Compress.Fallback.Radix
open Bzip2.Proofs.Bwt.CountingSort
open Bzip2.Proofs.Bwt.Prefixes

/-! ### Rotating an index -/

/-- The index `h` before `a` in a block of `n` bytes, which the oracle writes `(a + n - h) % n`, is
`a - h` when that is not below `0` and `a + n - h` when it is. -/
theorem back_eq (n h a : Nat) (ha : a < n) (hh : h ≤ n) :
    (a + n - h) % n = if h ≤ a then a - h else a + n - h := by
  split_ifs with hha
  · rw [show a + n - h = (a - h) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Two indices of the block with the same index `h` before them are equal. -/
theorem back_injective (n h a b : Nat) (ha : a < n) (hb : b < n) (hh : h ≤ n)
    (hab : (a + n - h) % n = (b + n - h) % n) : a = b := by
  rw [back_eq n h a ha hh, back_eq n h b hb hh] at hab
  split_ifs at hab <;> omega

/-- The index `h` before the index `h` after `k` is `k`. -/
theorem back_ahead (n h k : Nat) (hk : k < n) (hh : h ≤ n) :
    ((k + h) % n + n - h) % n = k := by
  by_cases hkh : k + h < n
  · rw [Nat.mod_eq_of_lt hkh, back_eq n h (k + h) hkh hh,
      Bzip2.Proofs.Huffman.Loops.ite_of_true (by omega)]
    omega
  · have h1 : (k + h) % n = k + h - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, back_eq n h (k + h - n) (by omega) hh,
      Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
    omega

/-! ### Where a run of equal keys starts -/

/-- The run of equal keys that has a place that starts a run starts there. -/
theorem first_eq_self {K : Nat → List Nat} {n i : Nat} (hc : Contiguous K n) (hi : i < n)
    (hs : IsStart K i) : first K i = i := by
  apply le_antisymm (first_le K i)
  by_contra hlt
  rcases hs with h0 | hne
  · omega
  · have h1 := key_first K i
    have h2 := hc (first K i) (i - 1) i (by omega) (by omega) hi h1
    rw [h1] at h2
    exact hne h2

/-- A place that does not start a run has the run start of the place before. -/
theorem first_eq_pred {K : Nat → List Nat} {i : Nat} (hs : ¬ IsStart K i) :
    first K i = first K (i - 1) := by
  have hkey : K (i - 1) = K i := by
    unfold IsStart at hs
    exact not_not.1 (fun h => hs (Or.inr h))
  apply le_antisymm
  · exact Nat.find_min' _ (by rw [key_first K (i - 1), hkey])
  · exact Nat.find_min' _ (by rw [key_first K i, hkey])

/-! ### The loop that fills the classes -/

/-- One iteration of the loop that fills the classes (`blocksort.c:267-271`): the place `i` starts
a group when it is a head, and the rotation `h` before the one at `i` gets the start of the group
of `i` as its class. The state is the classes and the start of the group so far. -/
def eclassStep (n h : Nat) (heads : Array Bool) (p : Array Nat) (i : Nat)
    (s : Array Nat × Nat) : Id (ForInStep (Array Nat × Nat)) :=
  let jp := fun (_ : Unit) (start : Nat) =>
    pure (ForInStep.yield (s.1.set! ((p[i]! + n - h) % n) start, start))
  if heads[i]! = true then jp () i else jp () s.2

/-- The classes after the loop (`blocksort.c:266-271`). -/
def eclassOf (n h : Nat) (heads : Array Bool) (p : Array Nat) : Array Nat :=
  (Id.run (forIn (m := Id) [0:n] (Array.replicate n 0, 0) (eclassStep n h heads p))).1

theorem eclassStep_eq (n h : Nat) (heads : Array Bool) (p : Array Nat) (i : Nat)
    (s : Array Nat × Nat) : eclassStep n h heads p i s =
      pure (ForInStep.yield (s.1.set! ((p[i]! + n - h) % n)
        (if heads[i]! = true then i else s.2), if heads[i]! = true then i else s.2)) := by
  unfold eclassStep
  by_cases hhd : heads[i]! = true <;> simp [hhd]

/-- The loop that fills the classes gives the rotation that starts at `a` the rank of the prefix
of the rotation `h` bytes on, which is the first place of its group. -/
theorem eclassOf_spec (w : ByteArray) (h : Nat) (p : Array Nat) (heads : Array Bool)
    (hg : Good w h p heads) (hh : h ≤ w.size) :
    (eclassOf w.size h heads p).size = w.size ∧ ∀ a, a < w.size →
      (eclassOf w.size h heads p)[a]! = rank (pre w h) w.size ((a + h) % w.size) := by
  have hcont := hg.sorted.contiguous
  have hfirst0 : first (fun r => pre w h p[r]!) 0 = 0 := Nat.le_zero.1 (first_le _ 0)
  unfold eclassOf
  simp only [Id.run]
  have key := forIn_range_inv (eclassStep w.size h heads p)
    (fun i0 s => s.1.size = w.size ∧ s.2 = first (fun r => pre w h p[r]!) (i0 - 1) ∧
      ∀ j, j < i0 → s.1[(p[j]! + w.size - h) % w.size]! = first (fun r => pre w h p[r]!) j)
    w.size ?_ (Array.replicate w.size 0, 0) ?_
  · obtain ⟨hs1, -, hs3⟩ := key
    refine ⟨hs1, fun a ha => ?_⟩
    have hlt : (a + h) % w.size < w.size := Nat.mod_lt _ (by omega)
    obtain ⟨j, hj, hja⟩ := hg.perm.surj _ hlt
    have hja' : p[j]! = (a + h) % w.size := hja
    have hback : (p[j]! + w.size - h) % w.size = a := by
      rw [hja']
      exact back_ahead w.size h a ha hh
    have := hs3 j hj
    rw [hback] at this
    rw [this, ← hja']
    exact first_eq_rank (pre w h) (fun s => p[s]!) w.size j hg.perm hg.sorted hj
  · intro i0 s hi0 ⟨h1, h2, h3⟩
    have hfirst : (if heads[i0]! = true then i0 else s.2) = first (fun r => pre w h p[r]!) i0 := by
      by_cases hhd : heads[i0]! = true
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hhd]
        exact (first_eq_self hcont hi0 ((hg.heads_iff i0 hi0).1 hhd)).symm
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hhd, h2]
        exact (first_eq_pred (fun hs => hhd ((hg.heads_iff i0 hi0).2 hs))).symm
    refine ⟨(s.1.set! ((p[i0]! + w.size - h) % w.size) (first (fun r => pre w h p[r]!) i0),
      first (fun r => pre w h p[r]!) i0), ?_, by simpa using h1, by simp, ?_⟩
    · rw [eclassStep_eq, hfirst]
      rfl
    · intro j hj
      have hpi := hg.perm.1 i0 hi0
      have hk : (p[i0]! + w.size - h) % w.size < s.1.size := by
        rw [h1]
        exact Nat.mod_lt _ (by omega)
      rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have hne : (p[i0]! + w.size - h) % w.size ≠ (p[j]! + w.size - h) % w.size := by
          intro heq
          have := back_injective w.size h _ _ hpi (hg.perm.1 j (by omega)) hh heq
          exact absurd (hg.perm.2 i0 j hi0 (by omega) this) (by omega)
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => hne hc.1)]
        exact h3 j hj'
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨rfl, hk⟩]
  · refine ⟨by simp, by simp [hfirst0], fun j hj => absurd hj (by omega)⟩

end Bzip2.Proofs.Compress.Fallback.Eclass
