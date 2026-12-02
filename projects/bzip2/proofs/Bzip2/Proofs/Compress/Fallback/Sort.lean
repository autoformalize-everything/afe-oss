import Bzip2.Proofs.Compress.Exact
import Bzip2.Proofs.Compress.Fallback.Groups

/-!
# The fallback sort sorts the rotations

`fallbackSort` (`blocksort.c:211-329`) sorts the rotations of a block with the Manber-Myers
doubling: a one-byte radix sort (`blocksort.c:231-245`, `Bzip2.Proofs.Compress.Fallback.Radix`)
puts the rotations in order of their first byte, and the rounds of the `log(N)` loop
(`blocksort.c:261-313`, `Bzip2.Proofs.Compress.Fallback.Groups`) order them by the first `H`
bytes for `H` doubling from 1, until `H` is above the block's size or no group of rotations with
the same first `H` bytes has more than one (`blocksort.c:311-312`). The oracle's copy
(`FallbackSort.sort`) returns the rotation map `fmap` of C's version; the code after the loop
(`blocksort.c:315-328`) only restores the block in the memory `eclass` shared with it.

This module proves `Exact.FallbackSortSorts`: the oracle's `FallbackSort.sort` lists every start
index once, in the order of the rotations, for every nonempty block (`fallbackSortSorts`).

* `sortM` is the sort as the functions of the earlier modules, `outerStep` the iteration of the
  loop over the rounds; `sort_eq` shows by `rfl` that the oracle's `sort` is `sortM`.
* `OuterInv` is the invariant of the loop over the rounds: the state is `Radix.Good` for an `h`
  from 1 to the block's size. `outer_spec` carries it over a round with `Groups.round_spec`, and
  at the end, `Final`, the rotations are ordered by their first `n` bytes: if the loop ended
  because `2h` is above `n`, the order by the first `2h` bytes is that by the first `n`; if it
  ended because no group had more than one place, the first `h` bytes are all different.
* `key_rotation`: the first `n` bytes of the rotations are what the specification compares
  (`Spec.Bwt.key (Spec.Bwt.rotation block i)`), so `Final` is `Exact.SortsRotations`.
-/

namespace Bzip2.Proofs.Compress.Fallback.Sort

open Bzip2.Oracle.Compress
open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Compress.Fallback.Radix
open Bzip2.Proofs.Compress.Fallback.Groups
open Bzip2.Proofs.Compress.Fallback.Marks
open Bzip2.Proofs.Bwt.CountingSort
open Bzip2.Proofs.Bwt.Prefixes

/-- One iteration of the loop over the rounds (`blocksort.c:261-313`): a round, then `H` doubles
and the loop ends when it is above `n` or no group had more than one place (`blocksort.c:311-312`).
The state is the rotation map, the heads and `H`. -/
def outerStep (n : Nat) (s : Array Nat × Array Bool × Nat) :
    Id (ForInStep (Array Nat × Array Bool × Nat)) :=
  let r := round n s.2.2 s.2.1 s.1
  if (decide (s.2.2 * 2 > n) || r.2.2 == 0) = true then
    pure (ForInStep.done (r.1, r.2.1, s.2.2 * 2))
  else pure (ForInStep.yield (r.1, r.2.1, s.2.2 * 2))

/-- The fallback sort of a block as the functions of the earlier modules: the radix pass, then
the rounds from `H = 1`. -/
def sortM (block : ByteArray) : Array Nat :=
  let n := block.size
  if (n == 0) = true then #[]
  else
    let r := radix block
    (Id.run (forIn (m := Id) Lean.Loop.mk (r.1, r.2, 1) fun _ s => outerStep n s)).1

/-- The oracle's `FallbackSort.sort` is `sortM`: the same loops, one after the other. -/
theorem sort_eq (block : ByteArray) : FallbackSort.sort block = sortM block := by
  unfold FallbackSort.sort sortM
  rfl

/-! ### The loop over the rounds -/

/-- What the sort leaves: a rotation map that lists every start index once, ordered by the first
`n` bytes of the rotations. -/
def Final (w : ByteArray) (p : Array Nat) : Prop :=
  p.size = w.size ∧ IsPerm w.size (fun r => p[r]!) ∧
    Sorted (fun r => pre w w.size p[r]!) w.size

/-- The invariant of the loop over the rounds: `H` is at least 1 and at most `n`, and the
rotation map and the heads are ordered by the first `H` bytes. -/
def OuterInv (w : ByteArray) (s : Array Nat × Array Bool × Nat) : Prop :=
  0 < s.2.2 ∧ s.2.2 ≤ w.size ∧ Good w s.2.2 s.1 s.2.1

/-- The loop over the rounds, from the state the radix pass leaves, ends with the rotations
ordered by their first `n` bytes. -/
theorem outer_spec (w : ByteArray) (hn : 0 < w.size) :
    Final w (Id.run (forIn (m := Id) Lean.Loop.mk ((radix w).1, (radix w).2, 1)
      fun _ s => outerStep w.size s)).1 := by
  refine Bzip2.Proofs.Bwt.Loops.while_inv (fun _ s => outerStep w.size s) (OuterInv w)
    (fun s => w.size + 1 - s.2.2) (fun s => Final w s.1) ?_ ((radix w).1, (radix w).2, 1)
    ⟨Nat.one_pos, hn, radix_spec w⟩
  rintro ⟨p, heads, h⟩ ⟨hh0, hhn, hg⟩
  simp only at hh0 hhn hg
  obtain ⟨hg2, hstrict⟩ := round_spec w h p heads hg hhn
  unfold outerStep
  dsimp only
  generalize round w.size h heads p = r at hg2 hstrict ⊢
  by_cases hc : (decide (h * 2 > w.size) || r.2.2 == 0) = true
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hc]
    simp only [Id.run_pure]
    refine ⟨hg2.size_p, hg2.perm, ?_⟩
    rcases Bool.or_eq_true_iff.1 hc with hbig | hdone
    · have hbig' : w.size < h * 2 := by simpa using hbig
      intro x y hxy hy
      exact pre_le_of_le w (by omega) _ _ (hg2.sorted x y hxy hy)
    · have h0 : r.2.2 = 0 := by simpa using hdone
      intro x y hxy hy
      rcases Nat.eq_or_lt_of_le hxy with heq | hlt
      · rw [heq]
      · exact le_of_lt (pre_lt_of_lt w hhn _ _ (hstrict h0 x y hlt hy))
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hc]
    simp only [Id.run_pure]
    have hnot : ¬ h * 2 > w.size := by
      intro hbig
      exact hc (by simp [hbig])
    have hdouble : h * 2 = h + h := by omega
    rw [hdouble] at hnot ⊢
    refine ⟨⟨?_, ?_, hg2⟩, ?_⟩ <;> (try dsimp only) <;> omega

/-- The sort of a nonempty block leaves the rotations in order of their first `n` bytes. -/
theorem sortM_spec (block : ByteArray) (hn : 0 < block.size) : Final block (sortM block) := by
  unfold sortM
  dsimp only
  rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by simpa using Nat.pos_iff_ne_zero.1 hn)]
  exact outer_spec block hn

/-! ### The order of the rotations -/

/-- The first `n` bytes of the rotation of a block that starts at `x`, as numbers, are the bytes
of the rotation the specification compares. -/
theorem key_rotation (block : ByteArray) (x : Nat) :
    Spec.Bwt.key (Spec.Bwt.rotation block.data.toList x) = pre block block.size x := by
  have hlen : block.data.toList.length = block.size := by simp
  apply List.ext_getElem (by simp [Spec.Bwt.key, Spec.Bwt.rotation, length_pre])
  intro t h1 h2
  have ht : t < block.size := by simpa [length_pre] using h2
  simp only [Spec.Bwt.key, Spec.Bwt.rotation, List.getElem_map, List.getElem_rotate, pre,
    List.getElem_range]
  simp only [hlen, Nat.add_comm t x]
  exact (keyOf_eq block ((x + t) % block.size) (by rw [hlen]; exact Nat.mod_lt _ (by omega))).symm

/-- The oracle's fallback sort lists the rotations of every nonempty block in order. -/
theorem fallbackSortSorts : Exact.FallbackSortSorts := by
  intro block hn
  rw [sort_eq]
  obtain ⟨hsz, hperm, hsorted⟩ := sortM_spec block hn
  refine ⟨toList_perm_range hsz hperm, ?_⟩
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < block.size := by simpa [hsz] using hi
  have hj' : j < block.size := by simpa [hsz] using hj
  show ¬ Spec.Bwt.key _ < Spec.Bwt.key _
  rw [key_rotation, key_rotation]
  apply not_lt.2
  have := hsorted i j (le_of_lt hij) hj'
  simpa [getElem!_pos (sortM block) i (by omega), getElem!_pos (sortM block) j (by omega)]
    using this

end Bzip2.Proofs.Compress.Fallback.Sort
