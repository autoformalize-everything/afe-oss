import Bzip2.Proofs.Compress.Fallback.Arrays
import Bzip2.Proofs.Compress.MainSort.Basic

/-!
# The order of the big buckets: a Shell sort that only rearranges

`mainSort` processes the big buckets (the rotations that begin with one byte) one after the other,
the smallest first. `runningOrder` starts as the bytes `0 .. 255` in order
(`blocksort.c:837-840`) and a Shell sort puts them in the order of the sizes of their buckets,
`BIGFREQ(b) = ftab[(b + 1) << 8] - ftab[b << 8]` (`blocksort.c:746`), with the gaps 121, 40, 13, 4
and 1 (`blocksort.c:842-860`). The oracle's copy of it is `Model.runOrder`
(`Bzip2.Proofs.Compress.MainSort.Model`). What `Basic.OrderSpec` asks for is that every byte is
in the order once (`Basic.OrderPerm`), whatever the counts are; that the order is by the sizes of
the buckets is not asked for, and not proved here. So the proof is that a Shell sort only
rearranges (`order_spec`).

The Shell sort is cut into the parts of the C code, each with its own statement:

* `slide`: one test of the `while` that makes room for the entry being inserted
  (`blocksort.c:851-855`);
* `insertAt`: the insertion of the entry at the place `i` (`blocksort.c:849-857`);
* `shellPass`: the `for` over the places `h .. 255` for a gap `h` (`blocksort.c:848-858`);
* `shellRound`, `shellSort`: the `do ... while (h != 1)` over the gaps (`blocksort.c:846-859`).
  It starts at `h = 364`, the value that `do h = 3 * h + 1; while (h <= 256)` ends with
  (`blocksort.c:845`), so the first gap is `364 / 3 = 121`.

`runOrder_eq` says that `Model.runOrder` is `shellSort`, by `rfl`.

Choices: the oracle's `j - h` is a subtraction of naturals. It is not cut off at zero where the
entry before is read: when the `while` tests, `j ≥ h`, at the start because `i ≥ h`, and after a
move because the loop leaves when `j ≤ h - 1` (`blocksort.c:854`). The proof keeps the entry being
inserted, `vv`, out of the order while it is moved: `a.set! j vv` is a rearrangement of the bytes
at every step (the entry that was at `j` is `vv`, which the oracle writes at the end,
`blocksort.c:857`), and a move is the exchange of the places `j` and `j - h` in it
(`toList_set_set_perm`). The loop over the gaps ends because the state is always one of the five
values 364, 121, 40, 13 and 4, each a third (rounded down) of the one before it; the gap `h`
that a state gives is then at least 1 and at most 121.
-/

namespace Bzip2.Proofs.Compress.MainSort.Order

/-- One test of the `while` that makes room for the entry being inserted (`blocksort.c:851-855`).
The state is the order and the place `j` of the hole. If the entry `h` places before the hole is
in a bigger bucket than the entry being inserted (`freqV` is the size of its bucket), it moves
into the hole and the hole moves to its place; the loop leaves then if the hole is among the
first `h` places (`blocksort.c:854`), and leaves without a move if the entry is not bigger
(`blocksort.c:851`). -/
def slide (count : Array Nat) (h freqV : Nat) (_ : Unit) (s : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) :=
  if count[(s.1[s.2 - h]! + 1) * 256]! - count[s.1[s.2 - h]! * 256]! > freqV then
    if s.2 - h ≤ h - 1 then pure (ForInStep.done (s.1.set! s.2 s.1[s.2 - h]!, s.2 - h))
    else pure (ForInStep.yield (s.1.set! s.2 s.1[s.2 - h]!, s.2 - h))
  else pure (ForInStep.done (s.1, s.2))

/-- The insertion of the entry at the place `i` of the order among the places `i - h`,
`i - 2 * h`, ... before it (`blocksort.c:849-857`): the entry is taken out, the bigger ones move up
by `h` (`slide`), and it is written where the hole ends (`blocksort.c:857`). -/
def insertAt (count : Array Nat) (h i : Nat) (order : Array Nat) : Array Nat :=
  let v := order[i]!
  let r := forIn (m := Id) Lean.Loop.mk (order, i)
    (slide count h (count[(v + 1) * 256]! - count[v * 256]!))
  r.1.set! r.2 v

/-- The pass of the Shell sort for the gap `h`: the entry at each place `h ≤ i ≤ 255` is inserted
in turn (`blocksort.c:848-858`). -/
def shellPass (count : Array Nat) (h : Nat) (order : Array Nat) : Array Nat :=
  forIn (m := Id) [h:256] order fun i order => pure (ForInStep.yield (insertAt count h i order))

/-- One round of the loop over the gaps (`blocksort.c:846-859`). The state is the order and the
last gap; the new gap is a third of it (`blocksort.c:847`), and the loop leaves after the pass
with the gap 1 (`blocksort.c:859`). -/
def shellRound (count : Array Nat) (_ : Unit) (s : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) :=
  let h := s.2 / 3
  let order := shellPass count h s.1
  if (h == 1) = true then pure (ForInStep.done (order, h))
  else pure (ForInStep.yield (order, h))

/-- The order of the big buckets by the Shell sort of `blocksort.c:837-860`, from the bytes in
order (`blocksort.c:837-840`) and the gap 364 that `blocksort.c:845` computes. -/
def shellSort (count : Array Nat) : Array Nat :=
  (forIn (m := Id) Lean.Loop.mk (Array.range 256, 364) (shellRound count)).1

/-- The oracle's order of the big buckets is the Shell sort cut into its parts. -/
theorem runOrder_eq (count : Array Nat) : Model.runOrder count = shellSort count := rfl

/-- Moving the entry at `j'` into the hole at `j` and the hole to `j'` is an exchange of the
places `j` and `j'` in the array with the hole filled by `v`, so it rearranges it. -/
theorem toList_set_set_perm (a : Array Nat) (v j j' : Nat) (hj : j < a.size) (hj' : j' < a.size)
    (hne : j' ≠ j) :
    ((a.set! j a[j']!).set! j' v).toList.Perm (a.set! j v).toList := by
  have h := List.set_set_perm (as := a.toList.set j v) (i := j) (j := j')
    (by simpa using hj) (by simpa using hj')
  have h1 : (a.toList.set j v)[j']'(by simpa using hj') = a[j']! := by
    rw [getElem!_pos a j' hj']
    simp [hne.symm]
  have h2 : (a.toList.set j v)[j]'(by simpa using hj) = v := by simp
  rw [h1, h2, List.set_set] at h
  simpa using h

/-- The `while` of the insertion keeps the order a rearrangement of the bytes once the hole is
filled by `v`: from a state with `256` entries, a hole at `h ≤ j < 256` and the array with the
hole filled a rearrangement of `0 .. 255`, it leaves in a state with the same, except that the
hole may be in the first `h` places. -/
theorem slide_perm (count : Array Nat) (h v freqV : Nat) (hh : 1 ≤ h) :
    ∀ s : Array Nat × Nat, s.1.size = 256 ∧ h ≤ s.2 ∧ s.2 < 256 ∧
      (s.1.set! s.2 v).toList.Perm (List.range 256) →
      (forIn (m := Id) Lean.Loop.mk s (slide count h freqV)).1.size = 256 ∧
      (forIn (m := Id) Lean.Loop.mk s (slide count h freqV)).2 < 256 ∧
      ((forIn (m := Id) Lean.Loop.mk s (slide count h freqV)).1.set!
        (forIn (m := Id) Lean.Loop.mk s (slide count h freqV)).2 v).toList.Perm
        (List.range 256) := by
  refine Bzip2.Proofs.Bwt.Loops.while_inv (slide count h freqV)
    (fun s => s.1.size = 256 ∧ h ≤ s.2 ∧ s.2 < 256 ∧
      (s.1.set! s.2 v).toList.Perm (List.range 256))
    (fun s => s.2)
    (fun s => s.1.size = 256 ∧ s.2 < 256 ∧ (s.1.set! s.2 v).toList.Perm (List.range 256))
    ?_
  intro s hs
  obtain ⟨hsz, hhj, hj, hperm⟩ := hs
  unfold slide
  by_cases hc : count[(s.1[s.2 - h]! + 1) * 256]! - count[s.1[s.2 - h]! * 256]! > freqV
  · have hperm' : ((s.1.set! s.2 s.1[s.2 - h]!).set! (s.2 - h) v).toList.Perm
        (List.range 256) :=
      (toList_set_set_perm s.1 v s.2 (s.2 - h) (by omega) (by omega) (by omega)).trans hperm
    rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hc]
    by_cases hd : s.2 - h ≤ h - 1
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hd]
      dsimp only [Id.run, pure]
      exact ⟨by simpa using hsz, by omega, hperm'⟩
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hd]
      dsimp only [Id.run, pure]
      exact ⟨⟨by simpa using hsz, by omega, by omega, hperm'⟩, by omega⟩
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hc]
    dsimp only [Id.run, pure]
    exact ⟨hsz, hj, hperm⟩

/-- The insertion of the entry at the place `i ≥ h` of a rearrangement of `0 .. 255` leaves a
rearrangement of `0 .. 255`. -/
theorem insertAt_perm (count : Array Nat) (h i : Nat) (order : Array Nat) (hh : 1 ≤ h)
    (hhi : h ≤ i) (hi : i < 256) (ho : Basic.OrderPerm order) :
    Basic.OrderPerm (insertAt count h i order) := by
  unfold insertAt
  have h0 : (order.set! i order[i]!).toList.Perm (List.range 256) := by
    rw [Fallback.Arrays.set!_getElem! order i (by have := ho.1; omega)]
    exact ho.2
  obtain ⟨h1, h2, h3⟩ := slide_perm count h order[i]!
    (count[(order[i]! + 1) * 256]! - count[order[i]! * 256]!) hh (order, i) ⟨ho.1, hhi, hi, h0⟩
  exact And.intro (by simpa using h1) h3

/-- A pass of the Shell sort with a gap `1 ≤ h ≤ 256` leaves a rearrangement of `0 .. 255`. -/
theorem shellPass_perm (count : Array Nat) (h : Nat) (hh : 1 ≤ h) (h256 : h ≤ 256)
    (order : Array Nat) (ho : Basic.OrderPerm order) :
    Basic.OrderPerm (shellPass count h order) := by
  unfold shellPass
  exact Fallback.Arrays.forIn_range_from_inv
    (fun i order => pure (ForInStep.yield (insertAt count h i order)))
    (fun _ o => Basic.OrderPerm o) h 256 h256
    (fun i o hhi hi hIo => ⟨insertAt count h i o, rfl, insertAt_perm count h i o hh hhi hi hIo⟩)
    order ho

/-- The bytes `0 .. 255` in order are a rearrangement of `0 .. 255` (`blocksort.c:837-840`). -/
theorem orderPerm_range : Basic.OrderPerm (Array.range 256) :=
  And.intro (by simp) (by simp)

/-- The loop over the gaps, from the gap 364 and any rearrangement of `0 .. 255`, leaves a
rearrangement of `0 .. 255`. -/
theorem shellLoop_perm (count order : Array Nat) (ho : Basic.OrderPerm order) :
    Basic.OrderPerm (forIn (m := Id) Lean.Loop.mk (order, 364) (shellRound count)).1 := by
  refine Bzip2.Proofs.Bwt.Loops.while_inv (shellRound count)
    (fun s => Basic.OrderPerm s.1 ∧ (s.2 = 364 ∨ s.2 = 121 ∨ s.2 = 40 ∨ s.2 = 13 ∨ s.2 = 4))
    (fun s => s.2) (fun s => Basic.OrderPerm s.1) ?_ (order, 364) ⟨ho, Or.inl rfl⟩
  intro s hs
  obtain ⟨hp, hs2⟩ := hs
  have hpass := shellPass_perm count (s.2 / 3) (by omega) (by omega) s.1 hp
  unfold shellRound
  dsimp only [Id.run, pure]
  by_cases h1 : s.2 / 3 = 1
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true (by simpa using h1)]
    exact hpass
  · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by simpa using h1)]
    exact ⟨⟨hpass, by omega⟩, by omega⟩

/-- The Shell sort of the order of the big buckets leaves a rearrangement of `0 .. 255`. -/
theorem shellSort_perm (count : Array Nat) : Basic.OrderPerm (shellSort count) :=
  shellLoop_perm count (Array.range 256) orderPerm_range

/-- The order of the big buckets (`blocksort.c:837-860`) lists every byte once, whatever the
counts are. -/
theorem order_spec : Basic.OrderSpec := by
  intro count
  rw [runOrder_eq]
  exact shellSort_perm count

end Bzip2.Proofs.Compress.MainSort.Order
