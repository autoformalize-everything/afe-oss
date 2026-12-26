import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

/-!
# The main sort's Shell sort as functions of its loops

`MainSort.simpleSort` is the oracle's copy of `mainSimpleSort` (`blocksort.c:484-555`), which sorts
the places `lo .. hi` of the rotation map from the depth `d` by Shell's method with Knuth's gaps
(`incs`, `blocksort.c:479-482`). It is one `do` block. This module copies its loops as functions
of their own, so that each can be specified and proved about alone, and shows with `rfl` that
`simpleSort` is these functions put together (`simpleSort_eq`):

* `gapSearch`: the index of the first gap that is not below the number of places
  (`blocksort.c:500-501`).
* `shiftStep`, `shiftLoop`: the loop of one insertion, which moves the entries `h`, `2 * h`, ...
  places before the one being inserted up by `h` while the comparison `gt` (`mainGtU`) finds them
  greater, down to the place `lo + h` (`blocksort.c:514-520`).
* `insertStep`, `insertLoop`: one insertion of the entry at `i` (`blocksort.c:510-522`), and the
  insertions for `i` from `lo + h` to `hi` that make the pass with the gap `h`
  (`blocksort.c:507-553`).
* `passStep`: one pass, with the next smaller gap (`blocksort.c:504-505`), or the end of the
  sort after the pass with the gap 1 (`blocksort.c:504`: `hp >= 0`).
* `shellSort`: the whole, which does nothing to fewer than two places (`blocksort.c:497-498`).

Choices:

* The oracle counts the insertions of a pass by the place `i`, where C writes the three of a group
  out (`blocksort.c:510-550`): the insertion at `i` is the third of its group if `i - (lo + h)`
  leaves 2 when divided by 3, and the budget is checked after those only (`blocksort.c:552`). The
  oracle's `hp` is one more than C's after `hp--` (`blocksort.c:502`), so the loop over the gaps
  ends at `hp == 0`.
* The loops' states are tuples, laid out as the `do` notation lays them out, and a `return`
  inside a `for` adds an early exit `Option (Array Nat × Int)` to the state of the loops around
  it; its `some` is the pair the function returns. The early exits are taken apart with
  `Break.runK`, the function whose `match` the `do` notation uses for them, and the pair `gt`
  returns with its projections, which `rfl` sees is the oracle's `match` on it.
* `lo` and `hi` are natural numbers here, where the oracle has integers: `simpleSort_eq` is for
  the integers `↑lo` and `↑hi`. The quicksort calls the Shell sort with `lo ≤ hi + 1` and
  `0 ≤ lo`, so this loses nothing.
-/

namespace Bzip2.Proofs.Compress.MainSort.ShellModel

open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-- The state of the loop of one insertion: the rotation map, the budget and the place `j` the
entry being inserted would take. -/
abbrev ShiftState := Array Nat × Int × Nat

/-- The state of the loop over the places of one pass: the early exit (`some` of the result if the
budget ran out), the rotation map and the budget. -/
abbrev InsertState := Option (Array Nat × Int) × Array Nat × Int

/-- The state of the loop over the gaps: the early exit, the rotation map, the budget and the
number `hp` of gaps left (one more than C's `hp`, `blocksort.c:502`). -/
abbrev PassState := Option (Array Nat × Int) × Array Nat × Int × Nat

/-- The index `hp` of the first gap that is not below `size` (`blocksort.c:500-501`). -/
def gapSearch (size : Nat) : Nat :=
  forIn (m := Id) Lean.Loop.mk 0 fun _ hp =>
    if gaps[hp]! < size then pure (ForInStep.yield (hp + 1)) else pure (ForInStep.done hp)

/-- One step of the loop of an insertion with the gap `h` of the entry `v` (`blocksort.c:514-520`):
`gt` compares the entry at `j - h` with `v` at the depth `d` and takes from the budget; if it is
greater it moves up to `j`, and the loop goes on from `j - h` unless that is below `lo + h`. -/
def shiftStep (block : ByteArray) (quadrant : Array Nat) (n lo h d v : Nat) (_ : Unit)
    (s : ShiftState) : Id (ForInStep ShiftState) :=
  let r := gt block quadrant n (s.1[s.2.2 - h]! + d) (v + d) s.2.1
  if (!r.1) = true then pure (ForInStep.done (s.1, r.2, s.2.2))
  else
    if s.2.2 - h ≤ lo + h - 1 then
      pure (ForInStep.done (s.1.set! s.2.2 s.1[s.2.2 - h]!, r.2, s.2.2 - h))
    else pure (ForInStep.yield (s.1.set! s.2.2 s.1[s.2.2 - h]!, r.2, s.2.2 - h))

/-- The loop of an insertion (`blocksort.c:514-520`), from the state `s`. -/
def shiftLoop (block : ByteArray) (quadrant : Array Nat) (n lo h d v : Nat) (s : ShiftState) :
    ShiftState :=
  forIn (m := Id) Lean.Loop.mk s (shiftStep block quadrant n lo h d v)

/-- The insertion of the entry at `i` with the gap `h` (`blocksort.c:510-522`): the loop moves up
the entries greater than it, it is put where the loop ends (`blocksort.c:521`), and, if it is the
third of its group and the budget is negative, the loop over the places is left with the result
(`blocksort.c:552`). -/
def insertStep (block : ByteArray) (quadrant : Array Nat) (n lo h d i : Nat) (s : InsertState) :
    Id (ForInStep InsertState) :=
  let r := shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)
  if ((i - (lo + h)) % 3 == 2 && decide (r.2.1 < 0)) = true then
    pure (ForInStep.done
      (some (r.1.set! r.2.2 s.2.1[i]!, r.2.1), r.1.set! r.2.2 s.2.1[i]!, r.2.1))
  else pure (ForInStep.yield (none, r.1.set! r.2.2 s.2.1[i]!, r.2.1))

/-- The pass with the gap `h`: the insertions of the entries at `lo + h .. hi` in turn
(`blocksort.c:507-553`). -/
def insertLoop (block : ByteArray) (quadrant : Array Nat) (n lo hi h d : Nat) (p : Array Nat)
    (budget : Int) : InsertState :=
  forIn (m := Id) [lo + h:hi + 1] ((none, p, budget) : InsertState)
    (insertStep block quadrant n lo h d)

/-- One iteration of the loop over the gaps (`blocksort.c:504-554`): the loop ends when no gap is
left, else the pass with the next smaller gap, which ends the sort if the budget ran out. -/
def passStep (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat) (_ : Unit)
    (s : PassState) : Id (ForInStep PassState) :=
  if (s.2.2.2 == 0) = true then pure (ForInStep.done (none, s.2.1, s.2.2.1, s.2.2.2))
  else
    let r := insertLoop block quadrant n lo hi gaps[s.2.2.2 - 1]! d s.2.1 s.2.2.1
    Break.runK r.1 (fun _ => pure (ForInStep.yield (none, r.2.1, r.2.2, s.2.2.2 - 1)))
      (fun v => pure (ForInStep.done (some v, r.2.1, r.2.2, s.2.2.2 - 1)))

/-- The Shell sort of the places `lo .. hi` from the depth `d` (`blocksort.c:484-555`): nothing
for fewer than two places, else the passes from the gap `gapSearch` finds down to the gap 1. -/
def shellSort (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat)
    (budget : Int) : Array Nat × Int :=
  if (hi : Int) - lo + 1 < 2 then (p, budget)
  else
    let r := forIn (m := Id) Lean.Loop.mk
      ((none, p, budget, gapSearch ((hi : Int) - lo + 1).toNat) : PassState)
      (passStep block quadrant n lo hi d)
    Break.runK r.1 (fun _ => (r.2.1, r.2.2.1)) (fun v => v)

/-- The oracle's `simpleSort` is `shellSort`: the same loops, one after the other. -/
theorem simpleSort_eq (p : Array Nat) (block : ByteArray) (quadrant : Array Nat) (n lo hi d : Nat)
    (budget : Int) :
    simpleSort p block quadrant n lo hi d budget = shellSort p block quadrant n lo hi d budget := by
  unfold simpleSort shellSort passStep insertLoop insertStep shiftLoop shiftStep gapSearch
  dsimp only [Id.run, bind, pure]
  rfl

end Bzip2.Proofs.Compress.MainSort.ShellModel
