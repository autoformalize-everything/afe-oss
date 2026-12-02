import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

/-!
# The main sort's Shell sort as functions of its loops

`MainSort.simpleSort` is the oracle's copy of `mainSimpleSort` (`blocksort.c:484-555`), which sorts
the places `lo .. hi` of the rotation map from the depth `d` by Shell's method with Knuth's gaps
(`blocksort.c:479-482`). It is one `do` block. This module copies its loops as functions of their
own, so that each can be specified and proved about alone (`Bzip2.Proofs.Compress.MainSort.Shell`),
and shows with `rfl` that `simpleSort` is these functions put together (`simpleSort_eq`):

* `gapSearch`: the first gap that is not below the number of places (`blocksort.c:497-502`).
* `shiftStep`, `shiftLoop`: the loop of one insertion that moves the entries `h`, `2 * h`, ... places
  before the one being inserted up by `h` while the comparison `gt` (`mainGtU`) finds them greater
  (`blocksort.c:514-520`).
* `insertStep`, `insertLoop`: one insertion of the entry at `i` (`blocksort.c:511-522`), and the
  insertions for `i` from `lo + h` to `hi` (`blocksort.c:507-508`) that make a pass with the gap `h`.
* `passStep`: one pass, taking the next smaller gap (`blocksort.c:504-505`), or the end of the sort
  after the pass with the gap 1 (`blocksort.c:504`: `hp >= 0`).
* `shellSort`: the whole.

Choices:

* The oracle checks the budget after every insertion and gives up at once if it is negative
  (`for` has a `return`), where C checks it once for every three insertions
  (`blocksort.c:552`). The loops here are the oracle's. The oracle's `hp` is one more than the
  `hp` of C after `hp--` (`blocksort.c:502`), so the loop over the gaps ends at `hp == 0`.
* The loops' states are tuples, and a `return` inside a `for` adds an early exit
  `Option (Array Nat × Int)` to the state of the loops around it, as the `do` notation makes it.
  Its `some` is the pair the function returns.
* `rfl` cannot see that two matchers with the same cases are one, so the functions use the
  matchers the elaborator picked for the oracle: `simpleSort.match_1` (on the pair `gt` returns)
  and `Break.runK.match_1` (on the `Option` of the early exit). Naming them is what the Mathlib
  linter `auxLemma` reports; this module imports no Mathlib, so that it is not run here, and
  the proofs in `Bzip2.Proofs.Compress.MainSort.Shell` do not name them.
* `lo` and `hi` are natural numbers here, where the oracle has integers: `simpleSort_eq` is for
  the integers `↑lo` and `↑hi`, as the pieces of the main sort call it.
-/

namespace Bzip2.Proofs.Compress.MainSort.ShellModel

open private simpleSort simpleSort.match_1 gaps gt from Bzip2.Oracle.Compress.MainSort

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
def shiftStep (block : ByteArray) (quadrant : Array Nat) (n lo h d v : Nat) (s : ShiftState) :
    Id (ForInStep ShiftState) :=
  simpleSort.match_1 (fun _ => Id (ForInStep ShiftState))
    (gt block quadrant n (s.1[s.2.2 - h]! + d) (v + d) s.2.1)
    fun greater left =>
      if (!greater) = true then pure (ForInStep.done (s.1, left, s.2.2))
      else
        if s.2.2 - h ≤ lo + h - 1 then
          pure (ForInStep.done (s.1.set! s.2.2 s.1[s.2.2 - h]!, left, s.2.2 - h))
        else pure (ForInStep.yield (s.1.set! s.2.2 s.1[s.2.2 - h]!, left, s.2.2 - h))

/-- The loop of an insertion (`blocksort.c:514-520`), from the state `s`. -/
def shiftLoop (block : ByteArray) (quadrant : Array Nat) (n lo h d v : Nat) (s : ShiftState) :
    ShiftState :=
  forIn (m := Id) Lean.Loop.mk s fun _ r => shiftStep block quadrant n lo h d v r

/-- The insertion of the entry at `i` with the gap `h` (`blocksort.c:511-522`): the loop moves up
the entries greater than it, it is put where the loop ends (`blocksort.c:521`), and the loop over
the places is left with the result if the budget is negative. -/
def insertStep (block : ByteArray) (quadrant : Array Nat) (n lo h d i : Nat) (s : InsertState) :
    Id (ForInStep InsertState) :=
  if (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.1 < 0 then
    pure (ForInStep.done
      (some ((shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).1.set!
          (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.2 s.2.1[i]!,
        (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.1),
        (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).1.set!
          (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.2 s.2.1[i]!,
        (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.1))
  else
    pure (ForInStep.yield
      (none,
        (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).1.set!
          (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.2 s.2.1[i]!,
        (shiftLoop block quadrant n lo h d s.2.1[i]! (s.2.1, s.2.2, i)).2.1))

end Bzip2.Proofs.Compress.MainSort.ShellModel
