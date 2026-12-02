import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

/-!
# The main sort's quicksort as functions of its loops

`MainSort.quickSort` is the oracle's copy of `mainQSort3` (`blocksort.c:620-717`): a three-way
string quicksort of the places `lo .. hi` of the rotation map from the depth `d`, with a stack of
the ranges still to sort in place of recursion (`blocksort.c:633-635`, `blocksort.c:641-642`). It
is one `do` block. This module copies its loops as functions of their own, so that each can be
specified and proved about alone, and shows with `rfl` that `quickSort` is these functions put
together (`quick_eq`):

* `scanLo`, `scanHi`: the two inner loops of the partition (`blocksort.c:665-674` and
  `blocksort.c:675-684`): `unLo` moves up over the entries whose byte at the depth is below
  `med`, `unHi` down over those above it, and the entries with the byte `med` go to the ends
  `ltLo` and `gtHi` of the range.
* `partition`: the loop around them, from `unLo = ltLo = lo` and `unHi = gtHi = hi`
  (`blocksort.c:661-662`), which exchanges the entries at `unLo` and `unHi` and goes on until the
  two have crossed (`blocksort.c:664-687`).
* `swapBlock`, `swaps`: `mvswap` (`blocksort.c:570-579`) and the two block exchanges that put the
  entries with the byte `med` between the smaller and the larger ones (`blocksort.c:696-697`).
* `finish`: the three ranges (`blocksort.c:699-704`) ordered by their sizes
  (`blocksort.c:706-708`) and pushed, the largest first (`blocksort.c:713-715`).
* `rangeStep`, `body`, `loop`, `quick`: the iteration for the range taken off the stack
  (`blocksort.c:648`): a range of at most 20 places, or one sorted to a depth above 14, goes to
  the Shell sort (`blocksort.c:649-653`, with `MAIN_QSORT_SMALL_THRESH = 20` and
  `MAIN_QSORT_DEPTH_THRESH = BZ_N_RADIX + BZ_N_QSORT = 14`, `blocksort.c:616-617`,
  `bzlib_private.h:186-187`); otherwise the partition around the median `med` of three bytes
  (`blocksort.c:656-659`), and the range again one byte deeper if every entry has the byte `med`
  (`blocksort.c:691-694`).

Choices: the loops' states are tuples, laid out as the `do` notation lays them out, and the
`return` inside the loop adds an early exit to the state of the loop. The pairs and triples the
oracle takes apart with `let (a, b) := ...` are taken apart with their projections here, which
`dsimp` sees are the same (a pair is the pair of its projections). The early exit is taken apart,
in `quick`, with the matcher the elaborator picked for the oracle's `match` on it,
`Break.runK.match_1` (the matcher of `Break.runK`): `rfl` cannot see that two matchers with the
same cases are one, and the forms with `Break.runK` or `Option.getD` in its place made the proof
of `quick_eq` run out of time. Naming the matcher is what the Mathlib linter `auxLemma` reports,
so this module imports the oracle only; `quick_eq_getD` gives the value of `quick` with
`Option.getD`, so that the proofs about it need not name the matcher.
-/

namespace Bzip2.Proofs.Compress.MainSort.QuickModel

open private simpleSort quickSort med3 swap quickSort.swapNext quickSort.sizeOf
  from Bzip2.Oracle.Compress.MainSort

/-- The first inner loop of the partition (`blocksort.c:665-674`), from `unLo` and `ltLo`, for
the key `key` of an entry (its byte at the depth) and the median `med`: returns the array,
`unLo` and `ltLo`. -/
def scanLo (p : Array Nat) (key : Nat → Nat) (med : Nat) (unHi unLo ltLo : Int) :
    Array Nat × Int × Int :=
  forIn (m := Id) Lean.Loop.mk (p, unLo, ltLo) fun _ s =>
    if s.2.1 > unHi then pure (ForInStep.done (s.1, s.2.1, s.2.2))
    else
      if (key s.1[s.2.1.toNat]! == med) = true then
        pure (ForInStep.yield (swap s.1 s.2.1.toNat s.2.2.toNat, s.2.1 + 1, s.2.2 + 1))
      else
        if key s.1[s.2.1.toNat]! > med then pure (ForInStep.done (s.1, s.2.1, s.2.2))
        else pure (ForInStep.yield (s.1, s.2.1 + 1, s.2.2))

/-- The second inner loop of the partition (`blocksort.c:673-684`), from `unHi` and `gtHi`:
returns the array, `unHi` and `gtHi`. -/
def scanHi (p : Array Nat) (key : Nat → Nat) (med : Nat) (unLo unHi gtHi : Int) :
    Array Nat × Int × Int :=
  forIn (m := Id) Lean.Loop.mk (p, unHi, gtHi) fun _ s =>
    if unLo > s.2.1 then pure (ForInStep.done (s.1, s.2.1, s.2.2))
    else
      if (key s.1[s.2.1.toNat]! == med) = true then
        pure (ForInStep.yield (swap s.1 s.2.1.toNat s.2.2.toNat, s.2.1 - 1, s.2.2 - 1))
      else
        if key s.1[s.2.1.toNat]! < med then pure (ForInStep.done (s.1, s.2.1, s.2.2))
        else pure (ForInStep.yield (s.1, s.2.1 - 1, s.2.2))

/-- The partition of the places `lo .. hi` around `med` (`blocksort.c:661-687`): returns the
array, `unLo`, `ltLo`, `unHi` and `gtHi`. -/
def partition (p : Array Nat) (key : Nat → Nat) (lo hi : Int) (med : Nat) :
    Array Nat × Int × Int × Int × Int :=
  forIn (m := Id) Lean.Loop.mk (p, lo, lo, hi, hi) fun _ s =>
    let r1 := scanLo s.1 key med s.2.2.2.1 s.2.1 s.2.2.1
    let r2 := scanHi r1.1 key med r1.2.1 s.2.2.2.1 s.2.2.2.2
    if r1.2.1 > r2.2.1 then pure (ForInStep.done (r2.1, r1.2.1, r1.2.2, r2.2.1, r2.2.2))
    else
      pure (ForInStep.yield
        (swap r2.1 r1.2.1.toNat r2.2.1.toNat, r1.2.1 + 1, r1.2.2, r2.2.1 - 1, r2.2.2))

/-- The exchange of the `n` places from `a` with the `n` places from `b`, one pair after the
other (`mvswap`, `blocksort.c:570-579`). -/
def swapBlock (p : Array Nat) (a b : Int) (n : Nat) : Array Nat :=
  forIn (m := Id) [:n] p fun (j : Nat) s =>
    pure (ForInStep.yield (swap s (a + (j : Int)).toNat (b + (j : Int)).toNat))

/-- The two block exchanges after the partition (`blocksort.c:696-697`), which put the entries
with the byte `med` from both ends between the smaller and the larger ones. -/
def swaps (q : Array Nat) (lo hi unLo ltLo unHi gtHi : Int) : Array Nat :=
  let leftN := min (ltLo - lo) (unLo - ltLo)
  let p := swapBlock q lo (unLo - leftN) leftN.toNat
  let rightN : Int := min (hi - gtHi) (gtHi - unHi)
  swapBlock p unLo (hi - rightN + 1) rightN.toNat

/-- The state of the loop of `quickSort`: the early exit (`some` of the result once the budget is
used up), the rotation map, the budget and the stack. -/
abbrev State := Option (Array Nat × Int) × Array Nat × Int × Array (Int × Int × Nat)

/-- The three ranges `next` ordered by their sizes, the largest first (`blocksort.c:706-708`),
and pushed in that order (`blocksort.c:713-715`), from the rotation map `p` and the budget. -/
def finish (p : Array Nat) (budget : Int) (stack next : Array (Int × Int × Nat)) :
    Id (ForInStep State) :=
  let jp3 := fun (_ : Unit) (next : Array (Int × Int × Nat)) => do
    let s ← forIn (m := Id) next stack fun v s => pure (ForInStep.yield (s.push v))
    pure (ForInStep.yield ((none, p, budget, s) : State))
  let jp2 := fun (_ : Unit) (next : Array (Int × Int × Nat)) =>
    if quickSort.sizeOf next[0]! < quickSort.sizeOf next[1]! then
      jp3 () (quickSort.swapNext next 0 1)
    else jp3 () next
  let jp1 := fun (_ : Unit) (next : Array (Int × Int × Nat)) =>
    if quickSort.sizeOf next[1]! < quickSort.sizeOf next[2]! then
      jp2 () (quickSort.swapNext next 1 2)
    else jp2 () next
  if quickSort.sizeOf next[0]! < quickSort.sizeOf next[1]! then
    jp1 () (quickSort.swapNext next 0 1)
  else jp1 () next

/-- The iteration of the loop for the range `lo .. hi` and the depth `d` taken off the stack, with
`stack` what is left of it (`blocksort.c:649-715`). -/
def rangeStep (block : ByteArray) (quadrant : Array Nat) (n : Nat) (p : Array Nat) (budget : Int)
    (stack : Array (Int × Int × Nat)) (lo hi : Int) (d : Nat) : Id (ForInStep State) :=
  if (decide (hi - lo < 20) || decide (d > 14)) = true then
    let r := simpleSort p block quadrant n lo hi d budget
    if r.2 < 0 then pure (ForInStep.done (some (r.1, r.2), r.1, r.2, stack))
    else pure (ForInStep.yield (none, r.1, r.2, stack))
  else
    let med := med3 (block.get! (p[lo.toNat]! + d)).toNat
      (block.get! (p[hi.toNat]! + d)).toNat
      (block.get! (p[((lo + hi) / 2).toNat]! + d)).toNat
    let r := partition p (fun v => (block.get! (v + d)).toNat) lo hi med
    if r.2.2.2.2 < r.2.2.1 then
      pure (ForInStep.yield (none, r.1, budget, stack.push (lo, hi, d + 1)))
    else
      let q := swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      let a : Int × Int × Nat := (lo, lo + r.2.1 - r.2.2.1 - 1, d)
      let b : Int × Int × Nat := (hi - (r.2.2.2.2 - r.2.2.2.1) + 1, hi, d)
      let c : Int × Int × Nat := (a.2.1 + 1, b.1 - 1, d + 1)
      finish q budget stack #[a, b, c]

/-- One iteration of the loop of `quickSort` (`blocksort.c:644-716`): the last range is taken off
the stack, or the loop ends when the stack is empty. -/
def body (block : ByteArray) (quadrant : Array Nat) (n : Nat) (_ : Unit) (s : State) :
    Id (ForInStep State) :=
  if (!s.2.2.2.isEmpty) = true then
    rangeStep block quadrant n s.2.1 s.2.2.1 s.2.2.2.pop s.2.2.2.back!.1 s.2.2.2.back!.2.1
      s.2.2.2.back!.2.2
  else pure (ForInStep.done (none, s.2.1, s.2.2.1, s.2.2.2))

/-- The loop of `quickSort` from the stack that holds the range `loSt .. hiSt` at the depth `dSt`
(`blocksort.c:641-642`): the state it ends in. -/
def loop (block : ByteArray) (quadrant : Array Nat) (n : Nat) (p : Array Nat)
    (loSt hiSt dSt : Nat) (budget : Int) : State :=
  forIn (m := Id) Lean.Loop.mk
    ((none, p, budget, #[((loSt : Int), (hiSt : Int), dSt)]) : State) (body block quadrant n)

/-- The oracle's `quickSort` as the loop of `body`: the early exit if there is one, else the
rotation map and the budget the loop leaves. -/
def quick (block : ByteArray) (quadrant : Array Nat) (n : Nat) (p : Array Nat)
    (loSt hiSt dSt : Nat) (budget : Int) : Array Nat × Int :=
  Break.runK.match_1 (motive := fun _ => Id (Array Nat × Int))
    (loop block quadrant n p loSt hiSt dSt budget).1 (fun r => pure r)
    (fun _ => pure ((loop block quadrant n p loSt hiSt dSt budget).2.1,
      (loop block quadrant n p loSt hiSt dSt budget).2.2.1))

/-- The oracle's `quickSort` is `quick`: the same loops, one after the other. -/
theorem quick_eq (p : Array Nat) (block : ByteArray) (quadrant : Array Nat)
    (n loSt hiSt dSt : Nat) (budget : Int) :
    quickSort p block quadrant n loSt hiSt dSt budget =
      quick block quadrant n p loSt hiSt dSt budget := by
  unfold quickSort quick loop body rangeStep finish partition scanLo scanHi swaps swapBlock
  dsimp only [Id.run, bind, pure]

/-- What `quick` returns, without the matcher: the early exit if there is one, else the rotation
map and the budget the loop leaves. -/
theorem quick_eq_getD (p : Array Nat) (block : ByteArray) (quadrant : Array Nat)
    (n loSt hiSt dSt : Nat) (budget : Int) :
    quick block quadrant n p loSt hiSt dSt budget =
      (loop block quadrant n p loSt hiSt dSt budget).1.getD
        ((loop block quadrant n p loSt hiSt dSt budget).2.1,
          (loop block quadrant n p loSt hiSt dSt budget).2.2.1) := by
  unfold quick
  cases (loop block quadrant n p loSt hiSt dSt budget).1 <;> rfl

end Bzip2.Proofs.Compress.MainSort.QuickModel
