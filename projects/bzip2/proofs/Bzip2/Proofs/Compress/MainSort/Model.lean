import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

/-!
# The main sort as functions of its phases

The oracle's copy of `mainSort` (`MainSort.sort?`, `blocksort.c:751-1011`) is one `do` block. This
module copies its loops as functions of their own, so that each can be specified and proved
about alone, and shows with `rfl` that `sort?` is these functions put together (`sort_eq`).
What each part follows in C:

* `extend`: the first 34 bytes copied after the block (`blocksort.c:795-796`).
* `hist`, `prefixSums`, `place`: the radix sort on the first two bytes of each rotation, with the
  rotation `i` counted in the bucket `block[i] * 256 + block[i + 1]` (`blocksort.c:772-792`),
  the sums that make the counts the end of each bucket (`blocksort.c:803`), and the placement
  of the rotations from the last one down (`blocksort.c:805-830`). After the placement
  `count[b]` is the first place of the bucket `b`, as `ftab[b]` is in C.
* `runOrder`: the order the big buckets (one per first byte) are processed in, the smallest
  first, by a Shell sort (`blocksort.c:837-860`).
* `mainBody` is one iteration of the loop over the big buckets (`blocksort.c:868-1006`), made of
  `step1` (sort the small buckets `[ss, j]` with `quickSort`, `blocksort.c:886-907`),
  `step2` (scan the big bucket to make the order of the buckets `[t, ss]`, `blocksort.c:918-935`,
  with `copyInit`, `fwdScan` and `bwdScan`), `markSmall` (`blocksort.c:946`) and `step3` (the
  quadrant values of the big bucket, `blocksort.c:994-1002`, with `shiftsOf`). The loop ends
  early if the work budget, which starts at `9 * n` (`blocksort.c:1065-1066`: the work factor 30
  gives `(30 - 1) / 3 = 9`), is used up (`blocksort.c:902`); `sort?` then returns `none`
  (C calls `fallbackSort`, `blocksort.c:1075-1080`).

Choices: `MainState`, the state of the loop over the big buckets, is `(r, quadrant, p, bigDone,
smallDone, budget)`; `r` is the early exit, `some none` when the budget is used up, as the `do`
notation makes it for a `return` inside the loop. The two `match`es of the oracle are the ones the
elaborator picked, `Break.runK.match_1` (on the `Option` of the early exit) and `quickSort.match_1`
(on the pair that `quickSort` returns); the models use these same matchers, because `rfl` cannot
see that two matchers with the same cases are one.
-/

namespace Bzip2.Proofs.Compress.MainSort.Model

open private quickSort quickSort.match_1 from Bzip2.Oracle.Compress.MainSort

/-- The block with its first 34 bytes copied after its end (`blocksort.c:795-796`). -/
def extend (input : ByteArray) : ByteArray :=
  forIn (m := Id) [:34] input fun i block => pure (ForInStep.yield (block.push (input.get! i)))

/-- The count of rotations per two-byte bucket (`blocksort.c:772-792`). -/
def hist (input : ByteArray) (n : Nat) (count : Array Nat) : Array Nat :=
  forIn (m := Id) [:n] count fun i count =>
    pure (ForInStep.yield (count.modify
      ((input.get! i).toNat * 256 + (input.get! ((i + 1) % n)).toNat) (· + 1)))

/-- The counts added up, so that `count[b]` is the end of the bucket `b` (`blocksort.c:803`). -/
def prefixSums (count : Array Nat) : Array Nat :=
  forIn (m := Id) [1:65537] count fun i count =>
    pure (ForInStep.yield (count.set! i (count[i]! + count[i - 1]!)))

/-- The placement of the rotations, from the last one down, at the last free place of their
bucket (`blocksort.c:805-830`): returns the counts, which are then the first places of the
buckets, and the rotation map. -/
def place (input : ByteArray) (n : Nat) (count p : Array Nat) : Array Nat × Array Nat :=
  forIn (m := Id) [:n] (count, p) fun off s =>
    pure (ForInStep.yield
      (s.1.set! ((input.get! (n - 1 - off)).toNat * 256 +
          (input.get! ((n - 1 - off + 1) % n)).toNat)
        (s.1[(input.get! (n - 1 - off)).toNat * 256 +
          (input.get! ((n - 1 - off + 1) % n)).toNat]! - 1),
       s.2.set! (s.1[(input.get! (n - 1 - off)).toNat * 256 +
          (input.get! ((n - 1 - off + 1) % n)).toNat]! - 1) (n - 1 - off)))

/-- The order the big buckets are processed in: the bytes `0 .. 255` ordered by the size of their
bucket, by the Shell sort of `blocksort.c:837-860` (`count` has the first places of the buckets). -/
def runOrder (count : Array Nat) : Array Nat :=
  (forIn (m := Id) Lean.Loop.mk (Array.range 256, 364) fun _ s =>
    let h := s.2 / 3
    let order := forIn (m := Id) [h:256] s.1 fun i order =>
      let v := order[i]!
      let freqV := count[(v + 1) * 256]! - count[v * 256]!
      let r := forIn (m := Id) Lean.Loop.mk (order, i) fun _ s' =>
        if count[(s'.1[s'.2 - h]! + 1) * 256]! - count[s'.1[s'.2 - h]! * 256]! > freqV then
          if s'.2 - h ≤ h - 1 then
            pure (ForInStep.done (s'.1.set! s'.2 s'.1[s'.2 - h]!, s'.2 - h))
          else pure (ForInStep.yield (s'.1.set! s'.2 s'.1[s'.2 - h]!, s'.2 - h))
        else pure (ForInStep.done (s'.1, s'.2))
      pure (ForInStep.yield (r.1.set! r.2 v))
    if (h == 1) = true then pure (ForInStep.done (order, h))
    else pure (ForInStep.yield (order, h))).1

/-- The state of the loop of `step1`: the early exit, the rotation map, the small buckets done
and the budget. -/
abbrev Step1State := Option (Option (Array Nat)) × Array Nat × Array Bool × Int

/-- Step 1 for the big bucket `ss` (`blocksort.c:886-907`): `quickSort` every small bucket
`[ss, j]`, `j ≠ ss`, not done yet and with more than one rotation, from the depth 2
(`BZ_N_RADIX`), and mark it done. Stops with the early exit `some none` when the budget is
negative after a sort (`blocksort.c:902`). -/
def step1 (block : ByteArray) (quadrant count : Array Nat) (n ss : Nat) (p : Array Nat)
    (smallDone : Array Bool) (budget : Int) : Step1State :=
  forIn (m := Id) [:256] ((none, p, smallDone, budget) : Step1State) fun j s =>
    if (j != ss) = true then
      if (!s.2.2.1[ss * 256 + j]!) = true then
        if count[ss * 256 + j + 1]! - 1 > count[ss * 256 + j]! then
          quickSort.match_1 (fun _ => Id (ForInStep Step1State))
            (quickSort s.2.1 block quadrant n count[ss * 256 + j]!
              (count[ss * 256 + j + 1]! - 1) 2 s.2.2.2)
            (fun sorted left =>
              if left < 0 then pure (ForInStep.done (some none, sorted, s.2.2.1, left))
              else pure (ForInStep.yield (none, sorted, s.2.2.1.set! (ss * 256 + j) true, left)))
        else pure (ForInStep.yield (none, s.2.1, s.2.2.1.set! (ss * 256 + j) true, s.2.2.2))
      else pure (ForInStep.yield (none, s.2.1, s.2.2.1.set! (ss * 256 + j) true, s.2.2.2))
    else pure (ForInStep.yield (none, s.2.1, s.2.2.1, s.2.2.2))

/-- The start (`copyStart[j]`) and the last place (`copyEnd[j]`) of the small bucket `[j, ss]`
for every `j` (`blocksort.c:919-922`). -/
def copyInit (count : Array Nat) (ss : Nat) : Array Nat × Array Int :=
  forIn (m := Id) [:256] ((Array.replicate 256 0 : Array Nat), (Array.replicate 256 0 : Array Int))
    fun j s =>
      pure (ForInStep.yield (s.1.set! j count[j * 256 + ss]!,
        s.2.set! j ((count[j * 256 + ss + 1]! : Int) - 1)))

/-- The forward scan of step 2 (`blocksort.c:923-928`): from the first place `fwd` of the big
bucket `ss` up to the start of the free places of the small bucket `[ss, ss]`
(`copyStart[ss]`, which the scan itself moves), the rotation before the one at the place goes
to the next free place of the small bucket `[c, ss]` of its first byte `c`, unless the big bucket
of `c` is done. Returns the rotation map, `copyStart` and `fwd`. -/
def fwdScan (input : ByteArray) (n : Nat) (bigDone : Array Bool) (ss : Nat)
    (p copyStart : Array Nat) (fwd : Nat) : Array Nat × Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk (p, copyStart, fwd) fun _ s =>
    if s.2.2 < s.2.1[ss]! then
      if (!bigDone[(input.get! ((s.1[s.2.2]! + n - 1) % n)).toNat]!) = true then
        pure (ForInStep.yield (s.1.set! s.2.1[(input.get! ((s.1[s.2.2]! + n - 1) % n)).toNat]!
          ((s.1[s.2.2]! + n - 1) % n),
          s.2.1.modify (input.get! ((s.1[s.2.2]! + n - 1) % n)).toNat (fun x => x + 1), s.2.2 + 1))
      else pure (ForInStep.yield (s.1, s.2.1, s.2.2 + 1))
    else pure (ForInStep.done (s.1, s.2.1, s.2.2))

/-- The backward scan of step 2 (`blocksort.c:929-934`), the mirror of `fwdScan`: from the last
place `rev` of the big bucket down to the end of the free places of `[ss, ss]`
(`copyEnd[ss]`), the rotation before the one at the place goes to the last free place of `[c,
ss]`, unless the big bucket of `c` is done. `copyEnd` and `rev` are `Int` as in C: they can be
`-1`. -/
def bwdScan (input : ByteArray) (n : Nat) (bigDone : Array Bool) (ss : Nat)
    (p : Array Nat) (copyEnd : Array Int) (rev : Int) : Array Nat × Array Int × Int :=
  forIn (m := Id) Lean.Loop.mk (p, copyEnd, rev) fun _ s =>
    if s.2.2 > s.2.1[ss]! then
      if (!bigDone[(input.get! ((s.1[s.2.2.toNat]! + n - 1) % n)).toNat]!) = true then
        pure (ForInStep.yield (s.1.set!
          s.2.1[(input.get! ((s.1[s.2.2.toNat]! + n - 1) % n)).toNat]!.toNat
          ((s.1[s.2.2.toNat]! + n - 1) % n),
          s.2.1.modify (input.get! ((s.1[s.2.2.toNat]! + n - 1) % n)).toNat (fun x => x - 1),
          s.2.2 - 1))
      else pure (ForInStep.yield (s.1, s.2.1, s.2.2 - 1))
    else pure (ForInStep.done (s.1, s.2.1, s.2.2))

/-- Step 2 for the big bucket `ss` (`blocksort.c:918-935`): the rotation map after the forward and
the backward scan. -/
def step2 (input : ByteArray) (n : Nat) (count : Array Nat) (bigDone : Array Bool) (ss : Nat)
    (p : Array Nat) : Array Nat :=
  (bwdScan input n bigDone ss
    (fwdScan input n bigDone ss p (copyInit count ss).1 count[ss * 256]!).1
    (copyInit count ss).2 ((count[(ss + 1) * 256]! : Int) - 1)).1

/-- The small buckets `[c, ss]` marked done for every `c` (`blocksort.c:946`). -/
def markSmall (smallDone : Array Bool) (ss : Nat) : Array Bool :=
  forIn (m := Id) [:256] smallDone fun c sd => pure (ForInStep.yield (sd.set! (c * 256 + ss) true))

/-- The number of bits the places of a big bucket of `size` rotations are shifted by to fit a
quadrant value (`blocksort.c:994`). -/
def shiftsOf (size : Nat) : Nat :=
  forIn (m := Id) Lean.Loop.mk 0 fun _ shifts =>
    if size >>> shifts > 65534 then pure (ForInStep.yield (shifts + 1))
    else pure (ForInStep.done shifts)

/-- Step 3 for the big bucket `ss` (`blocksort.c:987-1004`): the quadrant value of the rotation
at the place `j` of the big bucket is `j` shifted, also for the copy of the first 34 bytes after
the block (`blocksort.c:999-1001`). -/
def step3 (count p quadrant : Array Nat) (n ss : Nat) : Array Nat :=
  forIn (m := Id) [:count[(ss + 1) * 256]! - count[ss * 256]!] quadrant fun j quadrant =>
    if p[count[ss * 256]! + j]! < 34 then
      pure (ForInStep.yield ((quadrant.set! p[count[ss * 256]! + j]!
        (j >>> shiftsOf (count[(ss + 1) * 256]! - count[ss * 256]!))).set!
          (p[count[ss * 256]! + j]! + n)
        (j >>> shiftsOf (count[(ss + 1) * 256]! - count[ss * 256]!))))
    else pure (ForInStep.yield (quadrant.set! p[count[ss * 256]! + j]!
        (j >>> shiftsOf (count[(ss + 1) * 256]! - count[ss * 256]!))))

/-- The state of the loop over the big buckets: the early exit, the quadrant values, the rotation
map, the big buckets done, the small buckets done and the budget. -/
abbrev MainState := Option (Option (Array Nat)) × Array Nat × Array Nat × Array Bool ×
  Array Bool × Int

/-- One iteration of the loop over the big buckets (`blocksort.c:868-1006`), for the `oi`-th of
the buckets in the order `order`. -/
def mainBody (input block : ByteArray) (n : Nat) (count order : Array Nat) (oi : Nat)
    (s : MainState) : Id (ForInStep MainState) :=
  let r1 := step1 block s.2.1 count n order[oi]! s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2
  Break.runK.match_1 (motive := fun _ => Id (ForInStep MainState)) r1.1
    (fun r => pure (ForInStep.done (some r, s.2.1, r1.2.1, s.2.2.2.1, r1.2.2.1, r1.2.2.2)))
    (fun _ =>
      let p2 := step2 input n count s.2.2.2.1 order[oi]! r1.2.1
      if oi < 255 then
        pure (ForInStep.yield (none, step3 count p2 s.2.1 n order[oi]!, p2,
          s.2.2.2.1.set! order[oi]! true, markSmall r1.2.2.1 order[oi]!, r1.2.2.2))
      else
        pure (ForInStep.yield (none, s.2.1, p2, s.2.2.2.1.set! order[oi]! true,
          markSmall r1.2.2.1 order[oi]!, r1.2.2.2)))

/-- The counts the radix pass leaves: the first places of the buckets after `place`. -/
def counts (input : ByteArray) : Array Nat :=
  (place input input.size (prefixSums (hist input input.size (Array.replicate 65537 0)))
    (Array.replicate input.size 0)).1

/-- The rotation map the radix pass leaves. -/
def radixed (input : ByteArray) : Array Nat :=
  (place input input.size (prefixSums (hist input input.size (Array.replicate 65537 0)))
    (Array.replicate input.size 0)).2

/-- The loop over the big buckets (`blocksort.c:868-1006`) from the state the radix pass and the
order leave. -/
def mainLoop (input : ByteArray) : MainState :=
  forIn (m := Id) [:256]
    ((none, Array.replicate (input.size + 34) 0, radixed input, Array.replicate 256 false,
      Array.replicate 65536 false, (input.size : Int) * 9) : MainState)
    fun oi s => mainBody input (extend input) input.size (counts input)
      (runOrder (counts input)) oi s

/-- The oracle's `sort?` as the functions of this module: nothing for an empty block, otherwise
the rotation map after the loop over the big buckets, or `none` if it ended early. -/
def sortM (input : ByteArray) : Option (Array Nat) :=
  if (input.size == 0) = true then some #[]
  else
    Break.runK.match_1 (motive := fun _ => Option (Array Nat)) (mainLoop input).1
      (fun r => r) (fun _ => some (mainLoop input).2.2.1)

/-- The oracle's `MainSort.sort?` is `sortM`: the same loops, one after the other. -/
theorem sort_eq (input : ByteArray) : Bzip2.Oracle.Compress.MainSort.sort? input = sortM input := by
  unfold Bzip2.Oracle.Compress.MainSort.sort?
  unfold sortM mainLoop mainBody step1 step2 step3 copyInit fwdScan bwdScan markSmall shiftsOf
    runOrder counts radixed place prefixSums hist extend
  dsimp only [Id.run, bind, pure]
  rfl

end Bzip2.Proofs.Compress.MainSort.Model
