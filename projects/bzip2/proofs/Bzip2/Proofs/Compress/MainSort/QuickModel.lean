import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.MainSort

namespace Bzip2.Proofs.Compress.MainSort.QuickModel

open private simpleSort quickSort med3 swap quickSort.match_1 quickSort.match_3 quickSort.swapNext
  quickSort.sizeOf from Bzip2.Oracle.Compress.MainSort

/-- The first inner loop of the partition. -/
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

/-- The second inner loop of the partition. -/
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

/-- The partition loop. -/
def partition (p : Array Nat) (key : Nat → Nat) (lo hi : Int) (med : Nat) :
    Array Nat × Int × Int × Int × Int :=
  forIn (m := Id) Lean.Loop.mk (p, lo, lo, hi, hi) fun _ s =>
    let r1 := scanLo s.1 key med s.2.2.2.1 s.2.1 s.2.2.1
    let r2 := scanHi r1.1 key med r1.2.1 s.2.2.2.1 s.2.2.2.2
    if r1.2.1 > r2.2.1 then pure (ForInStep.done (r2.1, r1.2.1, r1.2.2, r2.2.1, r2.2.2))
    else
      pure (ForInStep.yield
        (swap r2.1 r1.2.1.toNat r2.2.1.toNat, r1.2.1 + 1, r1.2.2, r2.2.1 - 1, r2.2.2))

/-- Block swap. -/
def swapBlock (p : Array Nat) (a b : Int) (n : Nat) : Array Nat :=
  forIn (m := Id) [:n] p fun j s => pure (ForInStep.yield (swap s (a + j).toNat (b + j).toNat))

/-- The two block swaps. -/
def swaps (q : Array Nat) (lo hi unLo ltLo unHi gtHi : Int) : Array Nat :=
  let leftN := min (ltLo - lo) (unLo - ltLo)
  let p := swapBlock q lo (unLo - leftN) leftN.toNat
  let rightN : Int := min (hi - gtHi) (gtHi - unHi)
  swapBlock p unLo (hi - rightN + 1) rightN.toNat

/-- The state of the loop. -/
abbrev State := Option (Array Nat × Int) × Array Nat × Int × Array (Int × Int × Nat)

/-- The last step: sort the three ranges by size and push them. -/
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

/-- One iteration of the loop. -/
def body (block : ByteArray) (quadrant : Array Nat) (n : Nat) (_ : Unit) (s : State) :
    Id (ForInStep State) :=
  if (!s.2.2.2.isEmpty) = true then
    quickSort.match_3 (fun _ => Id (ForInStep State)) s.2.2.2.back! fun lo hi d =>
      if (decide (hi - lo < 20) || decide (d > 14)) = true then
        quickSort.match_1 (fun _ => Id (ForInStep State))
          (simpleSort s.2.1 block quadrant n lo hi d s.2.2.1) fun sorted left =>
          if left < 0 then pure (ForInStep.done (some (sorted, left), sorted, left, s.2.2.2.pop))
          else pure (ForInStep.yield (none, sorted, left, s.2.2.2.pop))
      else
        let med := med3 (block.get! (s.2.1[lo.toNat]! + d)).toNat
          (block.get! (s.2.1[hi.toNat]! + d)).toNat
          (block.get! (s.2.1[((lo + hi) / 2).toNat]! + d)).toNat
        let r := partition s.2.1 (fun v => (block.get! (v + d)).toNat) lo hi med
        if r.2.2.2.2 < r.2.2.1 then
          pure (ForInStep.yield (none, r.1, s.2.2.1, s.2.2.2.pop.push (lo, hi, d + 1)))
        else
          let p := swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
          let a : Int × Int × Nat := (lo, lo + r.2.1 - r.2.2.1 - 1, d)
          let b : Int × Int × Nat := (hi - (r.2.2.2.2 - r.2.2.2.1) + 1, hi, d)
          let c : Int × Int × Nat := (a.2.1 + 1, b.1 - 1, d + 1)
          finish p s.2.2.1 s.2.2.2.pop #[a, b, c]
  else pure (ForInStep.done (none, s.2.1, s.2.2.1, s.2.2.2))

/-- The oracle's `quickSort` as the loop of `body`. -/
def quick (block : ByteArray) (quadrant : Array Nat) (n : Nat) (p : Array Nat)
    (loSt hiSt dSt : Nat) (budget : Int) : Array Nat × Int :=
  let s := forIn (m := Id) Lean.Loop.mk
    ((none, p, budget, #[((loSt : Int), (hiSt : Int), dSt)]) : State) (body block quadrant n)
  Break.runK.match_1 (motive := fun _ => Id (Array Nat × Int)) s.1 (fun r => pure r)
    (fun _ => pure (s.2.1, s.2.2.1))

theorem quick_eq (p : Array Nat) (block : ByteArray) (quadrant : Array Nat)
    (n loSt hiSt dSt : Nat) (budget : Int) :
    quickSort p block quadrant n loSt hiSt dSt budget =
      quick block quadrant n p loSt hiSt dSt budget := by
  unfold quickSort quick body finish partition scanLo scanHi swaps swapBlock
  dsimp only [Id.run, bind, pure]
  rfl

end Bzip2.Proofs.Compress.MainSort.QuickModel
