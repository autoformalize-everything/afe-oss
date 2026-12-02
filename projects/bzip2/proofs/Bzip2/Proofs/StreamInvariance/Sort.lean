import Bzip2.Proofs.Compress.Exact
import Bzip2.Proofs.Compress.MainSort.Sort
import Bzip2.Proofs.Compress.MainSort.Quick
import Bzip2.Proofs.Compress.MainSort.Step2

/-!
# Stream invariance: the exact transform's pointer, for every work factor

`ExactBwt.bwt block workFactor` takes the pointer from the main sort run with the stream's work
factor (`blocksort.c:1063-1066`), falling back to the fallback sort when its budget is used up.
`Bzip2.Proofs.Compress.Exact` proves that the pointer points at the block for the work factor 30
only: the loop of the main sort there starts with the budget `9 * n`. The main sort sorts
whatever its budget (the lemmas about its parts are about any budget), so it does for every work
factor.

* `mainLoopB`, `sortMB`, `sort_eqB`: `Model.mainLoop` and `Model.sortM` with the budget per byte
  `b` as a parameter, the loop starting with the budget `n * b` (`budgetInit`,
  `blocksort.c:1065-1066`), and `MainSort.sort? input wf` is `sortMB input (budgetPerByte wf)`.
* `mainInv_initB`, `mainLoop_specB`, `mainSortSortsW`: `MainSort.Sort.mainInv_init`,
  `mainLoop_spec` and `mainSortSorts_of_parts` for that loop; the step (`MainSort.Sort.main_step`)
  and the parts (`MainSort.Quick.quickSort_spec`, `MainSort.Step2.step2_spec`) are about any
  budget and are used as they are.
* `orderW`, `bwt_snd_of_aperiodicW`, `bwt_snd_of_periodicW`, `sortsRotations_orderW`,
  `pointsAtBlockW_of_sorts`: `Exact.order` and what `Exact` proves about it, with the work factor.
* `pointsAtBlockW`: the pointer points at the block, for every work factor.
-/

namespace Bzip2.Proofs.StreamInvariance.Sort

open Bzip2.Oracle.Compress
open Bzip2.Proofs.Compress
open Bzip2.Proofs.Compress.MainSort

/-- The pointer `ExactBwt.bwt` returns for the work factor `wf` points at the block in the
specification's sorted rotations. -/
def PointsAtBlockW (wf : Nat) (block : ByteArray) : Prop :=
  Bzip2.Spec.Bwt.IsOrigPtr block.data.toList (ExactBwt.bwt block wf).2

/-! ### The main sort with any budget -/

/-- The loop over the big buckets (`blocksort.c:868-1006`) from the state the radix pass and the
order leave, with the budget `n * b` (`blocksort.c:1065-1066`). -/
def mainLoopB (input : ByteArray) (b : Nat) : Model.MainState :=
  forIn (m := Id) [:256]
    ((none, Array.replicate (input.size + 34) 0, Model.radixed input, Array.replicate 256 false,
      Array.replicate 65536 false, (input.size : Int) * (b : Int)) : Model.MainState)
    fun oi s => Model.mainBody input (Model.extend input) input.size (Model.counts input)
      (Model.runOrder (Model.counts input)) oi s

/-- The oracle's `sort?` with the budget `b` per byte: nothing for an empty block, otherwise the
rotation map after `mainLoopB`, or `none` if it ended early. -/
def sortMB (input : ByteArray) (b : Nat) : Option (Array Nat) :=
  if (input.size == 0) = true then some #[]
  else
    Break.runK (mainLoopB input b).1 (fun _ => some (mainLoopB input b).2.2.1) (fun r => r)

/-- The oracle's `MainSort.sort?` for the work factor `wf` is `sortMB` with the budget per byte
`budgetPerByte wf`. -/
theorem sort_eqB (input : ByteArray) (wf : Nat) :
    MainSort.sort? input wf = sortMB input (MainSort.budgetPerByte wf) := by
  unfold MainSort.sort?
  unfold sortMB mainLoopB Model.mainBody Model.step1 Model.step2 Model.step3 Model.copyInit
    Model.fwdScan Model.bwdScan Model.markSmall Model.shiftsOf Model.runOrder Model.counts
    Model.radixed Model.place Model.prefixSums Model.hist Model.extend
  dsimp only [Id.run, bind, pure]
  rfl

/-- The state the radix pass leaves has `MainInv` for no big bucket done (`blocksort.c:769-866`),
whatever the budget per byte. -/
theorem mainInv_initB {w : ByteArray} (hw : 10000 ≤ w.size) (b : Nat) (order : Array Nat) :
    MainSort.Sort.MainInv w (Model.counts w) order 0
      ((none, Array.replicate (w.size + 34) 0, Model.radixed w, Array.replicate 256 false,
        Array.replicate 65536 false, (w.size : Int) * (b : Int)) : Model.MainState) := by
  have h := MainSort.Sort.mainInv_init hw order
  exact ⟨h.exit, h.quad, h.keySorted, h.bigSize, h.big, h.smallSize, h.small,
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _), h.bigSorted, h.colSorted⟩

/-- The loop over the big buckets with the budget `n * b` either ends early or leaves `MainInv`
for all 256 of them. -/
theorem mainLoop_specB {w : ByteArray} (b : Nat) (hw : 10000 ≤ w.size)
    (hmax : w.size ≤ 900000) :
    MainSort.Sort.MainInv w (Model.counts w) (Model.runOrder (Model.counts w)) 256
        (mainLoopB w b) ∨
      ∃ i, i < 256 ∧ (mainLoopB w b).1 = some none := by
  obtain ⟨hc, -⟩ := Radix.radix_spec w (by omega)
  have hext := Radix.ext_extend w (by omega)
  have ho := Order.order_spec (Model.counts w)
  unfold mainLoopB
  exact Gt.forIn_range_exit _
    (MainSort.Sort.MainInv w (Model.counts w) (Model.runOrder (Model.counts w)))
    (fun _ s => s.1 = some none) 256
    (fun oi s hoi h => MainSort.Sort.main_step Quick.quickSort_spec Step2.step2_spec hw hmax
      hext hc ho hoi h) _ (mainInv_initB hw b _)

/-- The main sort with the work factor `wf` lists the rotations of every block of 10000 to 900000
bytes in order, if it does not give up. -/
theorem mainSortSortsW (wf : Nat) (w : ByteArray) (o : Array Nat) (hw : 10000 ≤ w.size)
    (hmax : w.size ≤ 900000) (h : MainSort.sort? w wf = some o) :
    Exact.SortsRotations w o := by
  rw [sort_eqB] at h
  unfold sortMB at h
  have hz : ¬ ((w.size == 0) = true) := by rw [beq_iff_eq]; omega
  rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hz] at h
  rcases mainLoop_specB (MainSort.budgetPerByte wf) hw hmax with hI | ⟨_, _, hx⟩
  · rw [hI.exit] at h
    obtain rfl : (mainLoopB w (MainSort.budgetPerByte wf)).2.2.1 = o := Option.some.inj h
    obtain ⟨hc, -⟩ := Radix.radix_spec w (by omega)
    have hord := Order.order_spec (Model.counts w)
    have hks := hI.keySorted
    refine ⟨hks.2.1, ?_⟩
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < w.size := by simpa [hks.1] using hi
    have hj' : j < w.size := by simpa [hks.1] using hj
    show ¬ Spec.Bwt.key _ < Spec.Bwt.key _
    rw [Fallback.Sort.key_rotation, Fallback.Sort.key_rotation]
    apply not_lt.2
    have := MainSort.Sort.sorted_of_mainInv hc hord (by omega) hI (le_of_lt hij) hj'
    simpa [Basic.rot, getElem!_pos (mainLoopB w (MainSort.budgetPerByte wf)).2.2.1 i (by omega),
      getElem!_pos (mainLoopB w (MainSort.budgetPerByte wf)).2.2.1 j (by omega)] using this
  · rw [hx] at h
    exact absurd h (by simp)

/-! ### The pointer -/

/-- The order of the rotations' starts that C's sorts leave for the block with the work factor
`wf`, which `ExactBwt.bwt` searches for rotation 0 (`blocksort.c:1044-1081`,
`blocksort.c:1083-1088`): `Exact.order` with the work factor. -/
def orderW (wf : Nat) (block : ByteArray) : Array Nat :=
  if block.size < 10000 then FallbackSort.sort block else
    match MainSort.sort? block wf with
    | some sorted => sorted
    | none => FallbackSort.sort block

/-- On a block that is its own root `ExactBwt.bwt` returns `Compress.Bwt.bwt`'s pointer, whatever
the work factor. -/
theorem bwt_snd_of_aperiodicW (wf : Nat) (block : ByteArray)
    (h : Bwt.rootSize block = block.size) :
    (ExactBwt.bwt block wf).2 = (Bwt.bwt block).2 := by
  unfold ExactBwt.bwt
  simp only [Id.run, h, beq_self_eq_true, Bool.or_true, ↓reduceIte]
  rfl

/-- On a nonempty block that is a repetition of a shorter one, `ExactBwt.bwt` returns the row of
rotation 0 in `orderW`, or `Compress.Bwt.bwt`'s pointer if `orderW` does not hold it. -/
theorem bwt_snd_of_periodicW (wf : Nat) (block : ByteArray) (hn : block.size ≠ 0)
    (h : Bwt.rootSize block ≠ block.size) :
    (ExactBwt.bwt block wf).2 =
      ((orderW wf block).findIdx? (· == 0)).getD (Bwt.bwt block).2 := by
  unfold ExactBwt.bwt orderW
  have hn' : (block.size == 0) = false := by simpa using hn
  have h' : (Bwt.rootSize block == block.size) = false := by simpa using h
  simp only [Id.run, hn', h', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- For a nonempty block of at most 900000 bytes `orderW` sorts the rotations: the fallback sort
does (`Fallback.Sort.fallbackSortSorts`), and so does the main sort when it does not give up
(`mainSortSortsW`). -/
theorem sortsRotations_orderW (wf : Nat) (block : ByteArray) (hn : 0 < block.size)
    (hmax : block.size ≤ 900000) : Exact.SortsRotations block (orderW wf block) := by
  unfold orderW
  by_cases hs : block.size < 10000
  · simp only [hs, ↓reduceIte]
    exact Fallback.Sort.fallbackSortSorts block hn
  · simp only [hs, ↓reduceIte]
    rcases hm : MainSort.sort? block wf with _ | o
    · exact Fallback.Sort.fallbackSortSorts block hn
    · exact mainSortSortsW wf block o (by omega) hmax hm

/-- If `orderW wf block` sorts the rotations, the pointer `ExactBwt.bwt` returns for `wf` points at
the block (`Exact.pointsAtBlock_of_sorts` with the work factor). -/
theorem pointsAtBlockW_of_sorts (wf : Nat) (block : ByteArray) (hn : 0 < block.size)
    (h : Exact.SortsRotations block (orderW wf block)) : PointsAtBlockW wf block := by
  unfold PointsAtBlockW
  by_cases hr : Bwt.rootSize block = block.size
  · rw [bwt_snd_of_aperiodicW wf block hr]
    exact (Bzip2.Proofs.Bwt.bwt_eq_spec block).2 hn
  rw [bwt_snd_of_periodicW wf block (by omega) hr]
  rcases hf : (orderW wf block).findIdx? (· == 0) with _ | i
  · exact (Bzip2.Proofs.Bwt.bwt_eq_spec block).2 hn
  · obtain ⟨hi, h0, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    have hz : (orderW wf block)[i] = 0 := by simpa using h0
    have hlen : (orderW wf block).size = block.size := by
      have := h.1.length_eq
      simpa using this
    refine ⟨by simpa using (hlen ▸ hi), ?_⟩
    have hperm : ((orderW wf block).toList.map (Spec.Bwt.rotation block.data.toList)).Perm
        ((List.range block.data.toList.length).map (Spec.Bwt.rotation block.data.toList)) := by
      simpa using h.1.map (Spec.Bwt.rotation block.data.toList)
    rw [Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _ hperm h.2]
    have h1 : (orderW wf block)[i]? = some 0 := by rw [Array.getElem?_eq_getElem hi, hz]
    simp [Spec.Bwt.rotation, h1]

/-- For every work factor, the pointer of a nonempty block of at most 900000 bytes points at the
block. -/
theorem pointsAtBlockW (wf : Nat) (block : ByteArray) (hn : 0 < block.size)
    (hmax : block.size ≤ 900000) : PointsAtBlockW wf block :=
  pointsAtBlockW_of_sorts wf block hn (sortsRotations_orderW wf block hn hmax)

end Bzip2.Proofs.StreamInvariance.Sort
