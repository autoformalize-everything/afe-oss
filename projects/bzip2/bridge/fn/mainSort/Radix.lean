import fn.mainSort.RadixOrder
import fn.mainSort.StateCall

/-!
# `mainSort`: the radix sort and the running order

From the entry to the start of the main loop (`blocksort.c:769-866`): a call that meets `Hyps`,
with `verbosity < 4`, reaches the block `bb357`, the head of the main loop, with memory and locals
as `LoopAt 0` says (`mainSort_radix`, and `mainSort_radix_lifted` for the function with its
frame). No callee is called on the way, so there is no hypothesis about any.

The counts, the 34 bytes of the overshoot and the running sums are in `RadixCount`, the placing
of the pointers in `RadixPlace`, the Shell sort of the running order in `RadixOrder`. `StateCall`
proves that the form of memory in `LoopAt` survives a call of the main loop that has a frame.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Sort (MainInv)
open Bzip2.Proofs.Huffman.Loops (getElem!_replicate)

/-- The state the Oracle's loop starts in has the loop's invariant, for any budget that is not
negative (`MainSort.Sort.mainInv_init` is this for the budget of the work factor 30). -/
theorem mainInv_initState (w : ByteArray) (hw : 34 ≤ w.size) (ord : Array Nat) (b : Int)
    (hb : 0 ≤ b) : MainInv w (Model.counts w) ord 0 (initState w b) := by
  obtain ⟨-, hp⟩ := Radix.radix_spec w (by omega)
  have hbd : ∀ c, (Array.replicate 256 false)[c]! = false := fun c => by
    rw [getElem!_replicate]
    split <;> rfl
  have hsd : ∀ x, (Array.replicate 65536 false)[x]! = false := fun x => by
    rw [getElem!_replicate]
    split <;> rfl
  refine ⟨rfl, Quadrant.quadOk_init w hw, hp, by simp [initState], fun c _ => ?_,
    by simp only [initState, Array.size_replicate], fun x _ => ?_, hb, fun c _ hd => ?_,
    fun c j _ _ hd => ?_⟩
  · show (Array.replicate 256 false)[c]! = true ↔ _
    rw [hbd]
    exact ⟨fun h => absurd h (by simp), fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩
  · show (Array.replicate 65536 false)[x]! = true ↔
      (Array.replicate 256 false)[x / 256]! = true ∨ (Array.replicate 256 false)[x % 256]! = true
    rw [hsd, hbd, hbd]
    simp
  · exact absurd ((hbd c).symm.trans hd) (by simp)
  · exact absurd ((hbd j).symm.trans hd) (by simp)

/-- A run of a function body with `alloca`s, whether it returns or stops. -/
theorem run_frame_eq {α : Type} (x : M α) (mm : Mem) :
    (frame x).run mm = (match x.run mm with
      | .ok (a, m') => .ok (a, killStack mm.size m')
      | .error e => .error e) := by
  unfold frame
  rw [run_bind, run_get]
  dsimp only
  rw [run_bind]
  rcases x.run mm with e | ⟨a, m'⟩ <;> rfl

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-- The bytes the radix sort and the running order leave hold the Oracle's starting state. -/
theorem holds_initState (h : Hyps E m A O w wf) (X : Bytes) (hX : Ordered O w A X) :
    Holds O w A (initState w
      ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) X := by
  have hn := h.n_ge
  have hqa := h.quad_after
  have hqs := h.quad_size
  have hs := hX.placed.sizes
  have hK : X.K.size = O.block.bytes.size := hs.K
  have hcounts : (Model.counts w).size = 65537 := (Radix.radix_spec w (by omega)).1.1
  have hsd : ∀ x, (Array.replicate 65536 false)[x]! = false := fun x => by
    rw [getElem!_replicate]
    split <;> rfl
  refine
    { p := hX.placed.p
      p_outside := hX.placed.p_outside
      block := ⟨by simp; omega, fun j hj => ?_⟩
      quad := ⟨by simp [initState]; omega, fun j hj => ?_⟩
      block_outside := hX.placed.block.block_outside
      ftab := ?_
      ftab_outside := hX.placed.ftab_outside
      budget := ?_
      budget_outside := by rw [hX.placed.b]; exact outside_refl _ _ _
      order := hX.order.words
      order_size := hX.order.size
      bigDone := ⟨by simp [initState, hs.J], fun j hj => ?_⟩
      bigDone_size := hs.J
      copyStart_size := hs.C
      copyEnd_size := hs.D }
  · have hj' : j < w.size + 34 := by simpa using hj
    have e : (blockArr w)[j]! = byte w j := blockArr_get w hj'
    unfold blockArr at e
    rw [e]
    exact hX.placed.block.block j hj'
  · have hj' : j < w.size + 34 := by simpa [initState] using hj
    show Cell 16 X.K A.qo j (Array.replicate (w.size + 34) 0)[j]!
    rw [getElem!_replicate, ite_eq_left hj']
    exact hX.placed.block.quad j hj'
  · have e : ftabWords (Model.counts w) (Array.replicate 65536 false) = Model.counts w := by
      unfold ftabWords
      apply Array.ext
      · rw [Array.size_ofFn, hcounts]
      · intro i h1 h2
        rw [Array.getElem_ofFn]
        show (Model.counts w)[i]! +
          (if (Array.replicate 65536 false)[i]! then 2097152 else 0) = (Model.counts w)[i]
        rw [hsd, ite_eq_right Bool.false_ne_true, Nat.add_zero, getElem!_pos (Model.counts w) i h2]
    show Words 32 X.F 0 (ftabWords (Model.counts w) (Array.replicate 65536 false))
    rw [e]
    exact hX.placed.ftab
  · show Cell 32 X.B 0 0 ((w.size : Int) *
      (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int)).toNat
    rw [← Int.natCast_mul, Int.toNat_natCast, hX.placed.b]
    exact h.budget_bytes
  · have hj' : j < 256 := by simpa [initState] using hj
    have e : ((Array.replicate 256 false).map Bool.toNat)[j]! = 0 := by
      rw [getElem!_pos _ j (by simpa using hj'), Array.getElem_map, Array.getElem_replicate]
      rfl
    show Cell 8 X.J 0 j ((Array.replicate 256 false).map Bool.toNat)[j]!
    rw [e]
    exact hX.bigDone j hj'

/-- **The first half of `mainSort`.** A call that meets `Hyps`, with `verbosity < 4`, runs from
the entry block to the head of the main loop, with whatever fuel is left, and `LoopAt 0` holds
there: `ftab` is the counts, `ptr` the radix sort, `quadrant` zero, `runningOrder` the order of the
big buckets, `bigDone` clear, the budget `n * budgetPerByte workFactor`, `numQSorted` 0. -/
theorem mainSort_radix (h : Hyps E m A O w wf) (verb : BitVec 32) (hv : verb.toInt < 4) :
    ∃ mm, LoopAt E m A O w wf 0 0 (initState w
        ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) mm ∧
      ∃ k, ∀ fuel,
        (Step.run (step E) (fuel + k) (entryLabel A w verb)).run m =
          (Step.run (step E) fuel (headLabel m A w verb 0 0)).run mm := by
  have hn := h.n_ge
  obtain ⟨X1, h1, r1⟩ := reach_counted h verb hv
  obtain ⟨X2, h2, r2⟩ := reach_placed h verb X1 h1
  obtain ⟨X3, h3, r3⟩ := reach_ordered h verb X2 h2
  refine ⟨mem E m A X3, ?_, r1.trans (r2.trans r3)⟩
  exact
    { memory := ⟨X3, #[], (Array.append_empty).symm, by simp [DeadStack],
        holds_initState h X3 h3⟩
      oracle := rfl
      inv := mainInv_initState w (by omega) _ _
        (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      orderPerm := Order.order_spec _
      counts := (Radix.radix_spec w (by omega)).1
      i_le := by omega
      q_le := by omega
      budget_le := Int.le_refl _ }

/-- `mainSort_radix` for the lifted function: a run of `lifted` is the run from the head of the
main loop, in a memory where `LoopAt 0` holds, followed by the end of the frame. -/
theorem mainSort_radix_lifted (h : Hyps E m A O w wf) (verb : BitVec 32) (hv : verb.toInt < 4) :
    ∃ mm, LoopAt E m A O w wf 0 0 (initState w
        ((w.size : Int) * (Bzip2.Oracle.Compress.MainSort.budgetPerByte wf : Int))) mm ∧
      ∃ k, ∀ fuel,
        (lifted E (fuel + k) (.mem A.pb 0) (.mem A.bb 0) (.mem A.bb (A.qo : Int)) (.mem A.fb 0)
            (BitVec.ofNat 32 w.size) verb (.mem A.kb 0)).run m =
          (match (Step.run (step E) fuel (headLabel m A w verb 0 0)).run mm with
            | .ok (r, m') => .ok (r, killStack m.size m')
            | .error e => .error e) := by
  obtain ⟨mm, hl, k, hk⟩ := mainSort_radix h verb hv
  refine ⟨mm, hl, k, fun fuel => ?_⟩
  unfold lifted
  rw [run_frame_eq]
  have := hk fuel
  unfold entryLabel at this
  rw [this]
  rcases (Step.run (step E) fuel (headLabel m A w verb 0 0)).run mm with e | ⟨r, m'⟩ <;> rfl

end

end Bzip2.Bridge.Fn.mainSort
