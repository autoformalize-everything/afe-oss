import fn.BZ2_hbMakeCodeLengths.Lengths

/-!
# `BZ2_hbMakeCodeLengths`: one trip, the scaling, and the outer loop

One trip of the `while (True)` loop (`huffman.c:82-147`) from `bb40` to `bb292` is the
Oracle's `Pass.pass` (`trip_run`); the scaling (`bb296`/`bb298`, `huffman.c:142-146`) is its
`Pass.flatten` (`flatten_loop`); and the whole loop, from `bb40` to the return, is the Oracle's
`Outer` loop (`outer_loop`), by induction on its measure `Outer.mu`, which falls on every trip
that goes on (`Outer.body_yield`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (getElem!_set! getElem!_replicate ite_of_true ite_of_false
  forIn_loop_unfold)
open Bzip2.Proofs.Huffman.Merge (MState mergeBody heapBuild_eq heapBuild_spec MInv_init
  mergeLoop_eq)
open Bzip2.Proofs.Huffman.Pass (pass heapBuild mergeLoop lengthsLoop flatten)
open Bzip2.Proofs.Huffman.Walk (lengthsLoop_eq)
open Bzip2.Proofs.Huffman.Outer (Inv mu body flattenStep flatten_eq body_yield)

theorem run_shl_eight32 (a : Nat) (m : Mem) :
    (shl false false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (8 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a * 2 ^ 8)), m) :=
  run_shl_ofNat32 a 8 m (by omega)

theorem flatv (w : Nat) : (1 + (w >>> 8) / 2) <<< 8 = (1 + w / 256 / 2) * 2 ^ 8 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem flag8_ne (b : Bool) : (flag8 b != (0 : BitVec 8)) = b := flag_ne b

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

/-- `bb265` and `bb268` (`huffman.c:112-115`): `nNodes < BZ_MAX_ALPHA_SIZE * 2` holds, the
`AssertH` is not reached; the lengths loop starts. -/
theorem blk265 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (Nf : Nat) (hN : Nf < 516)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb265 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (BitVec.ofNat 32 Nf))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb269 (flag8 false) (BitVec.ofNat 32 1) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB H W P) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb265, bb268, run_pure, slt_516 Nf hN, ↓reduceIte]
  rfl

/-- `bb292` and `bb311` (`huffman.c:123`): no length too long, the function returns. -/
theorem blk292_done (a : Ptr) (a15 a16 : BitVec 32) (S : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb292 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (flag8 false))).run S = .ok ((), S) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb292, flag8_ne, Bool.false_eq_true, ↓reduceIte,
    run_pure, bb311]

/-- `bb292` (`huffman.c:123`): a length is too long, the scaling starts. -/
theorem blk292_more (a : Ptr) (a15 a16 : BitVec 32) (S : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb292 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (flag8 true))).run S =
      (Step.run (step E) fuel (.bb296 (BitVec.ofNat 32 (0 + 1)) a a15 a16 (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run S := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb292, flag8_ne, ↓reduceIte, run_pure]
  rfl

/-- **The scaling** (`huffman.c:142-146`), from leaf `c + 1` back to `bb40`: the Oracle's fold of
`flattenStep`. -/
theorem flatten_loop (a : Ptr) (a16 : BitVec 32) (H P : Nat → Option Nat) (α : Nat) (hα : α ≤ 258) :
    ∀ r c (W : Nat → Option Nat) (w : Array Nat), c + r = α → w.size = 2 * α + 2 →
      (∀ j, 1 ≤ j → j ≤ α → W j = some w[j]!) → (∀ j : Nat, w[j]! < 2 ^ 31) →
      ∃ k ≤ 2 * r + 1, ∃ W' : Nat → Option Nat,
        (∀ j, 1 ≤ j → j ≤ α → W' j = some ((List.range' (c + 1) r).foldl flattenStep w)[j]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb296 (BitVec.ofNat 32 (c + 1)) a
          (BitVec.ofNat 32 α) a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb40 a (BitVec.ofNat 32 α) a16 (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run (St m lb ol LB H W' P) := by
  intro r
  induction r with
  | zero =>
    intro c W w hc hws hW hwlt
    refine ⟨1, by omega, W, fun j h1 h2 => ?_, fun fuel => ?_⟩
    · simp only [List.range'_zero, List.foldl_nil]
      exact hW j h1 h2
    · have hc' : ¬ c + 1 ≤ α := by omega
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb296, sle_ofNat32 (c + 1) α (by omega) (by omega), hc',
        decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ r ih =>
    intro c W w hc hws hW hwlt
    have hwc := hwlt (c + 1)
    have eW : W (c + 1) = some w[c + 1]! := hW (c + 1) (by omega) (by omega)
    have hv : (1 + w[c + 1]! / 256 / 2) * 2 ^ 8 < 2 ^ 31 := by omega
    have hstep : flattenStep w (c + 1) = w.set! (c + 1) ((1 + w[c + 1]! / 256 / 2) * 2 ^ 8) := by
      unfold flattenStep
      rw [flatv]
    obtain ⟨k, hk, W', hW', hrun⟩ := ih (c + 1) (upd W (c + 1) ((1 + w[c + 1]! / 256 / 2) * 2 ^ 8))
      (flattenStep w (c + 1)) (by omega) (by rw [hstep, Array.size_set!]; exact hws)
      (by
        intro j h1 h2
        rw [hstep, getElem!_set!]
        unfold upd
        by_cases e : j = c + 1
        · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
        · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hW j h1 h2])
      (by
        intro j
        rw [hstep, getElem!_set!]
        split
        · exact hv
        · exact hwlt j)
    refine ⟨k + 2, by omega, W', fun j h1 h2 => ?_, fun fuel => ?_⟩
    · rw [List.range'_succ, List.foldl_cons]
      exact hW' j h1 h2
    · rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb296, bb298, run_bind, run_pure,
        sle_ofNat32 (c + 1) α (by omega) (by omega), show c + 1 ≤ α by omega, decide_true,
        ↓reduceIte, toInt_signExtend_ofNat32 (c + 1) (by omega), gepW_St (c + 1) (by omega),
        loadW_St (c + 1) (by omega) _ eW, run_ashr_eight32 w[c + 1]! _ hwc,
        run_sdiv_two32 (w[c + 1]! / 256) _ (by omega),
        run_add_one_left32 (w[c + 1]! / 256 / 2) _ (by omega), run_shl_eight32,
        storeW_St (c + 1) (by omega), toNat_ofNat32 ((1 + w[c + 1]! / 256 / 2) * 2 ^ 8)
        (by omega), run_add_one32 (c + 1) _ (by omega)]
      exact hrun fuel

/-- **One trip** (`huffman.c:85-121`), from `bb40` to `bb292`: the Oracle's `pass`. The weights
of the leaves agree with the Oracle's before and after; the `len` bytes hold the trip's
lengths. -/
theorem trip_run (lo : Nat) (H W P : Nat → Option Nat) (LBs : Array Byte) (α mx : Nat)
    (w len : Array Nat) (h2 : 2 ≤ α) (h258 : α ≤ 258) (hmx : mx < 2 ^ 31)
    (hlb : lb < m.size) (hol : ol.live = true) (how : ol.writable = true)
    (hlo : lo + α ≤ LBs.size) (hinv : Inv α (w, len)) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31)
    (hmu : mu α (w, len) + α ≤ 2 ^ 23) (hW : ∀ j, 1 ≤ j → j ≤ α → W j = some w[j]!) :
    ∃ k ≤ 1500000, ∃ H' W' P' : Nat → Option Nat,
      (∀ j, 1 ≤ j → j ≤ α → W' j = some (pass w α mx len).1[j]!) ∧
      (∀ j : Nat, (pass w α mx len).1[j]! < 2 ^ 31) ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (.bb40 (.mem lb (lo : Int)) (BitVec.ofNat 32 α)
          (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
          (St m lb ol LBs H W P) =
        (Step.run (step E) fuel (.bb292 (.mem lb (lo : Int)) (BitVec.ofNat 32 α)
          (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0)
          (flag8 (pass w α mx len).2.2))).run
          (St m lb ol (putLens LBs lo (pass w α mx len).2.1 α) H' W' P') := by
  obtain ⟨hws, hls, -⟩ := hinv
  simp only at hws hls
  have hwz0 : (w.set! 0 0)[0]! = 0 := by rw [getElem!_set!, ite_of_true ⟨rfl, by omega⟩]
  have hwzlt : ∀ j : Nat, (w.set! 0 0)[j]! < 2 ^ 31 := by
    intro j
    rw [getElem!_set!]
    split
    · omega
    · exact hwlt j
  have hwzs : (w.set! 0 0).size = 2 * α + 2 := by rw [Array.size_set!]; exact hws
  have hW0 : ∀ j, j ≤ α → upd W 0 0 j = some (w.set! 0 0)[j]! := by
    intro j hj
    unfold upd
    rw [getElem!_set!]
    by_cases e : j = 0
    · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
    · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hW j (by omega) hj]
  -- the heap, `huffman.c:85-93`
  have hrep0 : (Array.replicate (α + 2) 0)[0]! = 0 := by
    rw [getElem!_replicate]
    split <;> rfl
  have hrepS : Small (Array.replicate (α + 2) 0) 0 α := by
    intro j _
    rw [getElem!_replicate]
    split <;> simp
  obtain ⟨k1, hk1, H1, P1, hH1, hP1, -, hrun1⟩ := build_loop (E := E) (m := m) (lb := lb)
    (ol := ol) (LB := LBs) (.mem lb (lo : Int)) (BitVec.ofNat 32 mx) (upd W 0 0) (w.set! 0 0) α
    h258 hW0 hwzlt hwz0 α 0 (upd H 0 0) (upd P 0 4294967294) (Array.replicate (α + 2) 0)
    (by omega) (by simp) hrep0 hrepS
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      rw [upd_same, hrep0])
  rw [Nat.zero_add, ← heapBuild_eq] at hH1
  obtain ⟨hb1, hbs, hb0, hbord, hbcnt⟩ := heapBuild_spec (w.set! 0 0) α hwz0
  have hminv := MInv_init α (w.set! 0 0) (by omega) hwzs hwz0 _ hbs hb0 hbord hbcnt
  have hrep : Array.replicate (α * 2 + 2) 0 = Array.replicate (2 * α + 2) (0 : Nat) := by
    rw [Nat.mul_comm]
  have hpass : pass w α mx len =
      ((mergeLoop (w.set! 0 0) α α (heapBuild (w.set! 0 0) α).2
        (Array.replicate (α * 2 + 2) 0)).1,
       (lengthsLoop (mergeLoop (w.set! 0 0) α α (heapBuild (w.set! 0 0) α).2
        (Array.replicate (α * 2 + 2) 0)).2.2.2.2 α mx len).1,
       (lengthsLoop (mergeLoop (w.set! 0 0) α α (heapBuild (w.set! 0 0) α).2
        (Array.replicate (α * 2 + 2) 0)).2.2.2.2 α mx len).2) := by
    unfold pass
    simp only
    rw [hb1]
  generalize hHB : heapBuild (w.set! 0 0) α = hb at hH1 hbs hb0 hbord hbcnt hminv hpass
  -- the merge loop, `huffman.c:100-110`
  have hmi : MI α (mu α (w, len)) (w.set! 0 0)
      ((w.set! 0 0), α, α, hb.2, Array.replicate (α * 2 + 2) 0) := by
    refine ⟨?_, hwzlt, ?_, hmu, h258⟩
    · simp only
      rw [hrep]
      exact hminv
    · exact rootSum_init α w len
  have hrel0 : Rel H1 (upd W 0 0) P1
      ((w.set! 0 0), α, α, hb.2, Array.replicate (α * 2 + 2) 0) := by
    refine ⟨fun j hj => hH1 j hj, fun j hj => hW0 j hj, fun j hj1 hj => ?_⟩
    simp only at hj ⊢
    rw [hP1 j (by omega) hj, getElem!_replicate]
    split <;> rfl
  obtain ⟨k2, hk2, H2, W2, P2, hrel2, hrun2⟩ := merge_loop (E := E) (m := m) (lb := lb)
    (ol := ol) (LB := LBs) (.mem lb (lo : Int)) (BitVec.ofNat 32 α) (BitVec.ofNat 32 mx) (α - 1)
    _ H1 (upd W 0 0) P1 (by simp only; omega) hmi hrel0
  have hml := mi_loop _ hmi
  simp only at hrun2
  rw [← mergeLoop_eq] at hrun2 hrel2 hml
  generalize hML : mergeLoop (w.set! 0 0) α α hb.2 (Array.replicate (α * 2 + 2) 0) = ml
    at hrun2 hrel2 hml hpass
  obtain ⟨hmi', hn1⟩ := hml
  have hcount := hmi'.inv.count
  have hpos := hmi'.inv.hpos
  have hvalid := hmi'.inv.valid
  -- the lengths, `huffman.c:115-121`
  obtain ⟨k3, hk3, hrun3⟩ := lengths_loop (E := E) (m := m) (lb := lb) (ol := ol) lo H2 W2 P2 mx
    α ml.2.1 ml.2.2.2.2 LBs h258 (by omega) (by omega) hmx hlb hol how hlo hrel2.p
    (fun x hx => by have := hvalid x hx; omega) α 0 len false (by omega) hls
  simp only [Nat.zero_add, putLens_zero] at hrun3
  rw [← lengthsLoop_eq] at hrun3
  refine ⟨1 + k1 + 2 + k2 + 2 + k3, by omega, H2, W2, P2, ?_, ?_, fun fuel => ?_⟩
  · intro j hj1 hj
    rw [hpass]
    exact hrel2.w j (by omega)
  · intro j
    rw [hpass]
    exact hmi'.wlt j
  · rw [show fuel + (1 + k1 + 2 + k2 + 2 + k3) = fuel + k3 + 2 + k2 + 2 + k1 + 1 by omega,
      blk40, hrun1, blk80 _ _ _ _ _ α (by omega), hrun2, blk265 _ _ _ _ _ _ ml.2.1 (by omega),
      hrun3, hpass]

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
