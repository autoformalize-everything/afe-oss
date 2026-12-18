import fn.BZ2_hbMakeCodeLengths.MergeStep

/-!
# `BZ2_hbMakeCodeLengths`: building the heap, and the merge loop

`bb40` (the sentinels, `huffman.c:85-87`), the loop that puts the leaves on the heap
(`bb44`/`bb46`, the `UPHEAP` and `bb75`; `huffman.c:89-93`) against the Oracle's fold of
`Merge.heapStep`, the check `nHeap < BZ_MAX_ALPHA_SIZE + 2` (`bb80`/`bb83`, `huffman.c:98`), and
the whole merge loop (`bb84` to `bb265`, `huffman.c:100-110`) against the Oracle's loop of
`Merge.mergeBody`, one `merge_step` per pass.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (getElem!_set! ite_of_true ite_of_false)
open Bzip2.Proofs.Huffman.Merge (MState mergeStep mergeBody heapStep mergeStep_nHeap)
open private upHeap from Bzip2.Oracle.Compress.Huffman

theorem toNat_zero32 : (0 : BitVec 32).toNat = 0 := rfl

theorem toNat_minus_two32 : (BitVec.ofInt 32 (-2)).toNat = 4294967294 := by
  rw [minus_two32]; rfl

theorem slt_260 (a : Nat) (h : a < 260) :
    BitVec.slt (BitVec.ofNat 32 a) (260 : BitVec 32) = true := by
  rw [show (260 : BitVec 32) = BitVec.ofNat 32 260 from rfl, slt_ofNat32 a 260 (by omega)
    (by omega)]
  simp [h]

theorem slt_516 (a : Nat) (h : a < 516) :
    BitVec.slt (BitVec.ofNat 32 a) (516 : BitVec 32) = true := by
  rw [show (516 : BitVec 32) = BitVec.ofNat 32 516 from rfl, slt_ofNat32 a 516 (by omega)
    (by omega)]
  simp [h]

theorem run_gep_arr_nil {M : Mem} {b n : Nat} {f : Nat → Option Nat} (h : M[b]? = some (arr n f)) :
    (gep (.mem b 0) []).run M = .ok (.mem b 0, M) := by
  rw [run_gep h rfl (by simp [inbounds])]
  simp

theorem run_store_arr0 {M : Mem} {b n : Nat} {f : Nat → Option Nat} (h : M[b]? = some (arr n f))
    (hn : 0 < n) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem b 0) 16).run M =
      .ok ((), M.set! b (arr n (upd f 0 v.toNat))) := by
  rw [run_store h rfl rfl (by omega) (by rw [arr_size]; omega) (by omega)]
  have e : (0 : Int).toNat = 4 * 0 := by omega
  rw [e]
  unfold arr
  simp only
  rw [store32_encW _ _ _ (by simpa using hn), ofFn_set! n f 0 _]

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

/-- `bb40` (`huffman.c:85-87`): `heap[0] = 0; weight[0] = 0; parent[0] = -2`. -/
theorem blk40 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb40 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb44 (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB (upd H 0 0) (upd W 0 0) (upd P 0 4294967294)) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb40, run_bind, run_pure, run_gep_arr_nil St_H,
    run_store_arr0 St_H (by omega), St_setH, run_gep_arr_nil St_W, run_store_arr0 St_W (by omega),
    St_setW, run_gep_arr_nil St_P, run_store_arr0 St_P (by omega), St_setP, toNat_zero32,
    toNat_minus_two32]
  rfl

/-- `bb44` and `bb46` (`huffman.c:89-92`): the next leaf `c + 1` gets parent `-1` and goes at
the end of the heap. -/
theorem blk46 (a : Ptr) (a16 : BitVec 32) (H W P : Nat → Option Nat) (c α : Nat) (hc : c + 1 ≤ α)
    (hα : α < 259) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb44 (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c) a
        (BitVec.ofNat 32 α) a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb55 (BitVec.ofNat 32 (c + 1)) a (BitVec.ofNat 32 α) a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 (c + 1))
        (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 (c + 1)))).run
        (St m lb ol LB (upd H (c + 1) (c + 1)) W (upd P (c + 1) 4294967295)) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb44, bb46, run_bind, run_pure,
    sle_ofNat32 (c + 1) α (by omega) (by omega), hc, decide_true, ↓reduceIte,
    toInt_signExtend_ofNat32 (c + 1) (by omega), gepP_St (c + 1) (by omega),
    storeP_St (c + 1) (by omega), toNat_minus_one32, run_add_one32 c _ (by omega),
    gepH_St (c + 1) (by omega), storeH_St (c + 1) (by omega), toNat_ofNat32 (c + 1) (by omega),
    loadH_St (c + 1) (by omega) (c + 1) (upd_same H (c + 1) (c + 1))]

/-- `bb75` (`huffman.c:41`, `huffman.c:89`): the `UPHEAP`'s last write, and the next leaf. -/
theorem blk75 (a : Ptr) (a15 a16 : BitVec 32) (H W P : Nat → Option Nat) (c zz : Nat)
    (hc : c + 1 + 1 < 2 ^ 31) (hz : zz < 260) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb75 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
        (.mem (m.size + 2) 0) (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 (c + 1))
        (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 zz))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb44 (BitVec.ofNat 32 (c + 1 + 1)) (BitVec.ofNat 32 (c + 1)) a
        a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB (upd H zz (c + 1)) W P) := by
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb75, run_bind, run_pure,
    toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
    toNat_ofNat32 (c + 1) (by omega), run_add_one32 (c + 1) _ (by omega)]

/-- The loop that builds the heap (`huffman.c:89-93`), from leaf `c + 1` to its exit `bb80`:
the Oracle's fold of `heapStep` over the leaves left. -/
theorem build_loop (a : Ptr) (a16 : BitVec 32) (W : Nat → Option Nat) (wz : Array Nat) (α : Nat)
    (hα : α ≤ 258) (hW : ∀ j, j ≤ α → W j = some wz[j]!) (hwlt : ∀ j : Nat, wz[j]! < 2 ^ 31)
    (hw0 : wz[0]! = 0) :
    ∀ r c (H P : Nat → Option Nat) (hh : Array Nat), c + r = α → hh.size = α + 2 → hh[0]! = 0 →
      Small hh c α → (∀ j, j ≤ c → H j = some hh[j]!) →
      ∃ k ≤ 521 * r + 1, ∃ H' P' : Nat → Option Nat,
        (∀ j, j ≤ α → H' j = some ((List.range' (c + 1) r).foldl (heapStep wz) (c, hh)).2[j]!) ∧
        (∀ j, c < j → j ≤ α → P' j = some 4294967295) ∧ (∀ j, j ≤ c → P' j = P j) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb44 (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 c)
          a (BitVec.ofNat 32 α) a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb80 a (BitVec.ofNat 32 α) a16 (.mem m.size 0)
          (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 α))).run
          (St m lb ol LB H' W P') := by
  intro r
  induction r with
  | zero =>
    intro c H P hh hc hhs hh0 hs hH
    refine ⟨1, by omega, H, P, ?_, fun j h1 h2 => by omega, fun j _ => rfl, fun fuel => ?_⟩
    · intro j hj
      simp only [List.range'_zero, List.foldl_nil]
      exact hH j (by omega)
    · have hc' : ¬ c + 1 ≤ α := by omega
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb44, sle_ofNat32 (c + 1) α (by omega) (by omega), hc',
        decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
      rw [show c = α by omega]
  | succ r ih =>
    intro c H P hh hc hhs hh0 hs hH
    have hs1 : Small (hh.set! (c + 1) (c + 1)) (c + 1) α := by
      intro j hj
      rw [getElem!_set!]
      split
      · omega
      · rename_i hne
        have : j ≤ c := by
          by_contra hcon
          exact hne ⟨by omega, by omega⟩
        exact hs j this
    have hh0' : (hh.set! (c + 1) (c + 1))[0]! = 0 := by
      rw [getElem!_set!, ite_of_false (by omega)]
      exact hh0
    obtain ⟨k1, hk1, H1, hH1, hrun1⟩ := up_loop (E := E) (m := m) (lb := lb) (ol := ol)
      (LB := LB) a (BitVec.ofNat 32 α) a16 (BitVec.ofNat 32 (c + 1)) (BitVec.ofNat 32 (c + 1)) W
      (upd P (c + 1) 4294967295) wz (c + 1) (c + 1) α (by omega) (by omega) (by omega) hW hwlt hw0
      (c + 1) (upd H (c + 1) (c + 1)) (hh.set! (c + 1) (c + 1)) (by omega) le_rfl
      (by rw [Array.size_set!]; omega) hh0' hs1 (agree_push (c + 1) hH (by omega))
    have hU := ures_inv wz (c + 1) (c + 1) α hw0 (c + 1) (hh.set! (c + 1) (c + 1)) (by omega)
      le_rfl (by rw [Array.size_set!]; omega) hh0' hs1
    have hstep : heapStep wz (c, hh) (c + 1) =
        (c + 1, (ures wz (c + 1) (hh.set! (c + 1) (c + 1)) (c + 1)).1.set!
          (ures wz (c + 1) (hh.set! (c + 1) (c + 1)) (c + 1)).2 (c + 1)) := by
      unfold heapStep
      simp only
      rw [upHeap_ures hh wz (c + 1) (c + 1) (by omega)]
    generalize hu : ures wz (c + 1) (hh.set! (c + 1) (c + 1)) (c + 1) = U at hH1 hrun1 hU hstep
    obtain ⟨hu1, hu2, hus, hu0, husm⟩ := hU
    rw [Array.size_set!] at hus
    obtain ⟨k2, hk2, H2, P2, hH2, hP2a, hP2b, hrun2⟩ := ih (c + 1) (upd H1 U.2 (c + 1))
      (upd P (c + 1) 4294967295) (U.1.set! U.2 (c + 1)) (by omega)
      (by rw [Array.size_set!]; omega)
      (by rw [getElem!_set!, ite_of_false (by omega)]; exact hu0)
      (husm.set _ _ (by omega)) (agree_set (c + 1) hH1 (by omega))
    refine ⟨2 + k1 + 1 + k2, by omega, H2, P2, ?_, ?_, ?_, fun fuel => ?_⟩
    · intro j hj
      rw [List.range'_succ, List.foldl_cons, hstep]
      exact hH2 j hj
    · intro j h1 h2
      by_cases e : j = c + 1
      · rw [hP2b j (by omega), e, upd_same]
      · exact hP2a j (by omega) h2
    · intro j hj
      rw [hP2b j (by omega)]
      unfold upd
      rw [ite_neg (by omega)]
    · rw [show fuel + (2 + k1 + 1 + k2) = fuel + k2 + 1 + k1 + 2 by omega,
        blk46 a a16 H W P c α (by omega) (by omega), hrun1,
        blk75 a _ a16 H1 W _ c U.2 (by omega) (by omega), hrun2]

/-- `bb80` and `bb83` (`huffman.c:98`): `nHeap < BZ_MAX_ALPHA_SIZE + 2` holds, the `AssertH` is
not reached. -/
theorem blk80 (a : Ptr) (a16 : BitVec 32) (H W P : Nat → Option Nat) (α : Nat) (hα : α < 260)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb80 a (BitVec.ofNat 32 α) a16 (.mem m.size 0)
        (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) (BitVec.ofNat 32 α))).run
        (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb84 (BitVec.ofNat 32 α) (BitVec.ofNat 32 α) a (BitVec.ofNat 32 α)
        a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
        (St m lb ol LB H W P) := by
  rw [show fuel + 2 = fuel + 1 + 1 by omega]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb80, bb83, run_pure, slt_260 α hα, ↓reduceIte]

/-- **The merge loop** (`huffman.c:100-110`), from its head `bb84` to its exit `bb265`: the
Oracle's loop of `mergeBody`, at most `r + 1` roots. -/
theorem merge_loop (a : Ptr) (a15 a16 : BitVec 32) {α T : Nat} {w0 : Array Nat} :
    ∀ r (b : MState) (H W P : Nat → Option Nat), b.2.2.1 ≤ r + 1 → MI α T w0 b → Rel H W P b →
      ∃ k ≤ 4000 * r + 1, ∃ H' W' P' : Nat → Option Nat,
        Rel H' W' P' (forIn (m := Id) Lean.Loop.mk b mergeBody) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb84 (BitVec.ofNat 32 b.2.2.1)
          (BitVec.ofNat 32 b.2.1) a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb265 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0)
          (BitVec.ofNat 32 (forIn (m := Id) Lean.Loop.mk b mergeBody).2.1))).run
          (St m lb ol LB H' W' P') := by
  intro r
  induction r with
  | zero =>
    intro b H W P hb hmi hrel
    have hn : ¬ 1 < b.2.2.1 := by omega
    have hnl : b.2.2.1 < 2 ^ 31 := by omega
    rw [mloop_done b hn]
    refine ⟨1, by omega, H, W, P, hrel, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb84, slt_one32 b.2.2.1 hnl, hn, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ r ih =>
    intro b H W P hb hmi hrel
    have hle := hmi.inv.hle
    have h258 := hmi.α258
    by_cases hn : 1 < b.2.2.1
    · obtain ⟨w, N, n, hh, p⟩ := b
      simp only at hn hb hle
      obtain ⟨k1, hk1, H1, W1, P1, hrel1, hrun1⟩ :=
        merge_step (E := E) (m := m) (lb := lb) (ol := ol) (LB := LB) a a15 a16 H W P w N n hh p
          hmi hn hrel
      have hmi' := mi_step hmi hn
      obtain ⟨k2, hk2, H2, W2, P2, hrel2, hrun2⟩ := ih (mergeStep w N n hh p) H1 W1 P1
        (by rw [mergeStep_nHeap]; omega) hmi' hrel1
      rw [mloop_yield _ hn]
      refine ⟨k1 + k2, by omega, H2, W2, P2, hrel2, fun fuel => ?_⟩
      rw [show fuel + (k1 + k2) = fuel + k2 + k1 by omega, hrun1 (fuel + k2), hrun2 fuel]
    · have hnl : b.2.2.1 < 2 ^ 31 := by omega
      rw [mloop_done b hn]
      refine ⟨1, by omega, H, W, P, hrel, fun fuel => ?_⟩
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb84, slt_one32 b.2.2.1 hnl, hn, decide_false,
        Bool.false_eq_true, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
