import BZ2_hbMakeCodeLengths.Lengths
import Bzip2.Proofs.Huffman.Tree

/-!
# `BZ2_hbMakeCodeLengths`: one trip of the outer loop (`huffman.c:84-123`, `142-146`)

`trip` runs the C from the head of `while (True)` (node 5) to the test of `tooLong` (node 45):
the heap build (nodes 5 to 15), the merge loop (`merge_loop`) and the lengths loop
(`lengths_loop`), standing for the Oracle's `Pass.pass`. `flatten_loop` is the scaling of the
leaf weights (nodes 46 and 47), the Oracle's `Pass.flatten` (`Outer.flatten_eq`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Chain
  Bzip2.Proofs.Huffman.Walk Bzip2.Proofs.Huffman.Outer Bzip2.Proofs.Huffman.Heap.Defs

variable {X : Env}

/-- The C's weight word after the scaling of leaf `i`: what `flattenStep` writes. -/
theorem wf_flattenStep (v : Array Nat) (i : Nat) (hi : i < v.size) :
    wf (flattenStep v i) =
      Function.update (wf v) i (((1 + v[i]! / 256 / 2) * 256 : Nat) : Int) := by
  unfold flattenStep
  rw [wf_set hi]
  congr 2
  simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

/-- The scaling loop (nodes 46 and 47, `huffman.c:142-146`), after the first `k` leaves. -/
theorem flatten_loop (al a : Nat) (ln fr : Pointer) (mx : Nat) (w : Array Nat)
    (hal : al ≤ 258) (hws : w.size = 2 * al + 2) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (st0 : St) (s0 : GlobalState) {H P : Nat → Int} (hX : Fix st0 a ln fr al mx)
    (h21 : st0 21 = v32 1) (m0 : Mem3 s0 a H (wf w) P) :
    ∀ k ≤ al, ∃ st s, Steps X 46 st0 s0 46 st s ∧ Fix st a ln fr al mx ∧
      st 21 = v32 ((k + 1 : Nat) : Int) ∧
      Mem3 s a H (wf ((List.range' 1 k).foldl flattenStep w)) P ∧ Same s0 s a := by
  intro k
  induction k with
  | zero => intro _; exact ⟨st0, s0, Steps.refl _ _ _, hX, h21, m0, Same.refl _ _⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hS, hX1, h21', m1, hs⟩ := ih (by omega)
    obtain ⟨hsz, hget⟩ := flatten_fold w k
    set v := (List.range' 1 k).foldl flattenStep w with hv
    have e46 := step46 (env X) st s al (k + 1) (by omega) (by omega) hX1.s2 h21'
    rw [ite_of_true (by omega)] at e46
    have hvk : v[k + 1]! = w[k + 1]! := by
      rw [hget]; rw [ite_of_false (by omega)]
    obtain ⟨s', e47, m', hs'⟩ := step47 (env X) st s a (k + 1) w[k + 1]! m1 (by omega)
      (by unfold wf; rw [hvk]) (hwb _) h21' hX1.s22
    refine ⟨_, s', hS.trans ((Steps.of_step e46).trans (Steps.of_step e47)),
      hX1.upd (by omega) _, by simp, ?_, hs.trans hs'⟩
    rw [foldl_range'_succ, show 1 + k = k + 1 by omega, wf_flattenStep v (k + 1) (by omega),
      hvk]
    exact m'

/-- The flattened weights stay below `2 ^ 31`. -/
theorem flatten_lt (w : Array Nat) (al : Nat) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31) :
    ∀ j : Nat, (flatten w al)[j]! < 2 ^ 31 := by
  intro j
  rw [flatten_eq, (flatten_fold w al).2 j]
  split
  · have := hwb j
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · exact hwb j

theorem sum_Icc_shift (f : Nat → Nat) :
    ∀ n, ∑ x ∈ Finset.Icc 1 n, f x = ∑ i ∈ Finset.range n, f (i + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← sum_Icc_shift f n, Finset.sum_Icc_succ_top (by omega)]

/-- At the start of the merge, every leaf is a root: the counts add up to `mu`. -/
theorem rootSum_init (al : Nat) (w len : Array Nat) :
    RootSum al (mu al (w, len)) (w.set! 0 0) al (Array.replicate (al * 2 + 2) 0) := by
  unfold RootSum mu
  have hf : (Finset.Icc 1 al).filter (fun x => (Array.replicate (al * 2 + 2) 0)[x]! = 0) =
      Finset.Icc 1 al := by
    apply Finset.filter_true_of_mem
    intro x _
    rw [getElem!_replicate]
    split <;> rfl
  rw [hf, Nat.sub_self, Nat.add_zero, sum_Icc_shift]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_set!, ite_of_false (by omega), Nat.shiftRight_eq_div_pow]

/-- `MI` holds through the Oracle's merge loop, which ends with at most one root. -/
theorem mi_loop {α T : Nat} {w0 : Array Nat} (b : MState) (h : MI α T w0 b) :
    MI α T w0 (forIn (m := Id) Lean.Loop.mk b mergeBody) ∧
      (forIn (m := Id) Lean.Loop.mk b mergeBody).2.2.1 ≤ 1 := by
  refine forIn_loop_rel (fun s => MI α T w0 s) (fun _ r => MI α T w0 r ∧ r.2.2.1 ≤ 1)
    (fun s => s.2.2.1) mergeBody ?_ ?_ b h
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
    · rw [ite_of_false hgt] at hv
      cases hv
      exact ⟨hb, by omega⟩
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
      refine ⟨mi_step hb hgt, ?_, fun r hr => hr⟩
      rw [mergeStep_nHeap]
      omega
    · rw [ite_of_false hgt] at hv
      cases hv

/-- The parts of `pass`. -/
theorem pass_fst (w : Array Nat) (al mx : Nat) (len : Array Nat) :
    (pass w al mx len).1 = (mergeLoop (w.set! 0 0) al (heapBuild (w.set! 0 0) al).1
      (heapBuild (w.set! 0 0) al).2 (Array.replicate (al * 2 + 2) 0)).1 := rfl

theorem pass_snd (w : Array Nat) (al mx : Nat) (len : Array Nat) :
    (pass w al mx len).2 = lengthsLoop (mergeLoop (w.set! 0 0) al (heapBuild (w.set! 0 0) al).1
      (heapBuild (w.set! 0 0) al).2 (Array.replicate (al * 2 + 2) 0)).2.2.2.2 al mx len := rfl

set_option maxHeartbeats 1000000 in
/-- One trip of the outer loop (nodes 5 to 44, `huffman.c:84-121`): from node 5 the C reaches
the test of `tooLong` (node 45) standing for the Oracle's `pass`: its weights, its lengths in
`len[0..alphaSize)`, its flag in `tooLong`. -/
theorem trip (al a : Nat) (ln fr : Pointer) (mx : Nat) (s0 : GlobalState) (w len : Array Nat)
    (hal2 : 2 ≤ al) (hal : al ≤ 258) (hmx : mx < 2 ^ 31) (hln : ln.id.id < a)
    (h64 : ln.offset.toNat + al ≤ 2 ^ 64) (hlive : Live s0 ln al)
    (hinv : Inv al (w, len)) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31) (hmu : mu al (w, len) + al ≤ 2 ^ 23)
    (st : St) (s : GlobalState) {H P : Nat → Int} (hX : Fix st a ln fr al mx)
    (m : Mem3 s a H (wf w) P) (hlo : LenOut s0 s a ln al) :
    ∃ st' s' H' P', Steps X 5 st s 45 st' s' ∧ Fix st' a ln fr al mx ∧
      st' 17 = f8 (pass w al mx len).2.2 ∧ Mem3 s' a H' (wf (pass w al mx len).1) P' ∧
      LenOut s0 s' a ln al ∧ LenAt s' ln (pass w al mx len).2.1 al ∧
      (∀ j : Nat, (pass w al mx len).1[j]! < 2 ^ 31) := by
  obtain ⟨hws, hls, hleaf⟩ := hinv
  simp only at hws hls hleaf
  set w1 := w.set! 0 0 with hw1
  have hw1s : w1.size = 2 * al + 2 := by rw [hw1, Array.size_set!]; exact hws
  have hw10 : w1[0]! = 0 := by rw [hw1, getElem!_set!, ite_of_true ⟨rfl, by omega⟩]
  have hw1b : ∀ j : Nat, w1[j]! < 2 ^ 31 := by
    intro j
    rw [hw1, getElem!_set!]
    split
    · omega
    · exact hwb j
  -- node 5: `nNodes = alphaSize; nHeap = 0; heap[0] = 0; weight[0] = 0; parent[0] = -2`
  obtain ⟨s1, e5, m1, hs1⟩ := step5 (env X) st s a m hX.s23 hX.s22 hX.s24
  rw [show Function.update (wf w) 0 0 = wf w1 by rw [hw1, wf_set (by omega)]; rfl] at m1
  -- nodes 6 to 10: the heap build
  have hX1 : Fix (Function.update (Function.update st 6 (v32 1)) 7 (v32 0)) a ln fr al mx :=
    (hX.upd (by omega) _).upd (by omega) _
  obtain ⟨st2, s2, H2, P2, hS2, hX2, h62, h72, m2, hag2, hP2, hs2⟩ :=
    build_loop (X := X) al a ln fr mx w1 hal hw10 hw1b _ s1 hX1 (by simp) (by simp) m1 (by simp)
      al le_rfl
  have e6 := step6 (env X) st2 s2 al (al + 1) (by omega) (by omega) hX2.s2 h62
  rw [ite_of_false (by omega)] at e6
  have e11 := step11 (env X) st2 s2 al (by omega) h72
  have e15 := step15 (env X) st2 s2
  -- the merge loop
  obtain ⟨hbn, hbs, hb0, hbord, hbcnt⟩ := heapBuild_spec w1 al hw10
  rw [← heapBuild_eq] at hag2
  set hb := heapBuild w1 al with hhb
  set T := mu al (w, len) with hT
  have hmi : MI al T w1 (w1, al, al, hb.2, Array.replicate (al * 2 + 2) 0) := by
    refine ⟨?_, hw1b, rootSum_init al w len, hmu, hal⟩
    have := MInv_init al w1 (by omega) hw1s hw10 hb.2 hbs hb0 hbord hbcnt
    rw [Nat.mul_comm 2 al] at this
    exact this
  obtain ⟨st4, s4, H4, P4, hS4, hX4, h104, m4, hP4, hs4⟩ :=
    merge_loop (X := X) al a ln fr mx T w1 _ _ rfl hmi
      (Function.update (Function.update st2 9 (st2 7)) 10 (st2 2)) s2 H2 P2
      ((hX2.upd (by omega) _).upd (by omega) _) (by simp [h72]) (by simp [hX2.s2]) m2 hag2
      (fun j h1 h2 => by
        simp only at h2
        rw [hP2 j h1 h2, getElem!_replicate, ite_of_true (by omega)]; rfl)
  set r := forIn (m := Id) Lean.Loop.mk
    ((w1, al, al, hb.2, Array.replicate (al * 2 + 2) 0) : MState) mergeBody with hr
  have hml : mergeLoop w1 al hb.1 hb.2 (Array.replicate (al * 2 + 2) 0) = r := by
    rw [hbn, mergeLoop_eq]
  obtain ⟨hmir, hrn⟩ := mi_loop _ hmi
  rw [← hr] at hmir hrn
  have hrcount := hmir.inv.count
  have hrpos := hmir.inv.hpos
  have hrvalid := hmir.inv.valid
  -- node 40, then the lengths loop
  have e40 := step40 (env X) st4 s4
  have hlo4 : LenOut s0 s4 a ln al :=
    (((hlo.same hs1 hln).same hs2 hln).same (Same.refl _ _) hln).same hs4 hln
  obtain ⟨st6, s6, hS6, hX6, h186, h176, m6, hlo6, hat6⟩ :=
    lengths_loop (X := X) al a ln fr mx r.2.1 r.2.2.2.2 len hal hmx (by omega) (by omega) hln
      h64 hls hP4 (fun x hx => by have := hrvalid x hx; omega) s0 hlive
      (Function.update (Function.update st4 17 (f8 false)) 18 (v32 1)) s4
      ((hX4.upd (k := 17) (by omega) (f8 false)).upd (k := 18) (by omega) (v32 1)) m4 hlo4
      (by simp) (by simp) al le_rfl
  have e41 := step41 (env X) st6 s6 al (al + 1) (by omega) (by omega) hX6.s2 h186
  rw [ite_of_false (by omega), ite_of_false (by omega)] at e41
  rw [← lengthsLoop_eq] at h176 hat6
  refine ⟨_, s6, H4, P4, (Steps.of_step e5).trans (hS2.trans ((Steps.of_step e6).trans
    ((Steps.of_step e11).trans ((Steps.of_step e15).trans (hS4.trans ((Steps.of_step e40).trans
    (hS6.trans (Steps.of_step e41)))))))),
    (hX6.upd (k := 19) (by omega) (st6 19)).upd (k := 20) (by omega) (st6 20), ?_, ?_,
    hlo6, ?_, ?_⟩
  · simp only [Function.update_of_ne (show (17 : Nat) ≠ 20 by omega),
      Function.update_of_ne (show (17 : Nat) ≠ 19 by omega)]
    rw [h176, pass_snd, ← hw1, ← hhb, hml]
  · rw [pass_fst, ← hw1, ← hhb, hml]; exact m6
  · rw [pass_snd, ← hw1, ← hhb, hml]; exact hat6
  · rw [pass_fst, ← hw1, ← hhb, hml]; exact hmir.wlt

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
