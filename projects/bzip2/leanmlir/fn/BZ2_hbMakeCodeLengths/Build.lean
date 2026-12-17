import BZ2_hbMakeCodeLengths.Init

/-!
# `BZ2_hbMakeCodeLengths`: the heap of leaves (`huffman.c:86-98`, nodes 5 to 11, 15)

`for (i = 1; i <= alphaSize; i++) { parent[i] = -1; nHeap++; heap[nHeap] = i; UPHEAP(nHeap); }`
builds the Oracle's heap (`Bzip2.Proofs.Huffman.Pass.heapBuild`, as the fold
`Merge.heapBuild_eq`); `UPHEAP` (`huffman.c:33-42`, nodes 8 and 9) is the loop of
`Heap.Up.upHeap_eq`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Loops Bzip2.Proofs.Huffman.Pass
  Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up
open private upHeap from Bzip2.Oracle.Compress.Huffman

variable {X : Env}

/-- The C's `heap` words `0 .. M` are the Oracle's. -/
def Agree (H : Nat → Int) (hh : Array Nat) (M : Nat) : Prop :=
  ∀ j : Nat, j ≤ M → H j = (hh[j]! : Int)

theorem Agree.set {H : Nat → Int} {hh : Array Nat} {M : Nat} (h : Agree H hh M) {k : Nat}
    (hk : k < hh.size) (x : Nat) : Agree (Function.update H k x) (hh.set! k x) M := by
  intro j hj
  rw [Function.update_apply, getElem!_set!]
  by_cases e : j = k
  · subst e; rw [ite_eq_left rfl, ite_of_true ⟨rfl, hk⟩]
  · rw [ite_eq_right e, ite_of_false (fun h' => e h'.1.symm)]; exact h j hj

theorem Agree.mono {H : Nat → Int} {hh : Array Nat} {M M' : Nat} (h : Agree H hh M)
    (hM : M' ≤ M) : Agree H hh M' := fun j hj => h j (by omega)

/-- Entries `0 .. M` of the Oracle's heap are below 516 (node numbers). -/
def Small (hh : Array Nat) (M : Nat) : Prop := ∀ j : Nat, j ≤ M → hh[j]! < 516

theorem Small.set {hh : Array Nat} {M : Nat} (h : Small hh M) (k x : Nat) (hx : x < 516) :
    Small (hh.set! k x) M := by
  intro j hj
  rw [getElem!_set!]
  split
  · exact hx
  · exact h j hj

theorem Small.mono {hh : Array Nat} {M M' : Nat} (h : Small hh M) (hM : M' ≤ M) : Small hh M' :=
  fun j hj => h j (by omega)

theorem R32.of_w {w : Array Nat} (hwb : ∀ j : Nat, w[j]! < 2 ^ 31) (j : Nat) : R32 (wf w j) :=
  R32.of_nat (hwb j)

/-- `UPHEAP`'s loop (nodes 8 and 9), from `zz` with the node `tmp`: the C reaches node 10 with
`zz` where the Oracle's loop `upBody` stops, and the same heap. -/
theorem up1_loop (a M tmp : Nat) (w : Array Nat) (hw0 : w[0]! = 0) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (htmp : tmp < 516) (hM : M < 260) :
    ∀ (zz : Nat) (hh : Array Nat) (st : St) (s : GlobalState) (H P : Nat → Int),
      1 ≤ zz → zz ≤ M → M < hh.size → hh[0]! = 0 → Small hh M →
      Mem3 s a H (wf w) P → Agree H hh M →
      st 8 = v32 zz → st 26 = v32 tmp → st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr) →
      st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr) →
      ∃ s' H', Steps X 8 st s 10 (Function.update st 8
          (v32 (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).2)) s' ∧
        Mem3 s' a H' (wf w) P ∧
        Agree H' (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).1 M ∧
        Same s s' a ∧ 1 ≤ (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).2 ∧
        (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).2 ≤ M ∧
        (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).1.size = hh.size ∧
        (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).1[0]! = 0 ∧
        Small (forIn Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)).1 M := by
  intro zz
  induction zz using Nat.strong_induction_on with
  | _ zz ih =>
  intro hh st s H P hz1 hzM hMs hh0 hsm m hag h8 h26 h22 h23
  rw [forIn_loop_unfold]
  have hzh : H (zz / 2) = (hh[zz / 2]! : Int) := hag _ (by omega)
  have e8 := step8 (env X) st s a tmp zz hh[zz / 2]! m htmp (by omega) (by omega) hzh
    (hsm _ (by omega)) (R32.of_w hwb _) (R32.of_w hwb _) h26 h8 h22 h23
  simp only [wf, Nat.cast_lt] at e8
  by_cases hc : w[tmp]! < w[hh[zz / 2]!]!
  · have hz2 : 2 ≤ zz := by
      by_contra hz
      have : zz / 2 = 0 := by omega
      rw [this, hh0, hw0] at hc
      omega
    rw [ite_eq_left hc] at e8
    obtain ⟨s1, e9, m1, hs1⟩ := step9 (env X) st s a zz m (by omega) h8 h23
    have hag1 : Agree (Function.update H zz (H (zz / 2))) (hh.set! zz hh[zz / 2]!) M := by
      rw [hzh]; exact hag.set (by omega) _
    have hb : upBody w tmp (hh, zz) = ForInStep.yield (hh.set! zz hh[zz / 2]!, zz / 2) := by
      unfold upBody; rw [ite_eq_left hc]; rfl
    simp only [hb]
    obtain ⟨s2, H2, hR, m2, hag2, hs2, r1, r2, r3, r4, r5⟩ := ih (zz / 2) (by omega)
      (hh.set! zz hh[zz / 2]!) (Function.update st 8 (v32 (zz / 2 : Nat))) s1 _ P
      (by omega) (by omega) (by simpa using hMs)
      (by rw [getElem!_set!, ite_of_false (by omega)]; exact hh0)
      (hsm.set _ _ (hsm _ (by omega))) m1 hag1 (by simp)
      (by rw [Function.update_of_ne (by omega)]; exact h26)
      (by rw [Function.update_of_ne (by omega)]; exact h22)
      (by rw [Function.update_of_ne (by omega)]; exact h23)
    rw [Function.update_idem] at hR
    refine ⟨s2, H2, (Steps.of_step e8).trans ((Steps.of_step e9).trans hR), m2, hag2,
      hs1.trans hs2, r1, r2, by rw [r3]; simp, r4, r5⟩
  · rw [ite_eq_right hc] at e8
    have hb : upBody w tmp (hh, zz) = ForInStep.done (hh, zz) := by
      unfold upBody; rw [ite_eq_right hc]; rfl
    simp only [hb]
    refine ⟨s, H, ?_, m, hag, Same.refl _ _, hz1, hzM, by simp, hh0, hsm⟩
    have : Function.update st 8 (v32 (zz : Nat)) = st := by
      rw [← h8]; exact Function.update_eq_self _ _
    rw [this]
    exact Steps.of_step e8

theorem Agree.push {H : Nat → Int} {hh : Array Nat} {k : Nat} (h : Agree H hh k)
    (hk : k + 1 < hh.size) (x : Nat) :
    Agree (Function.update H (k + 1) (x : Int)) (hh.set! (k + 1) x) (k + 1) := by
  intro j hj
  rw [Function.update_apply, getElem!_set!]
  by_cases e : j = k + 1
  · subst e; rw [ite_eq_left rfl, ite_of_true ⟨rfl, hk⟩]
  · rw [ite_eq_right e, ite_of_false (fun h' => e h'.1.symm)]; exact h j (by omega)

/-- The entries `0 .. k` of the heap after `k` leaves are at most `k`. -/
theorem fold_small (w : Array Nat) (al k : Nat) (hw0 : w[0]! = 0) (hk : k ≤ al) :
    ∀ j : Nat, j ≤ k →
      ((List.range' 1 k).foldl (heapStep w) (0, Array.replicate (al + 2) 0)).2[j]! ≤ k := by
  obtain ⟨-, -, h0, -, hc⟩ := heapFold_spec w al hw0 k hk
  intro j hj
  by_cases j0 : j = 0
  · subst j0; rw [h0]; omega
  · have hp : 0 < cnt ((List.range' 1 k).foldl (heapStep w) (0, Array.replicate (al + 2) 0)).2 k
        ((List.range' 1 k).foldl (heapStep w) (0, Array.replicate (al + 2) 0)).2[j]! :=
      (cnt_pos_iff _ _ _).mpr ⟨j, by omega, hj, rfl⟩
    rw [hc] at hp
    split at hp
    · omega
    · omega

/-- The heap of leaves (nodes 6 to 10): after `k ≤ alphaSize` leaves the C is back at node 6
with `i = k + 1` and `nHeap = k`, and its heap is the Oracle's after `k` steps of the fold
`heapBuild_eq`; `parent[1..k]` are -1. -/
theorem build_loop (al a : Nat) (ln fr : Pointer) (mx : Nat) (w : Array Nat)
    (hal : al ≤ 258) (hw0 : w[0]! = 0) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (st0 : St) (s0 : GlobalState) (hX : Fix st0 a ln fr al mx) (h6 : st0 6 = v32 1)
    (h7 : st0 7 = v32 0) {H0 P0 : Nat → Int} (m0 : Mem3 s0 a H0 (wf w) P0) (hH0 : H0 0 = 0) :
    ∀ k ≤ al, ∃ st s H P, Steps X 6 st0 s0 6 st s ∧ Fix st a ln fr al mx ∧
      st 6 = v32 (k + 1 : Nat) ∧ st 7 = v32 k ∧ Mem3 s a H (wf w) P ∧
      Agree H ((List.range' 1 k).foldl (heapStep w) (0, Array.replicate (al + 2) 0)).2 k ∧
      (∀ j, 1 ≤ j → j ≤ k → P j = -1) ∧ Same s0 s a := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨st0, s0, H0, P0, Steps.refl _ _ _, hX, by simpa using h6, h7, m0, ?_,
      fun j h1 h2 => absurd h2 (by omega), Same.refl _ _⟩
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [hH0]
  | succ k ih =>
    intro hk
    obtain ⟨st, s, H, P, hR, hX', h6', h7', m, hag, hP, hs⟩ := ih (by omega)
    obtain ⟨hb1, hbs, hb0, -, -⟩ := heapFold_spec w al hw0 k (by omega)
    have hfs := fold_small w al k hw0 (by omega)
    set b := (List.range' 1 k).foldl (heapStep w) (0, Array.replicate (al + 2) 0) with hbdef
    have e6 := step6 (env X) st s al (k + 1) (by omega) (by omega) hX'.s2 h6'
    rw [ite_eq_left (by omega)] at e6
    obtain ⟨s1, e7, m1, hs1⟩ := step7 (env X) st s a (k + 1) k m (by omega) (by omega) h6' h7'
      hX'.s23 hX'.s24
    set st1 := Function.update (Function.update (Function.update st 8 (v32 (k + 1 : Nat))) 25
      (v32 (k + 1 : Nat))) 26 (v32 ((k + 1 : Nat) : Int)) with hst1
    have hag1 := hag.push (by omega) (k + 1)
    have hsm1 : Small (b.2.set! (k + 1) (k + 1)) (k + 1) := by
      intro j hj
      rw [getElem!_set!]
      split
      · omega
      · by_cases hjk : j ≤ k
        · have := hfs j hjk; omega
        · rename_i hne
          have : j = k + 1 := by omega
          subst this
          rw [getElem!_neg]
          · omega
          · omega
    obtain ⟨s2, H2, hR2, m2, hag2, hs2, r1, r2, r3, r4, r5⟩ := up1_loop (X := X) a (k + 1)
      (k + 1) w hw0 hwb (by omega) (by omega) (k + 1) (b.2.set! (k + 1) (k + 1)) st1 s1 _ _
      (by omega) le_rfl (by simp; omega)
      (by rw [getElem!_set!, ite_of_false (by omega)]; exact hb0) hsm1 m1 hag1
      (by simp [hst1]) (by simp [hst1]) (by simp [hst1, hX'.s22]) (by simp [hst1, hX'.s23])
    set r := forIn Lean.Loop.mk (b.2.set! (k + 1) (k + 1), k + 1)
      (fun _ b => upBody w (k + 1) b) with hr
    obtain ⟨s3, e10, m3, hs3⟩ := step10 (env X) (Function.update st1 8 (v32 r.2)) s2 a r.2
      (k + 1) ((k + 1 : Nat) : Int) m2 (by omega) (by omega) (by simp)
      (by simp [hst1]) (by simp [hst1, h6']) (by simp [hst1, hX'.s23])
    refine ⟨_, s3, _, _, hR.trans ((Steps.of_step e6).trans ((Steps.of_step e7).trans
      (hR2.trans (Steps.of_step e10)))), ?_, by simp, by simp [hst1], m3, ?_, ?_,
      hs.trans (hs1.trans (hs2.trans hs3))⟩
    · exact ((((hX'.upd (by omega) _).upd (by omega) _).upd (by omega) _).upd (by omega) _).upd
        (by omega) _ |>.upd (by omega) _
    · -- the heap: `heapStep` is the push and `UPHEAP`
      rw [foldl_range'_succ]
      have hstep : heapStep w b (1 + k) = (k + 1, r.1.set! r.2 (k + 1)) := by
        unfold heapStep
        rw [hb1, upHeap_eq]
        have hk1 : (b.2.set! (k + 1) (1 + k))[k + 1]! = k + 1 := by
          rw [getElem!_set!, ite_of_true ⟨rfl, by omega⟩]; omega
        rw [hk1, show 1 + k = k + 1 by omega]
      rw [hstep]
      exact hag2.set (by rw [r3]; simp; omega) (k + 1)
    · intro j h1 h2
      by_cases hj : j = k + 1
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact hP j h1 (by omega)

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
