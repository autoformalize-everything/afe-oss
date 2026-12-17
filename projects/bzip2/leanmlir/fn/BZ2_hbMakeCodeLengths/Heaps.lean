import BZ2_hbMakeCodeLengths.Build

/-!
# `BZ2_hbMakeCodeLengths`: the heap loops of the merge (`huffman.c:44-59`, `33-42`)

The merge loop's body has two `DOWNHEAP(1)`s (nodes 18 to 22 and 24 to 28) and one
`UPHEAP(nHeap)` (nodes 33 and 34). Each simulates the Oracle's loop: `Heap.Down.step` as in
`Heap.Down.downHeap_eq` (`dres`), and `Heap.Up.upBody` as in `Heap.Up.upHeap_eq` (`ures`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up

variable {X : Env}

/-- Where the loop of `DOWNHEAP` stops: the heap and `zz`. -/
def dres (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk (hh, zz) (Heap.Down.step w n tmp)

/-- Where the loop of `UPHEAP` stops: the heap and `zz`. -/
def ures (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)

theorem dres_done (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : n < zz * 2 ∨ (zz * 2 ≤ n ∧
      w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!)) :
    dres w n tmp hh zz = (hh, zz) := by
  unfold dres
  rw [forIn_loop_unfold, Heap.Down.step_eq]
  rcases h with h | ⟨h1, h2⟩
  · rw [ite_eq_left (by simpa using h)]
  · rw [ite_eq_right (by simp; omega), ite_eq_left h2]

theorem dres_yield (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat) (h1 : zz * 2 ≤ n)
    (h2 : ¬ w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!) :
    dres w n tmp hh zz = dres w n tmp (hh.set! zz hh[Heap.Down.minChild hh w n zz]!)
      (Heap.Down.minChild hh w n zz) := by
  conv => lhs; unfold dres
  rw [forIn_loop_unfold, Heap.Down.step_eq, ite_eq_right (by simp; omega), ite_eq_right h2]
  rfl

theorem ures_done (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : ¬ w[tmp]! < w[hh[zz / 2]!]!) : ures w tmp hh zz = (hh, zz) := by
  unfold ures
  rw [forIn_loop_unfold]
  unfold upBody
  rw [ite_eq_right h]
  rfl

theorem ures_yield (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : w[tmp]! < w[hh[zz / 2]!]!) :
    ures w tmp hh zz = ures w tmp (hh.set! zz hh[zz / 2]!) (zz / 2) := by
  conv => lhs; unfold ures
  rw [forIn_loop_unfold]
  unfold upBody
  rw [ite_eq_left h]
  rfl

/-- The C's choice of the child (nodes 19 and 20) is `minChild`. -/
theorem minChild_ge (hh w : Array Nat) (n zz : Nat) :
    zz * 2 ≤ Heap.Down.minChild hh w n zz ∧ Heap.Down.minChild hh w n zz ≤ zz * 2 + 1 := by
  unfold Heap.Down.minChild
  split <;> omega

/-- The first `DOWNHEAP`'s loop (nodes 18 to 22), from `zz` with the node `tmp` and `nHeap = n`:
the C reaches node 23 with `zz` where `dres` stops, and the same heap (on `0 .. M`). -/
theorem down1_loop (a M n tmp : Nat) (w : Array Nat) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (htmp : tmp < 516) (hM : M < 260) (hnM : n ≤ M) :
    ∀ (d zz : Nat) (hh : Array Nat) (st : St) (s : GlobalState) (H P : Nat → Int),
      M - zz = d → 1 ≤ zz → zz ≤ M → M < hh.size → Small hh M →
      Mem3 s a H (wf w) P → Agree H hh M →
      st 11 = v32 zz → st 28 = v32 n → st 29 = v32 tmp →
      st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr) → st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr) →
      ∃ st' s' H', Steps X 18 st s 23 st' s' ∧ st' 11 = v32 (dres w n tmp hh zz).2 ∧
        (∀ k, k ≠ 11 → k ≠ 12 → k ≠ 27 → st' k = st k) ∧
        Mem3 s' a H' (wf w) P ∧ Agree H' (dres w n tmp hh zz).1 M ∧ Same s s' a ∧
        1 ≤ (dres w n tmp hh zz).2 ∧ (dres w n tmp hh zz).2 ≤ M ∧
        (dres w n tmp hh zz).1.size = hh.size ∧ Small (dres w n tmp hh zz).1 M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh st s H P hd hz1 hzM hMs hsm m hag h11 h28 h29 h22 h23
  have e18 := step18 (env X) st s zz n (by omega) (by omega) h11 h28
  by_cases hc1 : n < zz * 2
  · -- `yy > nHeap`: the loop stops
    rw [ite_eq_left hc1] at e18
    rw [dres_done w n tmp hh zz (Or.inl hc1)]
    refine ⟨_, s, H, Steps.of_step e18, by simp [h11], fun k h1 h2 h3 => by simp [h3], m, hag,
      Same.refl _ _, hz1, hzM, rfl, hsm⟩
  rw [ite_eq_right hc1] at e18
  set st1 := Function.update st 27 (v32 (zz * 2 : Nat)) with hst1
  set mc := Heap.Down.minChild hh w n zz with hmc
  have hmc1 := minChild_ge hh w n zz
  have hmcn : mc ≤ n := by
    have := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
    exact this
  -- nodes 19 and 20: the child `mc`, in slot 12
  obtain ⟨st3, hR3, h12, hst3⟩ : ∃ st3, Steps X 19 st1 s 21 st3 s ∧ st3 12 = v32 mc ∧
      st3 = Function.update st1 12 (st3 12) := by
    have e19 := step19 (env X) st1 s (zz * 2) n (by omega) (by omega) (by simp [hst1, h28])
      (by simp [hst1])
    by_cases hc2 : zz * 2 < n
    · rw [ite_eq_left hc2, ite_eq_left hc2] at e19
      have hag1 : H (zz * 2 + 1) = (hh[zz * 2 + 1]! : Int) := hag _ (by omega)
      have hag2 : H (zz * 2) = (hh[zz * 2]! : Int) := hag _ (by omega)
      have e20 := step20 (env X) (Function.update st1 12 (st1 12)) s a (zz * 2)
        hh[zz * 2 + 1]! hh[zz * 2]! m (by omega) hag1 hag2 (hsm _ (by omega)) (hsm _ (by omega))
        (R32.of_w hwb _) (R32.of_w hwb _) (by simp [hst1]) (by simp [hst1, h23])
        (by simp [hst1, h22])
      have hv : (if wf w hh[zz * 2 + 1]! < wf w hh[zz * 2]! then v32 ((zz * 2 + 1 : Nat) : Int)
          else v32 ((zz * 2 : Nat) : Int)) = v32 (mc : Int) := by
        simp only [wf, Nat.cast_lt, hmc, Heap.Down.minChild]
        by_cases hw : w[hh[zz * 2 + 1]!]! < w[hh[zz * 2]!]!
        · rw [ite_eq_left hw, ite_eq_left ⟨hc2, hw⟩]
        · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.2)]
      rw [hv] at e20
      refine ⟨_, (Steps.of_step e19).trans (Steps.of_step e20), by simp, by simp⟩
    · rw [ite_eq_right hc2, ite_eq_right hc2] at e19
      have hmc' : mc = zz * 2 := by
        simp only [hmc, Heap.Down.minChild]; rw [ite_eq_right (fun h => hc2 h.1)]
      refine ⟨_, Steps.of_step e19, by simp [hmc'], by simp⟩
  -- node 21: `weight[tmp] < weight[heap[yy]]`
  have hagc : H mc = (hh[mc]! : Int) := hag _ (by omega)
  have e21 := step21 (env X) st3 s a tmp mc hh[mc]! m htmp (by omega) hagc (hsm _ (by omega))
    (R32.of_w hwb _) (R32.of_w hwb _) (by rw [hst3]; simp [hst1, h29]) h12
    (by rw [hst3]; simp [hst1, h22]) (by rw [hst3]; simp [hst1, h23])
  simp only [wf, Nat.cast_lt] at e21
  by_cases hc3 : w[tmp]! < w[hh[mc]!]!
  · rw [ite_eq_left hc3] at e21
    rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, hc3⟩)]
    refine ⟨st3, s, H, (Steps.of_step e18).trans (hR3.trans (Steps.of_step e21)), ?_, ?_, m,
      hag, Same.refl _ _, hz1, hzM, rfl, hsm⟩
    · rw [hst3]; simp [hst1, h11]
    · intro k h1 h2 h3; rw [hst3]; simp [hst1, h2, h3]
  · rw [ite_eq_right hc3] at e21
    obtain ⟨s4, e22, m4, hs4⟩ := step22 (env X) st3 s a mc zz m (by omega) (by omega) h12
      (by rw [hst3]; simp [hst1, h11]) (by rw [hst3]; simp [hst1, h23])
    rw [dres_yield w n tmp hh zz (by omega) hc3]
    rw [hagc] at m4
    obtain ⟨st5, s5, H5, hR5, h115, hk5, m5, hag5, hs5, r1, r2, r3, r4⟩ :=
      ih (M - mc) (by omega) mc (hh.set! zz hh[mc]!) (Function.update st3 11 (v32 mc)) s4
        _ P rfl (by omega) (by omega) (by simp; omega) (hsm.set _ _ (hsm _ (by omega))) m4
        (hag.set (by omega) _) (by simp)
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h28])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h29])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h22])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h23])
    refine ⟨st5, s5, H5, (Steps.of_step e18).trans (hR3.trans ((Steps.of_step e21).trans
      ((Steps.of_step e22).trans hR5))), h115, ?_, m5, hag5, hs4.trans hs5, r1, r2,
      by rw [r3]; simp, r4⟩
    intro k h1 h2 h3
    rw [hk5 k h1 h2 h3, Function.update_of_ne h1, hst3]
    simp [hst1, h2, h3]

/-- The second `DOWNHEAP`'s loop (nodes 24 to 28), from `zz` with the node `tmp` and `nHeap = n`:
the C reaches node 29 with `zz` where `dres` stops, and the same heap (on `0 .. M`). -/
theorem down2_loop (a M n tmp : Nat) (w : Array Nat) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (htmp : tmp < 516) (hM : M < 260) (hnM : n ≤ M) :
    ∀ (d zz : Nat) (hh : Array Nat) (st : St) (s : GlobalState) (H P : Nat → Int),
      M - zz = d → 1 ≤ zz → zz ≤ M → M < hh.size → Small hh M →
      Mem3 s a H (wf w) P → Agree H hh M →
      st 13 = v32 zz → st 31 = v32 n → st 32 = v32 tmp →
      st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr) → st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr) →
      ∃ st' s' H', Steps X 24 st s 29 st' s' ∧ st' 13 = v32 (dres w n tmp hh zz).2 ∧
        (∀ k, k ≠ 13 → k ≠ 14 → k ≠ 30 → st' k = st k) ∧
        Mem3 s' a H' (wf w) P ∧ Agree H' (dres w n tmp hh zz).1 M ∧ Same s s' a ∧
        1 ≤ (dres w n tmp hh zz).2 ∧ (dres w n tmp hh zz).2 ≤ M ∧
        (dres w n tmp hh zz).1.size = hh.size ∧ Small (dres w n tmp hh zz).1 M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh st s H P hd hz1 hzM hMs hsm m hag h13 h31 h32 h22 h23
  have e24 := step24 (env X) st s zz n (by omega) (by omega) h13 h31
  by_cases hc1 : n < zz * 2
  · -- `yy > nHeap`: the loop stops
    rw [ite_eq_left hc1] at e24
    rw [dres_done w n tmp hh zz (Or.inl hc1)]
    refine ⟨_, s, H, Steps.of_step e24, by simp [h13], fun k h1 h2 h3 => by simp [h3], m, hag,
      Same.refl _ _, hz1, hzM, rfl, hsm⟩
  rw [ite_eq_right hc1] at e24
  set st1 := Function.update st 30 (v32 (zz * 2 : Nat)) with hst1
  set mc := Heap.Down.minChild hh w n zz with hmc
  have hmc1 := minChild_ge hh w n zz
  have hmcn : mc ≤ n := by
    have := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
    exact this
  -- nodes 25 and 26: the child `mc`, in slot 14
  obtain ⟨st3, hR3, h14, hst3⟩ : ∃ st3, Steps X 25 st1 s 27 st3 s ∧ st3 14 = v32 mc ∧
      st3 = Function.update st1 14 (st3 14) := by
    have e25 := step25 (env X) st1 s (zz * 2) n (by omega) (by omega) (by simp [hst1, h31])
      (by simp [hst1])
    by_cases hc2 : zz * 2 < n
    · rw [ite_eq_left hc2, ite_eq_left hc2] at e25
      have hag1 : H (zz * 2 + 1) = (hh[zz * 2 + 1]! : Int) := hag _ (by omega)
      have hag2 : H (zz * 2) = (hh[zz * 2]! : Int) := hag _ (by omega)
      have e26 := step26 (env X) (Function.update st1 14 (st1 14)) s a (zz * 2)
        hh[zz * 2 + 1]! hh[zz * 2]! m (by omega) hag1 hag2 (hsm _ (by omega)) (hsm _ (by omega))
        (R32.of_w hwb _) (R32.of_w hwb _) (by simp [hst1]) (by simp [hst1, h23])
        (by simp [hst1, h22])
      have hv : (if wf w hh[zz * 2 + 1]! < wf w hh[zz * 2]! then v32 ((zz * 2 + 1 : Nat) : Int)
          else v32 ((zz * 2 : Nat) : Int)) = v32 (mc : Int) := by
        simp only [wf, Nat.cast_lt, hmc, Heap.Down.minChild]
        by_cases hw : w[hh[zz * 2 + 1]!]! < w[hh[zz * 2]!]!
        · rw [ite_eq_left hw, ite_eq_left ⟨hc2, hw⟩]
        · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.2)]
      rw [hv] at e26
      refine ⟨_, (Steps.of_step e25).trans (Steps.of_step e26), by simp, by simp⟩
    · rw [ite_eq_right hc2, ite_eq_right hc2] at e25
      have hmc' : mc = zz * 2 := by
        simp only [hmc, Heap.Down.minChild]; rw [ite_eq_right (fun h => hc2 h.1)]
      refine ⟨_, Steps.of_step e25, by simp [hmc'], by simp⟩
  -- node 27: `weight[tmp] < weight[heap[yy]]`
  have hagc : H mc = (hh[mc]! : Int) := hag _ (by omega)
  have e27 := step27 (env X) st3 s a tmp mc hh[mc]! m htmp (by omega) hagc (hsm _ (by omega))
    (R32.of_w hwb _) (R32.of_w hwb _) (by rw [hst3]; simp [hst1, h32]) h14
    (by rw [hst3]; simp [hst1, h22]) (by rw [hst3]; simp [hst1, h23])
  simp only [wf, Nat.cast_lt] at e27
  by_cases hc3 : w[tmp]! < w[hh[mc]!]!
  · rw [ite_eq_left hc3] at e27
    rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, hc3⟩)]
    refine ⟨st3, s, H, (Steps.of_step e24).trans (hR3.trans (Steps.of_step e27)), ?_, ?_, m,
      hag, Same.refl _ _, hz1, hzM, rfl, hsm⟩
    · rw [hst3]; simp [hst1, h13]
    · intro k h1 h2 h3; rw [hst3]; simp [hst1, h2, h3]
  · rw [ite_eq_right hc3] at e27
    obtain ⟨s4, e28, m4, hs4⟩ := step28 (env X) st3 s a mc zz m (by omega) (by omega) h14
      (by rw [hst3]; simp [hst1, h13]) (by rw [hst3]; simp [hst1, h23])
    rw [dres_yield w n tmp hh zz (by omega) hc3]
    rw [hagc] at m4
    obtain ⟨st5, s5, H5, hR5, h135, hk5, m5, hag5, hs5, r1, r2, r3, r4⟩ :=
      ih (M - mc) (by omega) mc (hh.set! zz hh[mc]!) (Function.update st3 13 (v32 mc)) s4
        _ P rfl (by omega) (by omega) (by simp; omega) (hsm.set _ _ (hsm _ (by omega))) m4
        (hag.set (by omega) _) (by simp)
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h31])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h32])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h22])
        (by rw [Function.update_of_ne (by omega), hst3]; simp [hst1, h23])
    refine ⟨st5, s5, H5, (Steps.of_step e24).trans (hR3.trans ((Steps.of_step e27).trans
      ((Steps.of_step e28).trans hR5))), h135, ?_, m5, hag5, hs4.trans hs5, r1, r2,
      by rw [r3]; simp, r4⟩
    intro k h1 h2 h3
    rw [hk5 k h1 h2 h3, Function.update_of_ne h1, hst3]
    simp [hst1, h2, h3]

/-- The merge's `UPHEAP` loop (nodes 33 and 34), from `zz` with the node `tmp`: the C reaches
node 35 with `zz` where the Oracle's loop `upBody` stops, and the same heap. -/
theorem up2_loop (a M tmp : Nat) (w : Array Nat) (hw0 : w[0]! = 0) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31)
    (htmp : tmp < 516) (hM : M < 260) :
    ∀ (zz : Nat) (hh : Array Nat) (st : St) (s : GlobalState) (H P : Nat → Int),
      1 ≤ zz → zz ≤ M → M < hh.size → hh[0]! = 0 → Small hh M →
      Mem3 s a H (wf w) P → Agree H hh M →
      st 16 = v32 zz → st 38 = v32 tmp → st 22 = (PoisonOr.value (wP a) : SLLVM.Ptr) →
      st 23 = (PoisonOr.value (hP a) : SLLVM.Ptr) →
      ∃ s' H', Steps X 33 st s 35 (Function.update st 16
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
  intro hh st s H P hz1 hzM hMs hh0 hsm m hag h16 h38 h22 h23
  rw [forIn_loop_unfold]
  have hzh : H (zz / 2) = (hh[zz / 2]! : Int) := hag _ (by omega)
  have e33 := step33 (env X) st s a tmp zz hh[zz / 2]! m htmp (by omega) (by omega) hzh
    (hsm _ (by omega)) (R32.of_w hwb _) (R32.of_w hwb _) h38 h16 h22 h23
  simp only [wf, Nat.cast_lt] at e33
  by_cases hc : w[tmp]! < w[hh[zz / 2]!]!
  · have hz2 : 2 ≤ zz := by
      by_contra hz
      have : zz / 2 = 0 := by omega
      rw [this, hh0, hw0] at hc
      omega
    rw [ite_eq_left hc] at e33
    obtain ⟨s1, e34, m1, hs1⟩ := step34 (env X) st s a zz m (by omega) h16 h23
    have hag1 : Agree (Function.update H zz (H (zz / 2))) (hh.set! zz hh[zz / 2]!) M := by
      rw [hzh]; exact hag.set (by omega) _
    have hb : upBody w tmp (hh, zz) = ForInStep.yield (hh.set! zz hh[zz / 2]!, zz / 2) := by
      unfold upBody; rw [ite_eq_left hc]; rfl
    simp only [hb]
    obtain ⟨s2, H2, hR, m2, hag2, hs2, r1, r2, r3, r4, r5⟩ := ih (zz / 2) (by omega)
      (hh.set! zz hh[zz / 2]!) (Function.update st 16 (v32 (zz / 2 : Nat))) s1 _ P
      (by omega) (by omega) (by simpa using hMs)
      (by rw [getElem!_set!, ite_of_false (by omega)]; exact hh0)
      (hsm.set _ _ (hsm _ (by omega))) m1 hag1 (by simp)
      (by rw [Function.update_of_ne (by omega)]; exact h38)
      (by rw [Function.update_of_ne (by omega)]; exact h22)
      (by rw [Function.update_of_ne (by omega)]; exact h23)
    rw [Function.update_idem] at hR
    refine ⟨s2, H2, (Steps.of_step e33).trans ((Steps.of_step e34).trans hR), m2, hag2,
      hs1.trans hs2, r1, r2, by rw [r3]; simp, r4, r5⟩
  · rw [ite_eq_right hc] at e33
    have hb : upBody w tmp (hh, zz) = ForInStep.done (hh, zz) := by
      unfold upBody; rw [ite_eq_right hc]; rfl
    simp only [hb]
    refine ⟨s, H, ?_, m, hag, Same.refl _ _, hz1, hzM, by simp, hh0, hsm⟩
    have : Function.update st 16 (v32 (zz : Nat)) = st := by
      rw [← h16]; exact Function.update_eq_self _ _
    rw [this]
    exact Steps.of_step e33

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
