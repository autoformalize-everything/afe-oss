import BZ2_hbMakeCodeLengths.Bound

/-!
# `BZ2_hbMakeCodeLengths`: the merge loop (`huffman.c:100-110`, nodes 16 to 35)

One trip of `while (nHeap > 1)` is the Oracle's `Merge.mergeStep`: `merge_step` runs the C from
node 16 back to node 16 and shows the new state stands for `mergeStep`'s, with `MI` (`Bound`)
for the bounds the C needs. `merge_loop` (`MergeLoop.lean`) repeats it, by the number of roots,
as the Oracle's `mergeLoop` (`Merge.mergeLoop_eq`), until `nHeap = 1`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Weights
  Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up
open private upHeap downHeap from Bzip2.Oracle.Compress.Huffman

variable {X : Env}

/-- The loop of `DOWNHEAP` does not write entry 0. -/
theorem dres_zero (w : Array Nat) (n tmp : Nat) :
    ∀ (d zz : Nat) (hh : Array Nat), n - zz = d → 1 ≤ zz →
      (dres w n tmp hh zz).1[0]! = hh[0]! := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh hd hz
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
  by_cases h2 : w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!
  · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, h2⟩)]
  rw [dres_yield w n tmp hh zz (by omega) h2]
  have hm := minChild_ge hh w n zz
  have hmn := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
  rw [ih _ (by omega) _ _ rfl (by omega), getElem!_set!, ite_of_false (by omega)]

/-- The loop of `DOWNHEAP` keeps the size. -/
theorem dres_size (w : Array Nat) (n tmp : Nat) :
    ∀ (d zz : Nat) (hh : Array Nat), n - zz = d → 1 ≤ zz →
      (dres w n tmp hh zz).1.size = hh.size := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh hd hz
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
  by_cases h2 : w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!
  · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, h2⟩)]
  rw [dres_yield w n tmp hh zz (by omega) h2]
  have hm := minChild_ge hh w n zz
  have hmn := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
  rw [ih _ (by omega) _ _ rfl (by omega), Array.size_set!]

/-- The loop of `DOWNHEAP` stops at a position at least where it started. -/
theorem dres_pos (w : Array Nat) (n tmp : Nat) :
    ∀ (d zz : Nat) (hh : Array Nat), n - zz = d → 1 ≤ zz → zz ≤ (dres w n tmp hh zz).2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh hd hz
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
  by_cases h2 : w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!
  · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, h2⟩)]
  rw [dres_yield w n tmp hh zz (by omega) h2]
  have hm := minChild_ge hh w n zz
  have hmn := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
  have := ih _ (by omega) (Heap.Down.minChild hh w n zz)
    (hh.set! zz hh[Heap.Down.minChild hh w n zz]!) rfl (by omega)
  omega

theorem downHeap_dres (hh w : Array Nat) (n : Nat) (h : 1 < hh.size) (x : Nat) :
    downHeap (hh.set! 1 x) w n 1 =
      (dres w n x (hh.set! 1 x) 1).1.set! (dres w n x (hh.set! 1 x) 1).2 x := by
  rw [Heap.Down.downHeap_eq]
  have : (hh.set! 1 x)[1]! = x := by rw [getElem!_set!, ite_of_true ⟨rfl, h⟩]
  rw [this]
  rfl

theorem upHeap_ures (hh w : Array Nat) (k x : Nat) (h : k < hh.size) :
    upHeap (hh.set! k x) w k =
      (ures w x (hh.set! k x) k).1.set! (ures w x (hh.set! k x) k).2 x := by
  rw [upHeap_eq]
  have : (hh.set! k x)[k]! = x := by rw [getElem!_set!, ite_of_true ⟨rfl, h⟩]
  rw [this]
  rfl

/-- The two merged nodes are roots, different, and `N + 1` has no parent yet. -/
theorem merge_roots {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) (hn : 1 < n) :
    IsRoot N p hh[1]! ∧ IsRoot N p (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]! ∧
      hh[1]! ≠ (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]! ∧ p[N + 1]! = 0 := by
  have hcount := h.count
  have hle := h.hle
  have hone : ∀ x, cnt hh n x ≤ 1 := by
    intro x
    rw [h.roots x]
    split <;> omega
  have hlt : ∀ x, 0 < cnt hh n x → x < N + 1 := by
    intro x hx
    rw [h.roots x] at hx
    split at hx
    · rename_i hr; exact Nat.lt_succ_of_le hr.2.1
    · omega
  have hw' : ∀ x, x < N + 1 → w[x]! = w[x]! := fun _ _ => rfl
  obtain ⟨c1, c2, hne, -, -, -, -, -, -⟩ := step_heap hh w w n (N + 1)
    (by omega) (by rw [h.hsize]; omega) (by rw [h.heap0]; exact h.weight0)
    h.order hone hlt hw' _ _ _ _ _ rfl rfl rfl rfl rfl
  rw [h.roots] at c1 c2
  refine ⟨?_, ?_, hne, ?_⟩
  · by_contra hc; rw [ite_of_false hc] at c1; omega
  · by_contra hc; rw [ite_of_false hc] at c2; omega
  · by_contra hc
    have := h.valid (N + 1) hc
    omega

theorem max_byte (a b : Nat) : (if b < a then a else b) = max a b := by
  rw [max_def]; split <;> split <;> omega

theorem Fix.of_eq {st st' : St} {a : Nat} {ln fr : Pointer} {al mx : Nat}
    (h : Fix st a ln fr al mx) (heq : ∀ k, (k ≤ 3 ∨ k = 22 ∨ k = 23 ∨ k = 24) → st' k = st k) :
    Fix st' a ln fr al mx :=
  ⟨by rw [heq 0 (by omega)]; exact h.s0, by rw [heq 1 (by omega)]; exact h.s1,
   by rw [heq 2 (by omega)]; exact h.s2, by rw [heq 3 (by omega)]; exact h.s3,
   by rw [heq 22 (by omega)]; exact h.s22, by rw [heq 23 (by omega)]; exact h.s23,
   by rw [heq 24 (by omega)]; exact h.s24⟩

set_option maxHeartbeats 1000000 in
/-- One trip of the merge loop (nodes 16 to 35): from node 16 with `nHeap = n > 1` and
`nNodes = N`, the C comes back to node 16 standing for `mergeStep`'s state. -/
theorem merge_step (al a : Nat) (ln fr : Pointer) (mx T : Nat) (w0 : Array Nat)
    (w : Array Nat) (N n : Nat) (hh p : Array Nat) (hI : MI al T w0 (w, N, n, hh, p))
    (hn : 1 < n) (st : St) (s : GlobalState) (hX : Fix st a ln fr al mx) (h9 : st 9 = v32 n)
    (h10 : st 10 = v32 N) {H P : Nat → Int} (m : Mem3 s a H (wf w) P) (hag : Agree H hh n)
    (hP : ∀ j, 1 ≤ j → j ≤ N → P j = enc p[j]!) :
    ∃ st' s' H' P', Steps X 16 st s 16 st' s' ∧ Fix st' a ln fr al mx ∧
      st' 9 = v32 (mergeStep w N n hh p).2.2.1 ∧ st' 10 = v32 (mergeStep w N n hh p).2.1 ∧
      Mem3 s' a H' (wf (mergeStep w N n hh p).1) P' ∧
      Agree H' (mergeStep w N n hh p).2.2.2.1 (mergeStep w N n hh p).2.2.1 ∧
      (∀ j, 1 ≤ j → j ≤ (mergeStep w N n hh p).2.1 →
        P' j = enc (mergeStep w N n hh p).2.2.2.2[j]!) ∧ Same s s' a := by
  have hI0 := hI
  obtain ⟨hinv, hwlt, hsum, htα, h258⟩ := hI
  simp only at hinv hwlt hsum
  have hcount := hinv.count
  have hle := hinv.hle
  have hsz := hinv.hsize
  have hwsz := hinv.wsize
  have hpsz := hinv.psize
  have hhle := minv_heap_le hinv
  have hsm : Small hh n := fun j hj => by have := hhle j hj; omega
  obtain ⟨hr1, hr2, hne, hpc⟩ := merge_roots hinv hn
  -- the Oracle's values, step by step
  set hh1 := hh.set! 1 hh[n]! with hh1def
  set R1 := dres w (n - 1) hh[n]! hh1 1 with hR1
  set hh2 := R1.1.set! R1.2 hh[n]! with hh2def
  have eD1 : downHeap hh1 w (n - 1) 1 = hh2 := downHeap_dres hh w (n - 1) (by omega) hh[n]!
  rw [eD1] at hr2 hne
  set n1 := hh[1]! with hn1def
  set n2 := hh2[1]! with hn2def
  have hn1N := hr1.2.1
  have hn2N := hr2.2.1
  set hh3 := hh2.set! 1 hh2[n - 1]! with hh3def
  set R2 := dres w (n - 1 - 1) hh2[n - 1]! hh3 1 with hR2
  set hh4 := R2.1.set! R2.2 hh2[n - 1]! with hh4def
  have eD2 : downHeap hh3 w (n - 1 - 1) 1 = hh4 := by
    rw [hh3def, downHeap_dres hh2 w (n - 1 - 1) (by
      rw [hh2def, Array.size_set!, (show R1 = dres w (n - 1) hh[n]! hh1 1 from rfl)]
      rw [dres_size w (n - 1) hh[n]! (n - 1 - 1) 1 hh1 rfl le_rfl, hh1def, Array.size_set!]
      omega) hh2[n - 1]!]
  have hR1s : R1.1.size = hh.size := by
    rw [hR1, dres_size w (n - 1) hh[n]! (n - 1 - 1) 1 hh1 rfl le_rfl, hh1def, Array.size_set!]
  have hR1z : R1.1[0]! = 0 := by
    rw [hR1, dres_zero w (n - 1) hh[n]! (n - 1 - 1) 1 hh1 rfl le_rfl, hh1def, getElem!_set!,
      ite_of_false (by omega)]
    exact hinv.heap0
  have hR2s : R2.1.size = hh.size := by
    rw [hR2, dres_size w (n - 1 - 1) hh2[n - 1]! (n - 1 - 1 - 1) 1 hh3 rfl le_rfl, hh3def,
      Array.size_set!, hh2def, Array.size_set!, hR1s]
  have hR1p : 1 ≤ R1.2 := dres_pos w (n - 1) hh[n]! (n - 1 - 1) 1 hh1 rfl le_rfl
  have hR2z : R2.1[0]! = 0 := by
    by_cases hn2' : n - 1 - 1 = 0
    · rw [hR2, dres_done w (n - 1 - 1) hh2[n - 1]! hh3 1 (Or.inl (by omega)), hh3def,
        getElem!_set!, ite_of_false (by omega), hh2def, getElem!_set!]
      split
      · omega
      · exact hR1z
    · rw [hR2, dres_zero w (n - 1 - 1) hh2[n - 1]! (n - 1 - 1 - 1) 1 hh3 rfl le_rfl, hh3def,
        getElem!_set!, ite_of_false (by omega), hh2def, getElem!_set!]
      split
      · omega
      · exact hR1z
  -- the new node's weight
  set A := (w[n1]! &&& 0xffffff00) + (w[n2]! &&& 0xffffff00) with hA
  set d := max (w[n1]! % 256) (w[n2]! % 256) with hd
  set wc := A ||| (1 + max (w[n1]! &&& 0xff) (w[n2]! &&& 0xff)) with hwc
  have hwc' : wc = A ||| (1 + d) := by rw [hwc, and_mask_lo, and_mask_lo]
  set w' := w.set! (N + 1) wc with hw'def
  set hh5 := hh4.set! (n - 1 - 1 + 1) (N + 1) with hh5def
  set R3 := ures w' (N + 1) hh5 (n - 1 - 1 + 1) with hR3
  set hh6 := R3.1.set! R3.2 (N + 1) with hh6def
  set p' := (p.set! n1 (N + 1)).set! n2 (N + 1) with hp'def
  have hh4s : hh4.size = hh.size := by rw [hh4def, Array.size_set!, hR2s]
  have eU : upHeap hh5 w' (n - 1 - 1 + 1) = hh6 :=
    upHeap_ures hh4 w' (n - 1 - 1 + 1) (N + 1) (by rw [hh4s]; omega)
  have hms : mergeStep w N n hh p = (w', N + 1, n - 1 - 1 + 1, hh6, p') := by
    rw [mergeStep_eq]
    simp only [← hh1def, eD1, ← hn1def, ← hn2def, ← hA, ← hwc, ← hw'def, ← hh3def, eD2,
      ← hh5def, eU, ← hp'def]
  have hI' := mi_step hI0 hn
  simp only [hms] at hI'
  rw [hms]
  simp only
  have hw'lt := hI'.wlt
  simp only at hw'lt
  have hw's : w'.size = 2 * al + 2 := by rw [hw'def, Array.size_set!, hwsz]
  -- node 16: `nHeap > 1`
  have e16 := step16 (env X) st s n (by omega) h9
  rw [ite_eq_left hn] at e16
  -- node 17: `n1 = heap[1]; heap[1] = heap[nHeap]; nHeap--`
  obtain ⟨s1, e17, m1, hs1⟩ := step17 (env X) st s a n m (by omega) (by omega) h9 hX.s23
  have hH1 : H 1 = (hh[1]! : Int) := hag 1 (by omega)
  have hHn : H n = (hh[n]! : Int) := hag n le_rfl
  rw [hH1, hHn] at e17
  rw [hHn] at m1
  set st1 := Function.update (Function.update (Function.update (Function.update st 11 (v32 1))
    35 (v32 (hh[1]! : Int))) 28 (v32 ((n - 1 : Nat) : Int))) 29 (v32 (hh[n]! : Int)) with hst1
  have hag1 : Agree (Function.update H 1 (hh[n]! : Int)) hh1 n := hag.set (by omega) _
  have hsm1 : Small hh1 n := hsm.set _ _ (hsm n le_rfl)
  -- the first `DOWNHEAP(1)`
  obtain ⟨st2, s2, H2, hS2, h112, hk2, m2, hag2, hs2, r1a, r1b, r1c, r1d⟩ :=
    down1_loop (X := X) a n (n - 1) hh[n]! w hwlt (hsm n le_rfl) (by omega) (by omega)
      (n - 1) 1 hh1 st1 s1 _ P (by omega) le_rfl (by omega)
      (by rw [hh1def, Array.size_set!]; omega) hsm1 m1 hag1 (by simp [hst1]) (by simp [hst1])
      (by simp [hst1]) (by simp [hst1, hX.s22]) (by simp [hst1, hX.s23])
  rw [← hR1] at r1a r1b r1c r1d h112 hag2
  have hk2' : ∀ k, k ≠ 11 → k ≠ 12 → k ≠ 27 → k ≠ 35 → k ≠ 28 → k ≠ 29 → st2 k = st k := by
    intro k a1 a2 a3 a4 a5 a6
    rw [hk2 k a1 a2 a3, hst1]; simp [a1, a4, a5, a6]
  -- node 23: `heap[zz] = tmp`; `n2 = heap[1]; heap[1] = heap[nHeap]; nHeap--`
  obtain ⟨s3, e23, m3, hs3⟩ := step23 (env X) st2 s2 a R1.2 (n - 1) (hh[n]! : Int) m2
    (by omega) (by omega) (by omega) h112
    (by rw [hk2 29 (by omega) (by omega) (by omega)]; simp [hst1])
    (by rw [hk2 28 (by omega) (by omega) (by omega)]; simp [hst1])
    (by rw [hk2' 23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];
        exact hX.s23)
  have hagA : Agree (Function.update H2 R1.2 (hh[n]! : Int)) hh2 n := hag2.set (by omega) _
  have hA1 : Function.update H2 R1.2 (hh[n]! : Int) 1 = (n2 : Int) := hagA 1 (by omega)
  have hAn : Function.update H2 R1.2 (hh[n]! : Int) (n - 1) = (hh2[n - 1]! : Int) :=
    hagA (n - 1) (by omega)
  rw [hA1, hAn] at e23
  rw [hAn] at m3
  set st3 := Function.update (Function.update (Function.update (Function.update st2 13
    (v32 1)) 33 (v32 (n2 : Int))) 31 (v32 ((n - 1 - 1 : Nat) : Int))) 32
    (v32 (hh2[n - 1]! : Int)) with hst3
  have hag3 : Agree (Function.update (Function.update H2 R1.2 (hh[n]! : Int)) 1
      (hh2[n - 1]! : Int)) hh3 n := hagA.set (by rw [hh2def, Array.size_set!]; omega) _
  have hsm2 : Small hh2 n := r1d.set _ _ (hsm n le_rfl)
  have hsm3 : Small hh3 n := hsm2.set _ _ (hsm2 _ (by omega))
  -- the second `DOWNHEAP(1)`
  obtain ⟨st4, s4, H4, hS4, h134, hk4, m4, hag4, hs4, r2a, r2b, r2c, r2d⟩ :=
    down2_loop (X := X) a n (n - 1 - 1) hh2[n - 1]! w hwlt (hsm2 _ (by omega)) (by omega)
      (by omega) (n - 1) 1 hh3 st3 s3 _ P (by omega) le_rfl (by omega)
      (by rw [hh3def, hh2def, Array.size_set!, Array.size_set!]; omega) hsm3 m3 hag3
      (by simp [hst3]) (by simp [hst3]) (by simp [hst3])
      (by rw [hst3]; simp; rw [hk2' 22 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact hX.s22)
      (by rw [hst3]; simp; rw [hk2' 23 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact hX.s23)
  rw [← hR2] at r2a r2b r2c r2d h134 hag4
  have hk4' : ∀ k, k ≠ 13 → k ≠ 14 → k ≠ 30 → k ≠ 33 → k ≠ 31 → k ≠ 32 → st4 k = st2 k := by
    intro k a1 a2 a3 a4 a5 a6
    rw [hk4 k a1 a2 a3, hst3]; simp [a1, a4, a5, a6]
  have h4of : ∀ k, (k ≤ 10 ∨ (15 ≤ k ∧ k ≤ 26) ∨ k = 34 ∨ 36 ≤ k) → st4 k = st k := by
    intro k hk
    rw [hk4' k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk2' k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have h435 : st4 35 = v32 (n1 : Int) := by
    rw [hk4' 35 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk2 35 (by omega) (by omega) (by omega), hst1]
    simp [hn1def]
  have h433 : st4 33 = v32 (n2 : Int) := by
    rw [hk4 33 (by omega) (by omega) (by omega), hst3]; simp
  have h432 : st4 32 = v32 (hh2[n - 1]! : Int) := by
    rw [hk4 32 (by omega) (by omega) (by omega), hst3]; simp
  have h431 : st4 31 = v32 ((n - 1 - 1 : Nat) : Int) := by
    rw [hk4 31 (by omega) (by omega) (by omega), hst3]; simp
  have hn1s : n1 < 516 := by omega
  have hn2s : n2 < 516 := by omega
  -- node 29: `heap[zz] = tmp; nNodes++; parent[n1] = parent[n2] = nNodes`, the counts added
  obtain ⟨s5, e29, m5, hs5⟩ := step29 (env X) st4 s4 a R2.2 N n1 n2 w[n1]! w[n2]!
    (hh2[n - 1]! : Int) m4 (by omega) (by omega) hn1s hn2s rfl rfl h134 h432
    (by rw [h4of 10 (by omega)]; exact h10) h433 h435
    (by rw [h4of 23 (by omega)]; exact hX.s23) (by rw [h4of 24 (by omega)]; exact hX.s24)
    (by rw [h4of 22 (by omega)]; exact hX.s22)
  set st5 := Function.update (Function.update st4 34 (v32 ((N + 1 : Nat) : Int))) 36
    (PoisonOr.value (BitVec.ofNat 32 A) : LLVM.IntW 32) with hst5
  -- nodes 30 and 31: `MYMAX` of the heights
  obtain ⟨st6, hR6, h156, hst6⟩ : ∃ st6, Steps X 29 st4 s4 32 st6 s5 ∧
      st6 15 = (PoisonOr.value (BitVec.ofNat 32 d) : LLVM.IntW 32) ∧
      st6 = Function.update st5 15 (st6 15) := by
    by_cases hc : w[n2]! % 256 < w[n1]! % 256
    · rw [ite_of_true hc] at e29
      have e30 := step30 (env X) st5 s5 a n1 w[n1]! m5 hn1s rfl (by simp [hst5, h435])
        (by simp [hst5]; rw [h4of 22 (by omega)]; exact hX.s22)
      refine ⟨_, (Steps.of_step e29).trans (Steps.of_step e30), ?_, by simp⟩
      simp only [Function.update_self, hd, ← max_byte, ite_of_true hc]
    · rw [ite_of_false hc] at e29
      have e31 := step31 (env X) st5 s5 a n2 w[n2]! m5 hn2s rfl (by simp [hst5, h433])
        (by simp [hst5]; rw [h4of 22 (by omega)]; exact hX.s22)
      refine ⟨_, (Steps.of_step e29).trans (Steps.of_step e31), ?_, by simp⟩
      simp only [Function.update_self, hd, ← max_byte, ite_of_false hc]
  have h6of : ∀ k, k ≠ 15 → k ≠ 34 → k ≠ 36 → st6 k = st4 k := by
    intro k a1 a2 a3
    rw [hst6, hst5]; simp [a1, a2, a3]
  -- node 32: `weight[nNodes] = ADDWEIGHTS(...); parent[nNodes] = -1; nHeap++;
  -- heap[nHeap] = nNodes`
  obtain ⟨s6, e32, m6, hs6⟩ := step32 (env X) st6 s5 a d A N (n - 1 - 1) m5 (by omega)
    (by omega) (by omega) h156 (by rw [hst6, hst5]; simp) (by rw [hst6, hst5]; simp)
    (by rw [h6of 31 (by omega) (by omega) (by omega)]; exact h431)
    (by rw [h6of 22 (by omega) (by omega) (by omega), h4of 22 (by omega)]; exact hX.s22)
    (by rw [h6of 24 (by omega) (by omega) (by omega), h4of 24 (by omega)]; exact hX.s24)
    (by rw [h6of 23 (by omega) (by omega) (by omega), h4of 23 (by omega)]; exact hX.s23)
  have hW6 : Function.update (wf w) (N + 1) (((A ||| (1 + d) : Nat)) : Int) = wf w' := by
    rw [hw'def, wf_set (by omega), hwc']
  rw [hW6] at m6
  set st7 := Function.update (Function.update (Function.update st6 16
    (v32 ((n - 1 - 1 + 1 : Nat) : Int))) 37 (v32 ((n - 1 - 1 + 1 : Nat) : Int))) 38
    (v32 ((N + 1 : Nat) : Int)) with hst7
  have hhs4 : hh4.size = hh.size := hh4s
  have hag5 : Agree (Function.update (Function.update H4 R2.2 (hh2[n - 1]! : Int))
      (n - 1 - 1 + 1) ((N + 1 : Nat) : Int)) hh5 n :=
    (hag4.set (by omega) _).set (by rw [Array.size_set!]; omega) _
  have hsm5 : Small hh5 n := (r2d.set _ _ (hsm2 _ (by omega))).set _ _ (by omega)
  have hh50 : hh5[0]! = 0 := by
    rw [hh5def, getElem!_set!, ite_of_false (by omega), hh4def, getElem!_set!,
      ite_of_false (by omega)]
    exact hR2z
  have hw'0 : w'[0]! = 0 := by
    rw [hw'def, getElem!_set!, ite_of_false (by omega)]; exact hinv.weight0
  -- the merge's `UPHEAP(nHeap)`
  obtain ⟨s7, H7, hS7, m7, hag7, hs7, u1, u2, u3, u4, u5⟩ :=
    up2_loop (X := X) a n (N + 1) w' hw'0 hw'lt (by omega) (by omega) (n - 1 - 1 + 1) hh5 st7
      s6 _ _ (by omega) (by omega) (by rw [hh5def, Array.size_set!]; omega) hh50 hsm5 m6 hag5
      (by simp [hst7]) (by simp [hst7])
      (by simp [hst7]; rw [h6of 22 (by omega) (by omega) (by omega), h4of 22 (by omega)];
          exact hX.s22)
      (by simp [hst7]; rw [h6of 23 (by omega) (by omega) (by omega), h4of 23 (by omega)];
          exact hX.s23)
  have hS7' : Steps X 33 st7 s6 35 (Function.update st7 16 (v32 (R3.2 : Int))) s7 := hS7
  have hag7' : Agree H7 R3.1 n := hag7
  have u1' : 1 ≤ R3.2 := u1
  have u2' : R3.2 ≤ n := u2
  have u3' : R3.1.size = hh5.size := u3
  set st8 := Function.update st7 16 (v32 (R3.2 : Int)) with hst8
  -- node 35: `heap[zz] = tmp`, back to node 16
  obtain ⟨s8, e35, m8, hs8⟩ := step35 (env X) st8 s7 a R3.2 ((N + 1 : Nat) : Int) m7
    (by omega) (by simp [hst8]) (by simp [hst8, hst7])
    (by simp [hst8, hst7]; rw [h6of 23 (by omega) (by omega) (by omega), h4of 23 (by omega)];
        exact hX.s23)
  have h9of : ∀ k, (k ≤ 8 ∨ (17 ≤ k ∧ k ≤ 26)) →
      Function.update (Function.update st8 9 (st8 37)) 10 (st8 34) k = st k := by
    intro k hk
    have a1 : k ≠ 9 := by omega
    have a2 : k ≠ 10 := by omega
    have a3 : k ≠ 16 := by omega
    have a4 : k ≠ 37 := by omega
    have a5 : k ≠ 38 := by omega
    rw [Function.update_of_ne a2, Function.update_of_ne a1, hst8, Function.update_of_ne a3,
      hst7, Function.update_of_ne a5, Function.update_of_ne a4, Function.update_of_ne a3,
      h6of k (by omega) (by omega) (by omega), h4of k (by omega)]
  refine ⟨_, s8, _, _, (Steps.of_step e16).trans ((Steps.of_step e17).trans (hS2.trans
    ((Steps.of_step e23).trans (hS4.trans (hR6.trans ((Steps.of_step e32).trans
    (hS7'.trans (Steps.of_step e35)))))))), hX.of_eq (fun k hk => h9of k (by omega)), ?_, ?_,
    m8, ?_, ?_, hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans
    (hs7.trans hs8))))))⟩
  · simp [hst8, hst7]
  · rw [Function.update_self, hst8, Function.update_of_ne (by omega), hst7,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hst6, Function.update_of_ne (by omega), hst5]
    simp
  · exact (hag7'.set (by rw [u3', hh5def, Array.size_set!]; omega) (N + 1)).mono (by omega)
  · intro j h1 h2
    have hpj := parent_get p n1 n2 (N + 1) j (by omega) (by omega)
    rw [hp'def, hpj]
    by_cases hjN : j = N + 1
    · subst hjN
      rw [Function.update_self, ite_of_false (by omega), hpc, enc_zero]
    · rw [Function.update_of_ne hjN]
      by_cases hj1 : j = n1
      · subst hj1
        rw [Function.update_self, ite_of_true (Or.inl rfl), enc_pos (by omega)]
      · rw [Function.update_of_ne hj1]
        by_cases hj2 : j = n2
        · subst hj2
          rw [Function.update_self, ite_of_true (Or.inr rfl), enc_pos (by omega)]
        · rw [Function.update_of_ne hj2, ite_of_false (by omega)]
          exact hP j h1 (by omega)

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
