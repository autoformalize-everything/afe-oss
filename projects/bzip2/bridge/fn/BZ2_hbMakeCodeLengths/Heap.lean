import fn.BZ2_hbMakeCodeLengths.Lifted
import fn.BZ2_hbMakeCodeLengths.Mem
import fn.BZ2_hbMakeCodeLengths.Oracle

/-!
# `BZ2_hbMakeCodeLengths`: the heap loops

The `while` loops of `UPHEAP` (`huffman.c:33-42`) and `DOWNHEAP` (`huffman.c:44-59`), each
twice in the lifted code (`UPHEAP` at `bb55`/`bb67` and `bb242`/`bb254`, `DOWNHEAP` at
`bb97`-`bb132` and `bb151`-`bb186`), run against the Oracle's loops `ures` and `dres`.

The C's heap `H` agrees with the Oracle's `hh` on the positions `0 .. n` in use, its weights `W`
with the Oracle's `w` on the nodes `0 .. N` that exist; the rest of the C's arrays is stale and
never read. Each lemma takes the loop's head to its exit, "there is a `k`, at most a bound, such
that for every `fuel`, running from the head with `fuel + k` is running from the exit with
`fuel`", by induction on the loop's measure (the position `zz` for `UPHEAP`, `n + 1 - zz` for
`DOWNHEAP`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (getElem!_set! ite_of_true ite_of_false)
open Bzip2.Proofs.Huffman.Heap.Down (minChild minChild_spec)

theorem run_shl_one32 (a : Nat) (m : Mem) :
    (shl false false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a * 2)), m) := by
  have := run_shl_ofNat32 a 1 m (by omega)
  rw [Nat.pow_one] at this
  exact this

theorem run_add_one32 (a : Nat) (m : Mem) (h : a + 1 < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + 1)), m) :=
  run_add_ofNat32 a 1 m h

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj} {LB : Array Byte}

/-- The loop of the first `UPHEAP` (`bb55`, `bb67`; `huffman.c:36-40`), from position `zz` to
where it stops (`bb75`), carrying the node `tmp`. -/
theorem up_loop (a : Ptr) (a15 a16 x19 i49 : BitVec 32) (W P : Nat → Option Nat) (w : Array Nat)
    (tmp n N : Nat) (hn : n < 260) (hN : N < 516) (htmp : tmp ≤ N)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31) (hw0 : w[0]! = 0) :
    ∀ zz (H : Nat → Option Nat) (hh : Array Nat), 1 ≤ zz → zz ≤ n → n < hh.size → hh[0]! = 0 →
      Small hh n N → (∀ j, j ≤ n → H j = some hh[j]!) →
      ∃ k ≤ 2 * zz, ∃ H' : Nat → Option Nat, (∀ j, j ≤ n → H' j = (ures w tmp hh zz).1[j]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb55 (BitVec.ofNat 32 zz) a a15 a16
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x19 i49
          (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb75 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) x19 i49 (BitVec.ofNat 32 tmp)
          (BitVec.ofNat 32 (ures w tmp hh zz).2))).run (St m lb ol LB H' W P) := by
  intro zz
  induction zz using Nat.strong_induction_on with
  | _ zz ih =>
  intro H hh hz hzn hns h0 hs hH
  have hz2 : zz / 2 ≤ n := by omega
  have hq := hs (zz / 2) hz2
  have hHq : H (zz / 2) = some hh[zz / 2]! := hH _ hz2
  have hWt : W tmp = some w[tmp]! := hW tmp htmp
  have hWq : W hh[zz / 2]! = some w[hh[zz / 2]!]! := hW _ hq
  have ht1 := hwlt tmp
  have ht2 := hwlt hh[zz / 2]!
  by_cases hlt : w[tmp]! < w[hh[zz / 2]!]!
  · have hz2' : 2 ≤ zz := by
      by_contra hc
      have : zz / 2 = 0 := by omega
      rw [this, h0, hw0] at hlt
      omega
    have h0' : (hh.set! zz hh[zz / 2]!)[0]! = 0 := by
      rw [getElem!_set!, ite_of_false (by omega), h0]
    have hag : ∀ j, j ≤ n → upd H zz hh[zz / 2]! j = (hh.set! zz hh[zz / 2]!)[j]! := by
      intro j hj
      rw [getElem!_set!]
      unfold upd
      by_cases e : j = zz
      · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
      · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hH j hj]
    obtain ⟨k, hk, H', hH', hrun⟩ := ih (zz / 2) (by omega) (upd H zz hh[zz / 2]!)
      (hh.set! zz hh[zz / 2]!) (by omega) (by omega) (by rw [Array.size_set!]; exact hns) h0'
      (hs.set zz _ hq) hag
    rw [ures_yield w tmp hh zz hlt]
    refine ⟨k + 2, by omega, H', hH', fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb55, bb67, run_bind, run_pure,
      toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
      loadW_St tmp (by omega) _ hWt, run_ashr_one32 zz _ (by omega),
      toInt_signExtend_ofNat32 (zz / 2) (by omega), gepH_St (zz / 2) (by omega),
      loadH_St (zz / 2) (by omega) _ hHq, toInt_signExtend_ofNat32 hh[zz / 2]! (by omega),
      gepW_St hh[zz / 2]! (by omega), loadW_St hh[zz / 2]! (by omega) _ hWq,
      slt_ofNat32 w[tmp]! w[hh[zz / 2]!]! ht1 ht2, hlt, decide_true, ↓reduceIte,
      toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
      toNat_ofNat32 hh[zz / 2]! (by omega)]
    exact hrun fuel
  · rw [ures_done w tmp hh zz hlt]
    refine ⟨1, by omega, H, hH, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb55, run_bind,
      toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
      loadW_St tmp (by omega) _ hWt, run_ashr_one32 zz _ (by omega),
      toInt_signExtend_ofNat32 (zz / 2) (by omega), gepH_St (zz / 2) (by omega),
      loadH_St (zz / 2) (by omega) _ hHq, toInt_signExtend_ofNat32 hh[zz / 2]! (by omega),
      gepW_St hh[zz / 2]! (by omega), loadW_St hh[zz / 2]! (by omega) _ hWq,
      slt_ofNat32 w[tmp]! w[hh[zz / 2]!]! ht1 ht2, hlt, decide_false, Bool.false_eq_true]
    rfl

/-- The first `DOWNHEAP`'s choice of the smaller child (`bb97`, `bb101`, `bb103`;
`huffman.c:49-53`), when `zz` has a child. -/
theorem down1_child (a : Ptr) (a15 a16 x04 i88 : BitVec 32) (H W P : Nat → Option Nat)
    (hh w : Array Nat) (tmp n N zz : Nat) (hn : n < 260) (hN : N < 516)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31)
    (hs : Small hh n N) (hH : ∀ j, j ≤ n → H j = some hh[j]!) (h2 : zz * 2 ≤ n) :
    ∃ k ≤ 3, ∀ fuel, (Step.run (step E) (fuel + k) (.bb97 (BitVec.ofNat 32 zz) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88
        (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb120 (BitVec.ofNat 32 (minChild hh w n zz)) a a15
        a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88
        (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp) (BitVec.ofNat 32 zz))).run
        (St m lb ol LB H W P) := by
  have hnz : ¬ n < zz * 2 := by omega
  by_cases hlt : zz * 2 < n
  · have hq1 := hs (zz * 2 + 1) (by omega)
    have hq0 := hs (zz * 2) (by omega)
    have hH1 := hH (zz * 2 + 1) (by omega)
    have hH0 := hH (zz * 2) (by omega)
    have hW1 := hW _ hq1
    have hW0 := hW _ hq0
    refine ⟨3, le_rfl, fun fuel => ?_⟩
    rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb97, bb101, bb103, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), hnz,
      slt_ofNat32 (zz * 2) n (by omega) (by omega), hlt, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte,
      run_add_one32 (zz * 2) _ (by omega), toInt_signExtend_ofNat32 (zz * 2 + 1) (by omega),
      gepH_St (zz * 2 + 1) (by omega), loadH_St (zz * 2 + 1) (by omega) _ hH1,
      toInt_signExtend_ofNat32 hh[zz * 2 + 1]! (by omega), gepW_St hh[zz * 2 + 1]! (by omega),
      loadW_St hh[zz * 2 + 1]! (by omega) _ hW1,
      toInt_signExtend_ofNat32 (zz * 2) (by omega), gepH_St (zz * 2) (by omega),
      loadH_St (zz * 2) (by omega) _ hH0,
      toInt_signExtend_ofNat32 hh[zz * 2]! (by omega), gepW_St hh[zz * 2]! (by omega),
      loadW_St hh[zz * 2]! (by omega) _ hW0,
      slt_ofNat32 w[hh[zz * 2 + 1]!]! w[hh[zz * 2]!]! (hwlt _) (hwlt _)]
    unfold minChild
    by_cases hc : w[hh[zz * 2 + 1]!]! < w[hh[zz * 2]!]!
    · simp only [hc, hlt, and_self, decide_true, ↓reduceIte]
    · simp only [hc, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨2, by omega, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb97, bb101, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), hnz,
      slt_ofNat32 (zz * 2) n (by omega) (by omega), hlt, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    unfold minChild
    simp only [hlt, false_and, ↓reduceIte]

/-- The loop of the first `DOWNHEAP` (`bb97`-`bb132`; `huffman.c:47-57`), from position `zz` to
where it stops (`bb138`), carrying the node `tmp`. -/
theorem down1_loop (a : Ptr) (a15 a16 x04 i88 : BitVec 32) (W P : Nat → Option Nat) (w : Array Nat)
    (tmp n N : Nat) (hn : n < 260) (hN : N < 516) (htmp : tmp ≤ N)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31) :
    ∀ d zz (H : Nat → Option Nat) (hh : Array Nat), n + 1 - zz = d → 1 ≤ zz → zz ≤ n + 1 →
      n < hh.size → Small hh n N → (∀ j, j ≤ n → H j = some hh[j]!) →
      ∃ k ≤ 5 * d + 4, ∃ H' : Nat → Option Nat, (∀ j, j ≤ n → H' j = (dres w n tmp hh zz).1[j]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb97 (BitVec.ofNat 32 zz) a a15 a16
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88
          (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb138 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) x04 i88 (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp)
          (BitVec.ofNat 32 (dres w n tmp hh zz).2))).run (St m lb ol LB H' W P) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz H hh hd hz hzn hns hs hH
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
    refine ⟨1, by omega, H, hH, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb97, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), h1, decide_true, ↓reduceIte]
  · obtain ⟨k1, hk1, hrun1⟩ := down1_child (E := E) (m := m) (lb := lb) (ol := ol) (LB := LB)
      a a15 a16 x04 i88 H W P hh w tmp n N zz hn hN hW hwlt hs hH (by omega)
    have hm := minChild_ge hh w n zz
    have hmn := (minChild_spec hh w n zz (by omega)).2.2.1
    obtain ⟨c, hc⟩ : ∃ c, minChild hh w n zz = c := ⟨_, rfl⟩
    rw [hc] at hrun1 hm hmn
    have hqc := hs c hmn
    have hHc : H c = some hh[c]! := hH c hmn
    have hWc : W hh[c]! = some w[hh[c]!]! := hW _ hqc
    have hWt : W tmp = some w[tmp]! := hW tmp htmp
    by_cases h2 : w[tmp]! < w[hh[c]!]!
    · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, by rw [hc]; exact h2⟩)]
      refine ⟨k1 + 1, by omega, H, hH, fun fuel => ?_⟩
      rw [show fuel + (k1 + 1) = fuel + 1 + k1 by omega, hrun1 (fuel + 1)]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb120, run_bind, run_pure,
        toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
        loadW_St tmp (by omega) _ hWt, toInt_signExtend_ofNat32 c (by omega),
        gepH_St c (by omega), loadH_St c (by omega) _ hHc,
        toInt_signExtend_ofNat32 hh[c]! (by omega), gepW_St hh[c]! (by omega),
        loadW_St hh[c]! (by omega) _ hWc, slt_ofNat32 w[tmp]! w[hh[c]!]! (hwlt _) (hwlt _), h2,
        decide_true, ↓reduceIte]
    · have hag : ∀ j, j ≤ n → upd H zz hh[c]! j = (hh.set! zz hh[c]!)[j]! := by
        intro j hj
        rw [getElem!_set!]
        unfold upd
        by_cases e : j = zz
        · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
        · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hH j hj]
      obtain ⟨k, hk, H', hH', hrun⟩ := ih (n + 1 - c) (by omega) c (upd H zz hh[c]!)
        (hh.set! zz hh[c]!) rfl (by omega) (by omega) (by rw [Array.size_set!]; exact hns)
        (hs.set zz _ hqc) hag
      rw [dres_yield w n tmp hh zz (by omega) (by rw [hc]; exact h2), hc]
      refine ⟨k1 + 2 + k, by omega, H', hH', fun fuel => ?_⟩
      rw [show fuel + (k1 + 2 + k) = fuel + k + 1 + 1 + k1 by omega, hrun1 (fuel + k + 1 + 1)]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb120, bb132, run_bind, run_pure,
        toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
        loadW_St tmp (by omega) _ hWt, toInt_signExtend_ofNat32 c (by omega),
        gepH_St c (by omega), loadH_St c (by omega) _ hHc,
        toInt_signExtend_ofNat32 hh[c]! (by omega), gepW_St hh[c]! (by omega),
        loadW_St hh[c]! (by omega) _ hWc, slt_ofNat32 w[tmp]! w[hh[c]!]! (hwlt _) (hwlt _), h2,
        decide_false, Bool.false_eq_true, ↓reduceIte, toInt_signExtend_ofNat32 zz (by omega),
        gepH_St zz (by omega), storeH_St zz (by omega), toNat_ofNat32 hh[c]! (by omega)]
      exact hrun fuel


/-- The loop of the second `UPHEAP` (`bb242`, `bb254`; `huffman.c:36-40`), from position `zz` to
where it stops (`bb262`), carrying the node `tmp`. -/
theorem up2_loop (a : Ptr) (a15 a16 x19 i49 : BitVec 32) (W P : Nat → Option Nat) (w : Array Nat)
    (tmp n N : Nat) (hn : n < 260) (hN : N < 516) (htmp : tmp ≤ N)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31) (hw0 : w[0]! = 0) :
    ∀ zz (H : Nat → Option Nat) (hh : Array Nat), 1 ≤ zz → zz ≤ n → n < hh.size → hh[0]! = 0 →
      Small hh n N → (∀ j, j ≤ n → H j = some hh[j]!) →
      ∃ k ≤ 2 * zz, ∃ H' : Nat → Option Nat, (∀ j, j ≤ n → H' j = (ures w tmp hh zz).1[j]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb242 (BitVec.ofNat 32 zz) a a15 a16
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x19 i49
          (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb262 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) x19 i49 (BitVec.ofNat 32 tmp)
          (BitVec.ofNat 32 (ures w tmp hh zz).2))).run (St m lb ol LB H' W P) := by
  intro zz
  induction zz using Nat.strong_induction_on with
  | _ zz ih =>
  intro H hh hz hzn hns h0 hs hH
  have hz2 : zz / 2 ≤ n := by omega
  have hq := hs (zz / 2) hz2
  have hHq : H (zz / 2) = some hh[zz / 2]! := hH _ hz2
  have hWt : W tmp = some w[tmp]! := hW tmp htmp
  have hWq : W hh[zz / 2]! = some w[hh[zz / 2]!]! := hW _ hq
  have ht1 := hwlt tmp
  have ht2 := hwlt hh[zz / 2]!
  by_cases hlt : w[tmp]! < w[hh[zz / 2]!]!
  · have hz2' : 2 ≤ zz := by
      by_contra hc
      have : zz / 2 = 0 := by omega
      rw [this, h0, hw0] at hlt
      omega
    have h0' : (hh.set! zz hh[zz / 2]!)[0]! = 0 := by
      rw [getElem!_set!, ite_of_false (by omega), h0]
    have hag : ∀ j, j ≤ n → upd H zz hh[zz / 2]! j = (hh.set! zz hh[zz / 2]!)[j]! := by
      intro j hj
      rw [getElem!_set!]
      unfold upd
      by_cases e : j = zz
      · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
      · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hH j hj]
    obtain ⟨k, hk, H', hH', hrun⟩ := ih (zz / 2) (by omega) (upd H zz hh[zz / 2]!)
      (hh.set! zz hh[zz / 2]!) (by omega) (by omega) (by rw [Array.size_set!]; exact hns) h0'
      (hs.set zz _ hq) hag
    rw [ures_yield w tmp hh zz hlt]
    refine ⟨k + 2, by omega, H', hH', fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb242, bb254, run_bind, run_pure,
      toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
      loadW_St tmp (by omega) _ hWt, run_ashr_one32 zz _ (by omega),
      toInt_signExtend_ofNat32 (zz / 2) (by omega), gepH_St (zz / 2) (by omega),
      loadH_St (zz / 2) (by omega) _ hHq, toInt_signExtend_ofNat32 hh[zz / 2]! (by omega),
      gepW_St hh[zz / 2]! (by omega), loadW_St hh[zz / 2]! (by omega) _ hWq,
      slt_ofNat32 w[tmp]! w[hh[zz / 2]!]! ht1 ht2, hlt, decide_true, ↓reduceIte,
      toInt_signExtend_ofNat32 zz (by omega), gepH_St zz (by omega), storeH_St zz (by omega),
      toNat_ofNat32 hh[zz / 2]! (by omega)]
    exact hrun fuel
  · rw [ures_done w tmp hh zz hlt]
    refine ⟨1, by omega, H, hH, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb242, run_bind,
      toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
      loadW_St tmp (by omega) _ hWt, run_ashr_one32 zz _ (by omega),
      toInt_signExtend_ofNat32 (zz / 2) (by omega), gepH_St (zz / 2) (by omega),
      loadH_St (zz / 2) (by omega) _ hHq, toInt_signExtend_ofNat32 hh[zz / 2]! (by omega),
      gepW_St hh[zz / 2]! (by omega), loadW_St hh[zz / 2]! (by omega) _ hWq,
      slt_ofNat32 w[tmp]! w[hh[zz / 2]!]! ht1 ht2, hlt, decide_false, Bool.false_eq_true]
    rfl

/-- The second `DOWNHEAP`'s choice of the smaller child (`bb151`, `bb155`, `bb157`;
`huffman.c:49-53`), when `zz` has a child. -/
theorem down2_child (a : Ptr) (a15 a16 x04 i88 i142 : BitVec 32) (H W P : Nat → Option Nat)
    (hh w : Array Nat) (tmp n N zz : Nat) (hn : n < 260) (hN : N < 516)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31)
    (hs : Small hh n N) (hH : ∀ j, j ≤ n → H j = some hh[j]!) (h2 : zz * 2 ≤ n) :
    ∃ k ≤ 3, ∀ fuel, (Step.run (step E) (fuel + k) (.bb151 (BitVec.ofNat 32 zz) a a15 a16
        (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88 i142
        (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
      (Step.run (step E) fuel (.bb174 (BitVec.ofNat 32 (minChild hh w n zz)) a a15
        a16 (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88 i142
        (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp) (BitVec.ofNat 32 zz))).run
        (St m lb ol LB H W P) := by
  have hnz : ¬ n < zz * 2 := by omega
  by_cases hlt : zz * 2 < n
  · have hq1 := hs (zz * 2 + 1) (by omega)
    have hq0 := hs (zz * 2) (by omega)
    have hH1 := hH (zz * 2 + 1) (by omega)
    have hH0 := hH (zz * 2) (by omega)
    have hW1 := hW _ hq1
    have hW0 := hW _ hq0
    refine ⟨3, le_rfl, fun fuel => ?_⟩
    rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb151, bb155, bb157, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), hnz,
      slt_ofNat32 (zz * 2) n (by omega) (by omega), hlt, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte,
      run_add_one32 (zz * 2) _ (by omega), toInt_signExtend_ofNat32 (zz * 2 + 1) (by omega),
      gepH_St (zz * 2 + 1) (by omega), loadH_St (zz * 2 + 1) (by omega) _ hH1,
      toInt_signExtend_ofNat32 hh[zz * 2 + 1]! (by omega), gepW_St hh[zz * 2 + 1]! (by omega),
      loadW_St hh[zz * 2 + 1]! (by omega) _ hW1,
      toInt_signExtend_ofNat32 (zz * 2) (by omega), gepH_St (zz * 2) (by omega),
      loadH_St (zz * 2) (by omega) _ hH0,
      toInt_signExtend_ofNat32 hh[zz * 2]! (by omega), gepW_St hh[zz * 2]! (by omega),
      loadW_St hh[zz * 2]! (by omega) _ hW0,
      slt_ofNat32 w[hh[zz * 2 + 1]!]! w[hh[zz * 2]!]! (hwlt _) (hwlt _)]
    unfold minChild
    by_cases hc : w[hh[zz * 2 + 1]!]! < w[hh[zz * 2]!]!
    · simp only [hc, hlt, and_self, decide_true, ↓reduceIte]
    · simp only [hc, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true]
  · refine ⟨2, by omega, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb151, bb155, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), hnz,
      slt_ofNat32 (zz * 2) n (by omega) (by omega), hlt, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    unfold minChild
    simp only [hlt, false_and, ↓reduceIte]

/-- The loop of the second `DOWNHEAP` (`bb151`-`bb186`; `huffman.c:47-57`), from position `zz` to
where it stops (`bb192`), carrying the node `tmp`. -/
theorem down2_loop (a : Ptr) (a15 a16 x04 i88 i142 : BitVec 32) (W P : Nat → Option Nat) (w : Array Nat)
    (tmp n N : Nat) (hn : n < 260) (hN : N < 516) (htmp : tmp ≤ N)
    (hW : ∀ j, j ≤ N → W j = some w[j]!) (hwlt : ∀ j : Nat, w[j]! < 2 ^ 31) :
    ∀ d zz (H : Nat → Option Nat) (hh : Array Nat), n + 1 - zz = d → 1 ≤ zz → zz ≤ n + 1 →
      n < hh.size → Small hh n N → (∀ j, j ≤ n → H j = some hh[j]!) →
      ∃ k ≤ 5 * d + 4, ∃ H' : Nat → Option Nat, (∀ j, j ≤ n → H' j = (dres w n tmp hh zz).1[j]!) ∧
        ∀ fuel, (Step.run (step E) (fuel + k) (.bb151 (BitVec.ofNat 32 zz) a a15 a16
          (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0) x04 i88 i142
          (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp))).run (St m lb ol LB H W P) =
        (Step.run (step E) fuel (.bb192 a a15 a16 (.mem m.size 0) (.mem (m.size + 1) 0)
          (.mem (m.size + 2) 0) x04 i88 i142 (BitVec.ofNat 32 n) (BitVec.ofNat 32 tmp)
          (BitVec.ofNat 32 (dres w n tmp hh zz).2))).run (St m lb ol LB H' W P) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz H hh hd hz hzn hns hs hH
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
    refine ⟨1, by omega, H, hH, fun fuel => ?_⟩
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb151, run_bind, run_pure, run_shl_one32,
      slt_ofNat32 n (zz * 2) (by omega) (by omega), h1, decide_true, ↓reduceIte]
  · obtain ⟨k1, hk1, hrun1⟩ := down2_child (E := E) (m := m) (lb := lb) (ol := ol) (LB := LB)
      a a15 a16 x04 i88 i142 H W P hh w tmp n N zz hn hN hW hwlt hs hH (by omega)
    have hm := minChild_ge hh w n zz
    have hmn := (minChild_spec hh w n zz (by omega)).2.2.1
    obtain ⟨c, hc⟩ : ∃ c, minChild hh w n zz = c := ⟨_, rfl⟩
    rw [hc] at hrun1 hm hmn
    have hqc := hs c hmn
    have hHc : H c = some hh[c]! := hH c hmn
    have hWc : W hh[c]! = some w[hh[c]!]! := hW _ hqc
    have hWt : W tmp = some w[tmp]! := hW tmp htmp
    by_cases h2 : w[tmp]! < w[hh[c]!]!
    · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, by rw [hc]; exact h2⟩)]
      refine ⟨k1 + 1, by omega, H, hH, fun fuel => ?_⟩
      rw [show fuel + (k1 + 1) = fuel + 1 + k1 by omega, hrun1 (fuel + 1)]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb174, run_bind, run_pure,
        toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
        loadW_St tmp (by omega) _ hWt, toInt_signExtend_ofNat32 c (by omega),
        gepH_St c (by omega), loadH_St c (by omega) _ hHc,
        toInt_signExtend_ofNat32 hh[c]! (by omega), gepW_St hh[c]! (by omega),
        loadW_St hh[c]! (by omega) _ hWc, slt_ofNat32 w[tmp]! w[hh[c]!]! (hwlt _) (hwlt _), h2,
        decide_true, ↓reduceIte]
    · have hag : ∀ j, j ≤ n → upd H zz hh[c]! j = (hh.set! zz hh[c]!)[j]! := by
        intro j hj
        rw [getElem!_set!]
        unfold upd
        by_cases e : j = zz
        · rw [ite_pos e, ite_of_true ⟨e.symm, by omega⟩]
        · rw [ite_neg e, ite_of_false (fun h => e h.1.symm), hH j hj]
      obtain ⟨k, hk, H', hH', hrun⟩ := ih (n + 1 - c) (by omega) c (upd H zz hh[c]!)
        (hh.set! zz hh[c]!) rfl (by omega) (by omega) (by rw [Array.size_set!]; exact hns)
        (hs.set zz _ hqc) hag
      rw [dres_yield w n tmp hh zz (by omega) (by rw [hc]; exact h2), hc]
      refine ⟨k1 + 2 + k, by omega, H', hH', fun fuel => ?_⟩
      rw [show fuel + (k1 + 2 + k) = fuel + k + 1 + 1 + k1 by omega, hrun1 (fuel + k + 1 + 1)]
      simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, Bits.run_select, run_bind, run_step_succ, step, bb174, bb186, run_bind, run_pure,
        toInt_signExtend_ofNat32 tmp (by omega), gepW_St tmp (by omega),
        loadW_St tmp (by omega) _ hWt, toInt_signExtend_ofNat32 c (by omega),
        gepH_St c (by omega), loadH_St c (by omega) _ hHc,
        toInt_signExtend_ofNat32 hh[c]! (by omega), gepW_St hh[c]! (by omega),
        loadW_St hh[c]! (by omega) _ hWc, slt_ofNat32 w[tmp]! w[hh[c]!]! (hwlt _) (hwlt _), h2,
        decide_false, Bool.false_eq_true, ↓reduceIte, toInt_signExtend_ofNat32 zz (by omega),
        gepH_St zz (by omega), storeH_St zz (by omega), toNat_ofNat32 hh[c]! (by omega)]
      exact hrun fuel

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
