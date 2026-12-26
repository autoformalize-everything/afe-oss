import fn.fallbackSimpleSort.Words

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge

section
variable {E : Env} {m : Mem} {bf be : Nat} {of oe : Obj} {hi : Int} {N : Nat}

theorem inner1 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31)
    (i : Int) (hi0 : lo ≤ i) (hi1 : i ≤ hi - 1) (tmp ec : BitVec 32) :
    ∀ (n : Nat) (j : Int) (bs : Array Byte), (hi + 1 - j).toNat = n → i + 1 ≤ j → j ≤ hi + 1 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k j' bs', i + 1 ≤ j' ∧ j' ≤ hi + 1 ∧ bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧
        Out of.bytes bs' lo hi ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb62 (BitVec.ofInt 32 j) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
              (BitVec.ofInt 32 hi) (BitVec.ofInt 32 i) tmp ec)).run (fm m bf of bs) =
          (Step.run (step E) fuel (.bb83 (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
              (BitVec.ofInt 32 hi) (BitVec.ofInt 32 i) tmp (BitVec.ofInt 32 j'))).run
            (fm m bf of bs') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j bs hn hj0 hj1 hs hw ho
  have hsz := h.f_size
  by_cases hj : j ≤ hi
  · -- `j <= hi`: load `fmap[j]` and `eclass[fmap[j]]`
    obtain ⟨w, hwv, hwN⟩ := hw j (by omega) hj
    have hN := h.N_le
    obtain ⟨e, he⟩ := load_e h bs w.toNat hwN
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    have x1 := toInt_signExtend_ofInt32 j (by omega) (by omega)
    have g1 := gep_f h bs hs j (by omega) hj
    have l1 := load_f h bs hs j (by omega) hj w hwv
    have x2 := toInt_setWidth_lt w
    have g2 := gep_e h bs w.toNat hwN
    cases hc : e.ult ec with
    | false =>
      refine ⟨2, j, bs, hj0, hj1, hs, hw, ho, fun fuel => ?_⟩
      rw [show fuel + 2 = fuel + 1 + 1 by rfl]
      simp only [run_step_succ, step, bb62, bb64, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_true hj, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he, hc,
        Bool.false_eq_true]
    | true =>
      have s1 := run_sub_ofInt32 j 1 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have x3 := toInt_signExtend_ofInt32 (j - 1) (by omega) (by omega)
      have g3 := gep_f h bs hs (j - 1) (by omega) (by omega)
      have st := store_f h bs hs (j - 1) (by omega) (by omega) w
      obtain ⟨hw', ho'⟩ := win_store (bs0 := of.bytes) (hi := hi) hs (by omega) hw ho (j - 1) h0
        (by omega) (by omega) w hwN
      have hs' : (writeBytes bs (4 * (j - 1).toNat) (encode 32 w)).size = of.bytes.size := by
        rw [writeBytes_size]; exact hs
      have a1 := run_add_ofInt32 j 1
        (fm m bf of (writeBytes bs (4 * (j - 1).toNat) (encode 32 w))) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k, j', bs', hj0', hj1', hs'', hw'', ho'', hrun⟩ :=
        ih (hi + 1 - (j + 1)).toNat (by omega) (j + 1) _ rfl (by omega) (by omega) hs' hw' ho'
      refine ⟨k + 3, j', bs', hj0', hj1', hs'', hw'', ho'', fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb62, bb64, bb74, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_true hj, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he, hc,
        one32, s1, x3, g3, st, a1]
      exact hrun fuel
  · -- `j = hi + 1`: the loop ends
    refine ⟨1, j, bs, hj0, hj1, hs, hw, ho, fun fuel => ?_⟩
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    simp only [run_step_succ, step, bb62, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem outer1 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31) :
    ∀ (n : Nat) (i : Int) (bs : Array Byte), (i - lo + 1).toNat = n → lo - 1 ≤ i → i ≤ hi - 1 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k bs', bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧ Out of.bytes bs' lo hi ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb52 (BitVec.ofInt 32 i) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
              (BitVec.ofInt 32 hi))).run (fm m bf of bs) = .ok ((), fm m bf of bs') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i bs hn hi0 hi1 hs hw ho
  have hsz := h.f_size
  have c1 := sle_ofInt32 lo i (by omega) (by omega) (by omega) (by omega)
  by_cases hli : lo ≤ i
  · obtain ⟨t, htv, htN⟩ := hw i hli (by omega)
    have hN := h.N_le
    obtain ⟨e, he⟩ := load_e h bs t.toNat htN
    have x1 := toInt_signExtend_ofInt32 i (by omega) (by omega)
    have g1 := gep_f h bs hs i (by omega) (by omega)
    have l1 := load_f h bs hs i (by omega) (by omega) t htv
    have x2 := toInt_signExtend_lt t (by omega)
    have g2 := gep_e h bs t.toNat htN
    have a1 := run_add_ofInt32 i 1 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨k1, j', bs1, hj0, hj1, hs1, hw1, ho1, hrun1⟩ :=
      inner1 (E := E) h lo h0 hhi i hli (by omega) t e _ (i + 1) bs rfl (by omega) (by omega)
        hs hw ho
    have s1 := run_sub_ofInt32 j' 1 (fm m bf of bs1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have x3 := toInt_signExtend_ofInt32 (j' - 1) (by omega) (by omega)
    have g3 := gep_f h bs1 hs1 (j' - 1) (by omega) (by omega)
    have st := store_f h bs1 hs1 (j' - 1) (by omega) (by omega) t
    obtain ⟨hw2, ho2⟩ := win_store (bs0 := of.bytes) (hi := hi) hs1 (by omega) hw1 ho1 (j' - 1)
      h0 (by omega) (by omega) t htN
    have hs2 : (writeBytes bs1 (4 * (j' - 1).toNat) (encode 32 t)).size = of.bytes.size := by
      rw [writeBytes_size]; exact hs1
    have a2 := run_add_ofInt32 i (-1)
      (fm m bf of (writeBytes bs1 (4 * (j' - 1).toNat) (encode 32 t))) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨k2, bs', hs', hw', ho', hrun2⟩ :=
      ih (i + -1 - lo + 1).toNat (by omega) (i + -1) _ rfl (by omega) (by omega) hs2 hw2 ho2
    refine ⟨k2 + 1 + k1 + 2, bs', hs', hw', ho', fun fuel => ?_⟩
    rw [show fuel + (k2 + 1 + k1 + 2) = fuel + k2 + 1 + k1 + 1 + 1 by omega]
    simp only [run_step_succ, step, bb52, bb54, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hli, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he,
      one32, a1]
    rw [hrun1]
    simp only [run_step_succ, step, bb83, run_bind, bits_simp, run_pure,
      Bits.run_index, one32, s1, x3, g3, st, a2]
    exact hrun2 fuel
  · refine ⟨2, bs, hs, hw, ho, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb52, bb89, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hli, Bool.false_eq_true, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.fallbackSimpleSort
