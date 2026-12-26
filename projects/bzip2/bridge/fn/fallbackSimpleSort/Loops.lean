import fn.fallbackSimpleSort.Exact

/-!
# `fallbackSimpleSort`: the two insertion passes

One lemma per loop of `blocksort.c:42-58`, each by induction on the iterations left, from the
loop head to its exit, in the memories `fm m bf of bs` of `Words.lean`:

* `inner4`, `inner1`: the inner loops (`blocksort.c:46-47`, `:55-56`), from `bb22` / `bb62` with
  `j` to `bb43` / `bb83` with the `j'` at which they stop, in at most `3 * n + 1` blocks for
  `n = hi + gap - j`;
* `outer4`, `outer1`: the outer loops (`blocksort.c:43-49`, `:52-58`), from `bb12` / `bb52` with
  `i` to the return (`outer4` goes on through `bb50` into the gap-1 pass).

`Shifted` identifies the inner loops' output and stopping index. The outer loops
track the remaining insertions with `pass`, for every pair of arrays the input holds.

Each keeps `Win` (words `lo .. hi` hold values below `N`) and `Out` (no byte outside them
changes): a store writes either `fmap[j]`, read from the window, or `tmp = fmap[i]`. The
conditions `lo ≤ j - gap` and `j ≤ hi` keep every index of a `getelementptr` in `[0, hi]`, and
`hi + 4 < 2 ^ 31` keeps `j + 4` and `i + 4` from overflowing.
-/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge

section
variable {E : Env} {m : Mem} {bf be : Nat} {of oe : Obj} {hi : Int} {N : Nat}

theorem inner1 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31)
    (i : Int) (hi0 : lo ≤ i) (hi1 : i ≤ hi - 1) (tmp ec : BitVec 32) :
    ∀ (n : Nat) (j : Int) (bs : Array Byte), (hi + 1 - j).toNat = n → i + 1 ≤ j → j ≤ hi + 1 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k j' bs', k ≤ 3 * n + 1 ∧ i + 1 ≤ j' ∧ j' ≤ hi + 1 ∧ bs'.size = of.bytes.size ∧
        Win bs' lo hi N ∧
        Out of.bytes bs' lo hi ∧
        Shifted bs bs' oe.bytes lo hi N 1 ec j j' ∧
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
    obtain ⟨e, hev, he⟩ := load_e h bs w.toNat hwN
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    have x1 := toInt_signExtend_ofInt32 j (by omega) (by omega)
    have g1 := gep_f h bs hs j (by omega) hj
    have l1 := load_f h bs hs j (by omega) hj w hwv
    have x2 := toInt_setWidth_lt w
    have g2 := gep_e h bs w.toNat hwN
    cases hc : e.ult ec with
    | false =>
      refine ⟨2, j, bs, by omega, hj0, hj1, hs, hw, ho,
        Shifted.stop (by omega) hj (by omega) hwv hwN hev hc, fun fuel => ?_⟩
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
      obtain ⟨k, j', bs', hk, hj0', hj1', hs'', hw'', ho'', hshift, hrun⟩ :=
        ih (hi + 1 - (j + 1)).toNat (by omega) (j + 1) _ rfl (by omega) (by omega) hs' hw' ho'
      refine ⟨k + 3, j', bs', by omega, hj0', hj1', hs'', hw'', ho'',
        Shifted.next (by omega) h0 (by omega) hj hwv hwN hev hc hshift, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb62, bb64, bb74, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_true hj, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he, hc,
        one32, s1, x3, g3, st, a1]
      exact hrun fuel
  · -- `j = hi + 1`: the loop ends
    refine ⟨1, j, bs, by omega, hj0, hj1, hs, hw, ho,
      Shifted.past (by omega) (by omega), fun fuel => ?_⟩
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    simp only [run_step_succ, step, bb62, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem outer1 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31)
    (D : Nat) (hD : hi - lo + 1 ≤ D) :
    ∀ (n : Nat) (i : Int) (bs : Array Byte), (i - lo + 1).toNat = n → lo - 1 ≤ i → i ≤ hi - 1 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k bs', k ≤ n * (3 * D + 4) + 2 ∧ bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧
        Out of.bytes bs' lo hi ∧
        (∀ p eclass, Holds bs lo hi p → Holds oe.bytes 0 (N - 1 : Int) eclass →
          Holds bs' lo hi (pass eclass lo.toNat hi.toNat 1 n p)) ∧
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
    obtain ⟨e, hev, he⟩ := load_e h bs t.toNat htN
    have x1 := toInt_signExtend_ofInt32 i (by omega) (by omega)
    have g1 := gep_f h bs hs i (by omega) (by omega)
    have l1 := load_f h bs hs i (by omega) (by omega) t htv
    have x2 := toInt_signExtend_lt t (by omega)
    have g2 := gep_e h bs t.toNat htN
    have a1 := run_add_ofInt32 i 1 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨k1, j', bs1, hk1, hj0, hj1, hs1, hw1, ho1, hshift, hrun1⟩ :=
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
    obtain ⟨k2, bs', hk2, hs', hw', ho', hpass, hrun2⟩ :=
      ih (i + -1 - lo + 1).toNat (by omega) (i + -1) _ rfl (by omega) (by omega) hs2 hw2 ho2
    have hn1 : (i + -1 - lo + 1).toNat + 1 = n := by omega
    have hm : ((i + -1 - lo + 1).toNat + 1) * (3 * D + 4) =
        (i + -1 - lo + 1).toNat * (3 * D + 4) + (3 * D + 4) := Nat.succ_mul _ _
    rw [hn1] at hm
    refine ⟨k2 + 1 + k1 + 2, bs', by omega, hs', hw', ho', ?_, fun fuel => ?_⟩
    · intro p eclass hp heclass
      have hi' : lo.toNat + (i + -1 - lo + 1).toNat = i.toNat := by omega
      rw [← hn1, pass, hi']
      exact hpass _ _ (hshift.insert (by omega) h0 hli (by omega) htv htN hev hp heclass) heclass
    rw [show fuel + (k2 + 1 + k1 + 2) = fuel + k2 + 1 + k1 + 1 + 1 by omega]
    simp only [run_step_succ, step, bb52, bb54, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hli, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he,
      one32, a1]
    rw [hrun1]
    simp only [run_step_succ, step, bb83, run_bind, bits_simp, run_pure,
      Bits.run_index, one32, s1, x3, g3, st, a2]
    exact hrun2 fuel
  · refine ⟨2, bs, by omega, hs, hw, ho, ?_, fun fuel => ?_⟩
    · rw [show n = 0 by omega]
      exact fun _ _ hp _ => hp
    simp only [run_step_succ, step, bb52, bb89, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hli, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem inner4 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31)
    (i : Int) (hi0 : lo ≤ i) (hi1 : i ≤ hi - 4) (tmp ec : BitVec 32) :
    ∀ (n : Nat) (j : Int) (bs : Array Byte), (hi + 4 - j).toNat = n → i + 4 ≤ j → j ≤ hi + 4 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k j' bs', k ≤ 3 * n + 1 ∧ i + 4 ≤ j' ∧ j' ≤ hi + 4 ∧ bs'.size = of.bytes.size ∧
        Win bs' lo hi N ∧
        Out of.bytes bs' lo hi ∧
        Shifted bs bs' oe.bytes lo hi N 4 ec j j' ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb22 (BitVec.ofInt 32 j) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
              (BitVec.ofInt 32 hi) (BitVec.ofInt 32 i) tmp ec)).run (fm m bf of bs) =
          (Step.run (step E) fuel (.bb43 (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
              (BitVec.ofInt 32 hi) (BitVec.ofInt 32 i) tmp (BitVec.ofInt 32 j'))).run
            (fm m bf of bs') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j bs hn hj0 hj1 hs hw ho
  have hsz := h.f_size
  by_cases hj : j ≤ hi
  · obtain ⟨w, hwv, hwN⟩ := hw j (by omega) hj
    have hN := h.N_le
    obtain ⟨e, hev, he⟩ := load_e h bs w.toNat hwN
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    have x1 := toInt_signExtend_ofInt32 j (by omega) (by omega)
    have g1 := gep_f h bs hs j (by omega) hj
    have l1 := load_f h bs hs j (by omega) hj w hwv
    have x2 := toInt_setWidth_lt w
    have g2 := gep_e h bs w.toNat hwN
    cases hc : e.ult ec with
    | false =>
      refine ⟨2, j, bs, by omega, hj0, hj1, hs, hw, ho,
        Shifted.stop (by omega) hj (by omega) hwv hwN hev hc, fun fuel => ?_⟩
      rw [show fuel + 2 = fuel + 1 + 1 by rfl]
      simp only [run_step_succ, step, bb22, bb24, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_true hj, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he, hc,
        Bool.false_eq_true]
    | true =>
      have s1 := run_sub_ofInt32 j 4 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have x3 := toInt_signExtend_ofInt32 (j - 4) (by omega) (by omega)
      have g3 := gep_f h bs hs (j - 4) (by omega) (by omega)
      have st := store_f h bs hs (j - 4) (by omega) (by omega) w
      obtain ⟨hw', ho'⟩ := win_store (bs0 := of.bytes) (hi := hi) hs (by omega) hw ho (j - 4) h0
        (by omega) (by omega) w hwN
      have hs' : (writeBytes bs (4 * (j - 4).toNat) (encode 32 w)).size = of.bytes.size := by
        rw [writeBytes_size]; exact hs
      have a1 := run_add_ofInt32 j 4
        (fm m bf of (writeBytes bs (4 * (j - 4).toNat) (encode 32 w))) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k, j', bs', hk, hj0', hj1', hs'', hw'', ho'', hshift, hrun⟩ :=
        ih (hi + 4 - (j + 4)).toNat (by omega) (j + 4) _ rfl (by omega) (by omega) hs' hw' ho'
      refine ⟨k + 3, j', bs', by omega, hj0', hj1', hs'', hw'', ho'',
        Shifted.next (by omega) h0 (by omega) hj hwv hwN hev hc hshift, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb22, bb24, bb34, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_true hj, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he, hc,
        four32, s1, x3, g3, st, a1]
      exact hrun fuel
  · refine ⟨1, j, bs, by omega, hj0, hj1, hs, hw, ho,
      Shifted.past (by omega) (by omega), fun fuel => ?_⟩
    have c1 := sle_ofInt32 j hi (by omega) (by omega) (by omega) (by omega)
    simp only [run_step_succ, step, bb22, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem outer4 (h : Hyps m bf be of oe hi N) (lo : Int) (h0 : 0 ≤ lo) (hhi : hi + 4 < 2 ^ 31)
    (hlo : lo ≤ hi) (D : Nat) (hD : hi - lo + 1 ≤ D) :
    ∀ (n : Nat) (i : Int) (bs : Array Byte), (i - lo + 1).toNat = n → lo - 1 ≤ i → i ≤ hi - 4 →
      bs.size = of.bytes.size → Win bs lo hi N → Out of.bytes bs lo hi →
      ∃ k bs', k ≤ n * (3 * D + 4) + D * (3 * D + 4) + 4 ∧ bs'.size = of.bytes.size ∧
        Win bs' lo hi N ∧ Out of.bytes bs' lo hi ∧
        (∀ p eclass, Holds bs lo hi p → Holds oe.bytes 0 (N - 1 : Int) eclass →
          Holds bs' lo hi (pass eclass lo.toNat hi.toNat 1 (hi.toNat - lo.toNat)
              (pass eclass lo.toNat hi.toNat 4 n p))) ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb12 (BitVec.ofInt 32 i) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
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
    obtain ⟨e, hev, he⟩ := load_e h bs t.toNat htN
    have x1 := toInt_signExtend_ofInt32 i (by omega) (by omega)
    have g1 := gep_f h bs hs i (by omega) (by omega)
    have l1 := load_f h bs hs i (by omega) (by omega) t htv
    have x2 := toInt_signExtend_lt t (by omega)
    have g2 := gep_e h bs t.toNat htN
    have a1 := run_add_ofInt32 i 4 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨k1, j', bs1, hk1, hj0, hj1, hs1, hw1, ho1, hshift, hrun1⟩ :=
      inner4 (E := E) h lo h0 hhi i hli (by omega) t e _ (i + 4) bs rfl (by omega) (by omega)
        hs hw ho
    have s1 := run_sub_ofInt32 j' 4 (fm m bf of bs1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have x3 := toInt_signExtend_ofInt32 (j' - 4) (by omega) (by omega)
    have g3 := gep_f h bs1 hs1 (j' - 4) (by omega) (by omega)
    have st := store_f h bs1 hs1 (j' - 4) (by omega) (by omega) t
    obtain ⟨hw2, ho2⟩ := win_store (bs0 := of.bytes) (hi := hi) hs1 (by omega) hw1 ho1 (j' - 4)
      h0 (by omega) (by omega) t htN
    have hs2 : (writeBytes bs1 (4 * (j' - 4).toNat) (encode 32 t)).size = of.bytes.size := by
      rw [writeBytes_size]; exact hs1
    have a2 := run_add_ofInt32 i (-1)
      (fm m bf of (writeBytes bs1 (4 * (j' - 4).toNat) (encode 32 t))) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨k2, bs', hk2, hs', hw', ho', hpass, hrun2⟩ :=
      ih (i + -1 - lo + 1).toNat (by omega) (i + -1) _ rfl (by omega) (by omega) hs2 hw2 ho2
    have hn1 : (i + -1 - lo + 1).toNat + 1 = n := by omega
    have hm : ((i + -1 - lo + 1).toNat + 1) * (3 * D + 4) =
        (i + -1 - lo + 1).toNat * (3 * D + 4) + (3 * D + 4) := Nat.succ_mul _ _
    rw [hn1] at hm
    refine ⟨k2 + 1 + k1 + 2, bs', by omega, hs', hw', ho', ?_, fun fuel => ?_⟩
    · intro p eclass hp heclass
      have hi' : lo.toNat + (i + -1 - lo + 1).toNat = i.toNat := by omega
      rw [← hn1, pass, hi']
      exact hpass _ _ (hshift.insert (by omega) h0 hli (by omega) htv htN hev hp heclass) heclass
    rw [show fuel + (k2 + 1 + k1 + 2) = fuel + k2 + 1 + k1 + 1 + 1 by omega]
    simp only [run_step_succ, step, bb12, bb14, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hli, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, x2, g2, he,
      four32, a1]
    rw [hrun1]
    simp only [run_step_succ, step, bb43, run_bind, bits_simp, run_pure,
      Bits.run_index, four32, s1, x3, g3, st, a2]
    exact hrun2 fuel
  · -- the gap-4 pass ends; `bb50` starts the gap-1 pass at `hi - 1`
    have s1 := run_sub_ofInt32 hi 1 (fm m bf of bs) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    obtain ⟨k, bs', hk, hs', hw', ho', hpass, hrun⟩ :=
      outer1 (E := E) h lo h0 hhi D hD _ (hi - 1) bs rfl (by omega) (by omega) hs hw ho
    have hm := Nat.mul_le_mul_right (3 * D + 4) (show (hi - 1 - lo + 1).toNat ≤ D by omega)
    refine ⟨k + 2, bs', by omega, hs', hw', ho', ?_, fun fuel => ?_⟩
    · rw [show n = 0 by omega,
        show hi.toNat - lo.toNat = (hi - 1 - lo + 1).toNat by omega]
      exact hpass
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
    simp only [run_step_succ, step, bb12, bb50, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hli, Bool.false_eq_true, ↓reduceIte, run_pure, one32, s1]
    exact hrun fuel

end

end Bzip2.Bridge.Fn.fallbackSimpleSort
