import fn.fallbackQSort3.Oracle

/-!
# `fallbackQSort3`: the three-way partition (`blocksort.c:132-160`)

The partition of a popped range `[lo, hi]` around the pivot value `med`, in the memories
`fm M bf of bs` of `State.lean` (`M` is any memory meeting `Hyps`; in a run it is
`stk E m L H`). The four indices are `ltLo ≤ unLo ≤ unHi + 1 ≤ gtHi + 1`, all in `[lo, hi + 1]`.

* `scanLo`: the first inner loop (`blocksort.c:136-146`; blocks `bb77` to `bb107`);
* `scanHi`: the second (`blocksort.c:147-157`; blocks `bb108` to `bb136`);
* `part`: the outer loop (`blocksort.c:135-160`; `bb76` and `bb138`, `bb141`), up to `bb154`.

Each also does to the words of `fmap` what the Oracle's loop does to its array (`scanLo`,
`scanHi`, `partLoop` and `swapBlock`, `Oracle.lean`): for any arrays `p` and `eclass` that the
memory holds (`fallbackSimpleSort.Holds`), the words after the run are held by the Oracle's
result, and the indices at which the loops stop are the Oracle's.

Each keeps `Win` and `Out` on the whole bucket `[loSt, hiSt]` (`Hyps`' `hi` is `hiSt`): every
store is half of a swap of two words of `[lo, hi]` (`swp_win`).

For termination of the outer loop of `fallbackQSort3`, `part` also proves that some word
equal to the pivot was moved to an end (`lo < ltLo ∨ gtHi < hi`). `Piv` is its invariant: the
pivot was read from a word of `[lo, hi]` (`blocksort.c:128-130`), and as long as no equal word
has been moved to an end, a word equal to it is still in `[unLo, unHi]`. The same bookkeeping
shows that the final swap (`blocksort.c:159`) is of two different words, `unLo < unHi`, so that
the partition ends with `unHi = unLo - 1` (the `AssertD` of `blocksort.c:162`).
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback
open fallbackSimpleSort (fm Win Out Hyps Holds)

/-- The partition's invariant about the pivot `med`: an equal word has been moved to an end, or
one is still in `[unLo, unHi]`. -/
def Piv (eb bs : Array Byte) (med : BitVec 32) (lo hi ltLo gtHi unLo unHi : Int) : Prop :=
  lo < ltLo ∨ gtHi < hi ∨ ∃ j, unLo ≤ j ∧ j ≤ unHi ∧ EC eb bs j med

section
variable {E : Env} {M : Mem} {bf be : Nat} {of oe : Obj} {hiSt : Int} {N : Nat}

/-- `eclass[x]`, for `x < N`, with its value. -/
theorem load_e' (h : Hyps M bf be of oe hiSt N) (bs : Array Byte) (x : Nat) (hx : x < N)
    (c : BitVec 32) (hc : readBytes oe.bytes (4 * x) 4 = encode 32 c) :
    (load 32 (.mem be ((x : Int) * 4)) 4).run (fm M bf of bs) =
      .ok (Bits.ofBitVec c, fm M bf of bs) := by
  have := h.e_size
  apply run_load (fallbackSimpleSort.fm_e h bs) h.e_live (by omega) (by simp; omega) (by omega)
  rw [show ((x : Int) * 4).toNat = 4 * x by omega, show 32 / 8 = 4 by rfl, hc,
    fallbackSimpleSort.decode_encode32]

/-- What the partition needs of a word of the window: it is below `N`, and the `eclass` word it
points to is defined and below `2 ^ 31`. -/
theorem word_at (h : Hyps M bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    {bs : Array Byte} {loSt : Int} (hw : Win bs loSt hiSt N) (j : Int) (hj0 : loSt ≤ j)
    (hj1 : j ≤ hiSt) :
    ∃ w c : BitVec 32, FW bs j w ∧ w.toNat < N ∧ readBytes oe.bytes (4 * w.toNat) 4 = encode 32 c ∧
      c.toNat < 2 ^ 31 := by
  obtain ⟨w, hwv, hwN⟩ := hw j hj0 hj1
  obtain ⟨c, hc⟩ := h.e_words w.toNat hwN
  exact ⟨w, c, hwv, hwN, hc, he _ hwN c hc⟩

/-- **The first inner loop** (`blocksort.c:136-146`): from `bb77` with `ltLo ≤ unLo ≤ unHi + 1`
to `bb108` (through `bb107`), with the `ltLo'` and `unLo'` at which it stops. If it stops with
`unLo' ≤ unHi`, word `unLo'` is above the pivot (`n > 0`, `blocksort.c:144`). -/
theorem scanLo (h : Hyps M bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (loSt lo hi gtHi unHi : Int) (h0 : 0 ≤ loSt) (hl : loSt ≤ lo) (hh : hi ≤ hiSt)
    (h30 : hiSt < 2 ^ 30) (hu : unHi ≤ hi) (hg : unHi ≤ gtHi) (hg' : gtHi ≤ hi)
    (med : BitVec 32) (hmed : med.toNat < 2 ^ 31)
    (fp ep : Ptr) (hfp : fp = .mem bf 0) (hep : ep = .mem be 0) (pi pj : Ptr)
    (a33 a36 a39 a46 : Bits 32) :
    ∀ (n : Nat) (ltLo unLo : Int) (bs : Array Byte), (unHi + 1 - unLo).toNat = n → lo ≤ ltLo →
      ltLo ≤ unLo → unLo ≤ unHi + 1 → bs.size = of.bytes.size → Win bs loSt hiSt N →
      Out of.bytes bs loSt hiSt → Piv oe.bytes bs med lo hi ltLo gtHi unLo unHi →
      ∃ k ltLo' unLo' bs', ltLo ≤ ltLo' ∧ ltLo' ≤ unLo' ∧ unLo ≤ unLo' ∧ unLo' ≤ unHi + 1 ∧
        bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        Piv oe.bytes bs' med lo hi ltLo' gtHi unLo' unHi ∧
        (unLo' ≤ unHi → ∃ c, EC oe.bytes bs' unLo' c ∧ med.toNat < c.toNat) ∧
        (∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
          Partition.scanLo p eclass med.toNat unHi unLo.toNat ltLo.toNat =
            (p', unLo'.toNat, ltLo'.toNat) ∧ Holds bs' loSt hiSt p') ∧
        k ≤ 4 * (unLo' - unLo).toNat + 4 ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb77 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) fp ep pi pj a33 a36 a39 a46 med
              (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi))).run (fm M bf of bs) =
          (Step.run (step E) fuel
            (.bb108 (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi) fp ep pi pj a33 a36 a39 a46 med
              (BitVec.ofInt 32 ltLo') (BitVec.ofInt 32 unLo'))).run (fm M bf of bs') := by
  subst hfp hep
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ltLo unLo bs hn hl0 hl1 hu1 hs hw ho hp
  have hsz := h.f_size
  have c1 := slt_ofInt32 unHi unLo (by omega) (by omega) (by omega) (by omega)
  by_cases hc : unHi < unLo
  · -- `unLo > unHi`: the loop ends (`blocksort.c:137`)
    refine ⟨2, ltLo, unLo, bs, le_refl _, hl1, le_refl _, hu1, hs, hw, ho, hp,
      fun h' => absurd h' (by omega),
      fun p eclass hq _ => ⟨p, by rw [scanLo_step, ite_eq_left (by omega)], hq⟩,
      by omega, fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by rfl]
    simp only [run_step_succ, step, bb77, bb107, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hc, ↓reduceIte, run_pure]
  · obtain ⟨w, c, hwv, hwN, hcv, hc31⟩ := word_at h he hw unLo (by omega) (by omega)
    have x1 := toInt_sext unLo (by omega) (by omega)
    have g1 := fallbackSimpleSort.gep_f h bs hs unLo (by omega) (by omega)
    have l1 := fallbackSimpleSort.load_f h bs hs unLo (by omega) (by omega) w hwv
    have x2 := fallbackSimpleSort.toInt_setWidth_lt w
    have g2 := fallbackSimpleSort.gep_e h bs w.toNat hwN
    have l2 := load_e' h bs w.toNat hwN c hcv
    have s1 : (sub true false (Bits.ofBitVec c) (Bits.ofBitVec med)).run (fm M bf of bs) =
        .ok (Bits.ofBitVec (c - med), fm M bf of bs) :=
      run_sub_nsw (by rw [ssubOverflow_lt c med hc31 hmed]; simp)
    have hEC : EC oe.bytes bs unLo c := ⟨w, hwv, hcv⟩
    by_cases hcm : c = med
    · -- equal to the pivot: `fswap (fmap[unLo], fmap[ltLo]); ltLo++; unLo++`
      subst hcm
      obtain ⟨w2, hw2v, hw2N⟩ := hw ltLo (by omega) (by omega)
      have x3 := toInt_sext ltLo (by omega) (by omega)
      have g3 := fallbackSimpleSort.gep_f h bs hs ltLo (by omega) (by omega)
      have l3 := fallbackSimpleSort.load_f h bs hs ltLo (by omega) (by omega) w2 hw2v
      have st1 := fallbackSimpleSort.store_f h bs hs unLo (by omega) (by omega) w2
      have hs1 : (writeBytes bs (4 * unLo.toNat) (encode 32 w2)).size = of.bytes.size := by
        rw [fallbackSimpleSort.writeBytes_size]; exact hs
      have g4 := fallbackSimpleSort.gep_f h _ hs1 ltLo (by omega) (by omega)
      have st2 := fallbackSimpleSort.store_f h _ hs1 ltLo (by omega) (by omega) w
      obtain ⟨hs', hw', ho'⟩ := swp_win hs (by omega) hw ho h0 unLo ltLo (by omega) (by omega)
        (by omega) (by omega) w w2 hwN hw2N
      have a1 := run_add_ofInt ltLo 1 (fm M bf of (swp bs unLo ltLo w w2)) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have a2 := run_add_ofInt unLo 1 (fm M bf of (swp bs unLo ltLo w w2)) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k, ltLo', unLo', bs', r1, r2, r3, r4, r5, r6, r7, r8, r9, rx, hk, hrun⟩ :=
        ih (unHi + 1 - (unLo + 1)).toNat (by omega) (ltLo + 1) (unLo + 1) _ rfl (by omega)
          (by omega) (by omega) hs' hw' ho' (Or.inl (by omega))
      have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
          Partition.scanLo p eclass c.toNat unHi unLo.toNat ltLo.toNat =
            (p', unLo'.toNat, ltLo'.toNat) ∧ Holds bs' loSt hiSt p' := by
        intro p eclass hq hk
        have key := hq.key hk (i := unLo) (by omega) (by omega) (by omega) hwv hwN hcv
        obtain ⟨p', e, hq'⟩ := rx _ eclass
          (holds_swp hq (by omega) h0 (i := unLo) (j := ltLo) (by omega) (by omega) (by omega)
            (by omega) hwv hw2v) hk
        refine ⟨p', ?_, hq'⟩
        rw [scanLo_step, ite_eq_right (by omega), ite_eq_left key,
          show unLo.toNat + 1 = (unLo + 1).toNat by omega,
          show ltLo.toNat + 1 = (ltLo + 1).toNat by omega]
        exact e
      refine ⟨k + 3, ltLo', unLo', bs', by omega, r2, by omega, r4, r5, r6, r7, r8, r9, hx,
        by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb77, bb80, bb89, run_bind, bits_simp, Bits.run_branch, c1,
        decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1,
        x2, g2, l2, s1, sub_eq_zero_lt, decide_true, x3, g3, l3, st1, g4, st2, ofInt_one32]
      rw [show writeBytes (writeBytes bs (4 * unLo.toNat) (encode 32 w2)) (4 * ltLo.toNat)
          (encode 32 w) = swp bs unLo ltLo w w2 from rfl]
      simp only [a1, a2, bits_simp]
      exact hrun fuel
    · have hne : (c - med == (0 : BitVec 32)) = false := by
        rw [sub_eq_zero_lt]; simp [hcm]
      have c2 := slt_zero_sub c med hc31 hmed
      by_cases hgt : med.toNat < c.toNat
      · -- above the pivot: the loop ends (`blocksort.c:144`)
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            ∃ p', Partition.scanLo p eclass med.toNat unHi unLo.toNat ltLo.toNat =
              (p', unLo.toNat, ltLo.toNat) ∧ Holds bs loSt hiSt p' := by
          intro p eclass hq hk
          have key := hq.key hk (i := unLo) (by omega) (by omega) (by omega) hwv hwN hcv
          refine ⟨p, ?_, hq⟩
          rw [scanLo_step, ite_eq_right (by omega),
            ite_eq_right (by rw [key]; exact fun e => hcm (BitVec.eq_of_toNat_eq e)),
            ite_eq_left (by rw [key]; exact hgt)]
        refine ⟨4, ltLo, unLo, bs, le_refl _, hl1, le_refl _, hu1, hs, hw, ho, hp,
          fun _ => ⟨c, hEC, hgt⟩, hx, by omega, fun fuel => ?_⟩
        rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl]
        simp only [run_step_succ, step, bb77, bb80, bb102, bb107, run_bind, bits_simp,
          Bits.run_branch, c1, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure,
          Bits.run_index, x1, g1, l1, x2, g2, l2, s1, hne, c2, decide_eq_true hgt]
      · -- below the pivot: `unLo++`
        have a2 := run_add_ofInt unLo 1 (fm M bf of bs) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hp' : Piv oe.bytes bs med lo hi ltLo gtHi (unLo + 1) unHi := by
          rcases hp with hp | hp | ⟨j, hj0, hj1, hj⟩
          · exact Or.inl hp
          · exact Or.inr (Or.inl hp)
          · refine Or.inr (Or.inr ⟨j, ?_, hj1, hj⟩)
            rcases (show unLo = j ∨ unLo + 1 ≤ j by omega) with e | e
            · subst e; exact absurd (EC_unique hEC hj) hcm
            · exact e
        obtain ⟨k, ltLo', unLo', bs', r1, r2, r3, r4, r5, r6, r7, r8, r9, rx, hk, hrun⟩ :=
          ih (unHi + 1 - (unLo + 1)).toNat (by omega) ltLo (unLo + 1) bs rfl hl0
            (by omega) (by omega) hs hw ho hp'
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            ∃ p', Partition.scanLo p eclass med.toNat unHi unLo.toNat ltLo.toNat =
              (p', unLo'.toNat, ltLo'.toNat) ∧ Holds bs' loSt hiSt p' := by
          intro p eclass hq hk
          have key := hq.key hk (i := unLo) (by omega) (by omega) (by omega) hwv hwN hcv
          obtain ⟨p', e, hq'⟩ := rx p eclass hq hk
          refine ⟨p', ?_, hq'⟩
          rw [scanLo_step, ite_eq_right (by omega),
            ite_eq_right (by rw [key]; exact fun e => hcm (BitVec.eq_of_toNat_eq e)),
            ite_eq_right (by rw [key]; exact hgt),
            show unLo.toNat + 1 = (unLo + 1).toNat by omega]
          exact e
        refine ⟨k + 4, ltLo', unLo', bs', r1, r2, by omega, r4, r5, r6, r7, r8, r9, hx,
          by omega, fun fuel => ?_⟩
        rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
        simp only [run_step_succ, step, bb77, bb80, bb102, bb105, run_bind, bits_simp,
          Bits.run_branch, c1, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure,
          Bits.run_index, x1, g1, l1, x2, g2, l2, s1, hne, c2, decide_eq_false hgt, ofInt_one32,
          a2]
        exact hrun fuel

/-- **The second inner loop** (`blocksort.c:147-157`): from `bb108` with `unLo ≤ unHi + 1` to
`bb138`, with the `gtHi'` and `unHi'` at which it stops. Word `unLo` is not touched while
`unLo ≤ unHi`, so it stays above the pivot; if the loop stops with `unLo ≤ unHi'`, word `unHi'`
is below it (`n < 0`, `blocksort.c:155`). -/
theorem scanHi (h : Hyps M bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (loSt lo hi ltLo unLo : Int) (h0 : 0 ≤ loSt) (hl : loSt ≤ lo) (hh : hi ≤ hiSt)
    (h30 : hiSt < 2 ^ 30) (hl0 : lo ≤ ltLo) (hl1 : ltLo ≤ unLo)
    (med : BitVec 32) (hmed : med.toNat < 2 ^ 31)
    (fp ep : Ptr) (hfp : fp = .mem bf 0) (hep : ep = .mem be 0) (pi pj : Ptr)
    (a33 a36 a39 a46 : Bits 32) :
    ∀ (n : Nat) (gtHi unHi : Int) (bs : Array Byte), (unHi + 1 - unLo).toNat = n →
      unLo ≤ unHi + 1 → unHi ≤ gtHi → gtHi ≤ hi → bs.size = of.bytes.size →
      Win bs loSt hiSt N → Out of.bytes bs loSt hiSt →
      Piv oe.bytes bs med lo hi ltLo gtHi unLo unHi →
      (unLo ≤ unHi → ∃ c, EC oe.bytes bs unLo c ∧ med.toNat < c.toNat) →
      ∃ k gtHi' unHi' bs', unHi' ≤ unHi ∧ gtHi' ≤ gtHi ∧ unLo ≤ unHi' + 1 ∧ unHi' ≤ gtHi' ∧
        bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        Piv oe.bytes bs' med lo hi ltLo gtHi' unLo unHi' ∧
        (unLo ≤ unHi' → (∃ c, EC oe.bytes bs' unLo c ∧ med.toNat < c.toNat) ∧
          ∃ c, EC oe.bytes bs' unHi' c ∧ c.toNat < med.toNat) ∧
        (∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
          Partition.scanHi p eclass med.toNat unLo.toNat unHi gtHi = (p', unHi', gtHi') ∧
            Holds bs' loSt hiSt p') ∧
        k ≤ 4 * (unHi - unHi').toNat + 4 ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb108 (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi) fp ep pi pj a33 a36 a39 a46 med
              (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo))).run (fm M bf of bs) =
          (Step.run (step E) fuel
            (.bb138 fp ep pi pj a33 a36 a39 a46 med (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
              (BitVec.ofInt 32 gtHi') (BitVec.ofInt 32 unHi'))).run (fm M bf of bs') := by
  subst hfp hep
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro gtHi unHi bs hn hu1 hg hg' hs hw ho hp hlo
  have hsz := h.f_size
  have c1 := slt_ofInt32 unHi unLo (by omega) (by omega) (by omega) (by omega)
  by_cases hc : unHi < unLo
  · -- `unLo > unHi`: the loop ends (`blocksort.c:148`)
    refine ⟨1, gtHi, unHi, bs, le_refl _, le_refl _, hu1, hg, hs, hw, ho, hp,
      fun h' => absurd h' (by omega),
      fun p eclass hq _ => ⟨p, by rw [scanHi_step, ite_eq_left (by omega)], hq⟩,
      by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb108, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hc, ↓reduceIte, run_pure]
  · have hle : unLo ≤ unHi := Int.not_lt.mp hc
    obtain ⟨cl, hcl, hcl'⟩ := hlo hle
    clear hlo
    have hdec : (unHi + -1 + 1 - unLo).toNat < n := by omega
    obtain ⟨w, c, hwv, hwN, hcv, hc31⟩ := word_at h he hw unHi (by omega) (by omega)
    have x1 := toInt_sext unHi (by omega) (by omega)
    have g1 := fallbackSimpleSort.gep_f h bs hs unHi (by omega) (by omega)
    have l1 := fallbackSimpleSort.load_f h bs hs unHi (by omega) (by omega) w hwv
    have x2 := fallbackSimpleSort.toInt_setWidth_lt w
    have g2 := fallbackSimpleSort.gep_e h bs w.toNat hwN
    have l2 := load_e' h bs w.toNat hwN c hcv
    have s1 : (sub true false (Bits.ofBitVec c) (Bits.ofBitVec med)).run (fm M bf of bs) =
        .ok (Bits.ofBitVec (c - med), fm M bf of bs) :=
      run_sub_nsw (by rw [ssubOverflow_lt c med hc31 hmed]; simp)
    have hEC : EC oe.bytes bs unHi c := ⟨w, hwv, hcv⟩
    by_cases hcm : c = med
    · -- equal to the pivot: `fswap (fmap[unHi], fmap[gtHi]); gtHi--; unHi--`
      subst hcm
      have hne : unLo ≠ unHi := by
        intro e; subst e; have := EC_unique hcl hEC; subst this; omega
      obtain ⟨w2, hw2v, hw2N⟩ := hw gtHi (by omega) (by omega)
      have x3 := toInt_sext gtHi (by omega) (by omega)
      have g3 := fallbackSimpleSort.gep_f h bs hs gtHi (by omega) (by omega)
      have l3 := fallbackSimpleSort.load_f h bs hs gtHi (by omega) (by omega) w2 hw2v
      have st1 := fallbackSimpleSort.store_f h bs hs unHi (by omega) (by omega) w2
      have hs1 : (writeBytes bs (4 * unHi.toNat) (encode 32 w2)).size = of.bytes.size := by
        rw [fallbackSimpleSort.writeBytes_size]; exact hs
      have g4 := fallbackSimpleSort.gep_f h _ hs1 gtHi (by omega) (by omega)
      have st2 := fallbackSimpleSort.store_f h _ hs1 gtHi (by omega) (by omega) w
      obtain ⟨hs', hw', ho'⟩ := swp_win hs (by omega) hw ho h0 unHi gtHi (by omega) (by omega)
        (by omega) (by omega) w w2 hwN hw2N
      have a1 := run_add_ofInt gtHi (-1) (fm M bf of (swp bs unHi gtHi w w2)) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have a2 := run_add_ofInt unHi (-1) (fm M bf of (swp bs unHi gtHi w w2)) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨k, gtHi', unHi', bs', r1, r2, r3, r4, r5, r6, r7, r8, r9, rx, hk, hrun⟩ :=
        ih (unHi + -1 + 1 - unLo).toNat hdec (gtHi + -1) (unHi + -1) _ rfl (by omega)
          (by omega) (by omega) hs' hw' ho' (Or.inr (Or.inl (by omega)))
          (fun _ => ⟨cl, EC_swp w w2 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) hcl, hcl'⟩)
      have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
          Partition.scanHi p eclass c.toNat unLo.toNat unHi gtHi = (p', unHi', gtHi') ∧
            Holds bs' loSt hiSt p' := by
        intro p eclass hq hk
        have key := hq.key hk (i := unHi) (by omega) (by omega) (by omega) hwv hwN hcv
        obtain ⟨p', e, hq'⟩ := rx _ eclass
          (holds_swp hq (by omega) h0 (i := unHi) (j := gtHi) (by omega) (by omega) (by omega)
            (by omega) hwv hw2v) hk
        refine ⟨p', ?_, hq'⟩
        rw [scanHi_step, ite_eq_right (by omega), ite_eq_left key]
        exact e
      refine ⟨k + 3, gtHi', unHi', bs', by omega, by omega, r3, r4, r5, r6, r7, r8, r9, hx,
        by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, step, bb108, bb111, bb120, run_bind, bits_simp, Bits.run_branch,
        c1, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1,
        l1, x2, g2, l2, s1, sub_eq_zero_lt, decide_true, x3, g3, l3, st1, g4, st2]
      rw [show writeBytes (writeBytes bs (4 * unHi.toNat) (encode 32 w2)) (4 * gtHi.toNat)
          (encode 32 w) = swp bs unHi gtHi w w2 from rfl]
      simp only [a1, a2, bits_simp]
      exact hrun fuel
    · have hne : (c - med == (0 : BitVec 32)) = false := by
        rw [sub_eq_zero_lt]; simp [hcm]
      have c2 := slt_sub_zero c med hc31 hmed
      by_cases hlt : c.toNat < med.toNat
      · -- below the pivot: the loop ends (`blocksort.c:155`)
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            ∃ p', Partition.scanHi p eclass med.toNat unLo.toNat unHi gtHi = (p', unHi, gtHi) ∧
              Holds bs loSt hiSt p' := by
          intro p eclass hq hk
          have key := hq.key hk (i := unHi) (by omega) (by omega) (by omega) hwv hwN hcv
          refine ⟨p, ?_, hq⟩
          rw [scanHi_step, ite_eq_right (by omega),
            ite_eq_right (by rw [key]; exact fun e => hcm (BitVec.eq_of_toNat_eq e)),
            ite_eq_left (by rw [key]; exact hlt)]
        refine ⟨3, gtHi, unHi, bs, le_refl _, le_refl _, hu1, hg, hs, hw, ho, hp,
          fun _ => ⟨⟨cl, hcl, hcl'⟩, c, hEC, hlt⟩, hx, by omega, fun fuel => ?_⟩
        rw [show fuel + 3 = fuel + 1 + 1 + 1 by rfl]
        simp only [run_step_succ, step, bb108, bb111, bb133, run_bind, bits_simp,
          Bits.run_branch, c1, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure,
          Bits.run_index, x1, g1, l1, x2, g2, l2, s1, hne, c2, decide_eq_true hlt]
      · -- above the pivot: `unHi--`
        have a2 := run_add_ofInt unHi (-1) (fm M bf of bs) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have hp' : Piv oe.bytes bs med lo hi ltLo gtHi unLo (unHi + -1) := by
          rcases hp with hp | hp | ⟨j, hj0, hj1, hj⟩
          · exact Or.inl hp
          · exact Or.inr (Or.inl hp)
          · refine Or.inr (Or.inr ⟨j, hj0, ?_, hj⟩)
            rcases (show unHi = j ∨ j ≤ unHi + -1 by omega) with e | e
            · subst e; exact absurd (EC_unique hEC hj) hcm
            · exact e
        obtain ⟨k, gtHi', unHi', bs', r1, r2, r3, r4, r5, r6, r7, r8, r9, rx, hk, hrun⟩ :=
          ih (unHi + -1 + 1 - unLo).toNat hdec gtHi (unHi + -1) bs rfl (by omega)
            (by omega) hg' hs hw ho hp' (fun _ => ⟨cl, hcl, hcl'⟩)
        have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
            ∃ p', Partition.scanHi p eclass med.toNat unLo.toNat unHi gtHi = (p', unHi', gtHi') ∧
              Holds bs' loSt hiSt p' := by
          intro p eclass hq hk
          have key := hq.key hk (i := unHi) (by omega) (by omega) (by omega) hwv hwN hcv
          obtain ⟨p', e, hq'⟩ := rx p eclass hq hk
          refine ⟨p', ?_, hq'⟩
          rw [scanHi_step, ite_eq_right (by omega),
            ite_eq_right (by rw [key]; exact fun e => hcm (BitVec.eq_of_toNat_eq e)),
            ite_eq_right (by rw [key]; exact hlt)]
          exact e
        refine ⟨k + 4, gtHi', unHi', bs', by omega, r2, r3, r4, r5, r6, r7, r8, r9, hx,
          by omega, fun fuel => ?_⟩
        rw [show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
        simp only [run_step_succ, step, bb108, bb111, bb133, bb136, run_bind, bits_simp,
          Bits.run_branch, c1, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure,
          Bits.run_index, x1, g1, l1, x2, g2, l2, s1, hne, c2, decide_eq_false hlt, a2]
        exact hrun fuel

/-- The block count of the partition's last round: the two scans cover the `n` words. -/
theorem part_end_bound {unLo unHi unLo1 : Int} {n k1 k2 : Nat} (hn : (unHi + 1 - unLo).toNat = n)
    (p3 : unLo ≤ unLo1) (q1 : unLo1 - 1 ≤ unHi) (hk1 : k1 ≤ 4 * (unLo1 - unLo).toNat + 4)
    (hk2 : k2 ≤ 4 * (unHi - (unLo1 - 1)).toNat + 4) : 1 + k1 + k2 + 1 ≤ 6 * n + 12 := by
  omega

/-- The block count of a partition round followed by the rest of the partition. -/
theorem part_step_bound {unLo unHi unLo1 unHi2 : Int} {n n' k1 k2 k : Nat}
    (hn : (unHi + 1 - unLo).toNat = n) (p3 : unLo ≤ unLo1) (q1 : unHi2 ≤ unHi)
    (hle : unLo1 < unHi2) (hn' : (unHi2 + -1 + 1 - (unLo1 + 1)).toNat = n')
    (hk1 : k1 ≤ 4 * (unLo1 - unLo).toNat + 4) (hk2 : k2 ≤ 4 * (unHi - unHi2).toNat + 4)
    (hk : k ≤ 6 * n' + 12) : 1 + k1 + k2 + 2 + k ≤ 6 * n + 12 := by
  omega

/-- **The partition** (`blocksort.c:132-160`): from `bb76` to `bb154`, where it ends with
`unHi = unLo - 1` and some word equal to the pivot moved to an end: `lo < ltLo` or `gtHi < hi`. -/
theorem part (h : Hyps M bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (loSt lo hi : Int) (h0 : 0 ≤ loSt) (hl : loSt ≤ lo) (hh : hi ≤ hiSt)
    (h30 : hiSt < 2 ^ 30) (med : BitVec 32) (hmed : med.toNat < 2 ^ 31)
    (fp ep : Ptr) (hfp : fp = .mem bf 0) (hep : ep = .mem be 0) (pi pj : Ptr)
    (a33 a36 a39 a46 : Bits 32) :
    ∀ (n : Nat) (ltLo unLo unHi gtHi : Int) (bs : Array Byte), (unHi + 1 - unLo).toNat = n →
      lo ≤ ltLo → ltLo ≤ unLo → unLo ≤ unHi + 1 → unHi ≤ gtHi → gtHi ≤ hi →
      bs.size = of.bytes.size → Win bs loSt hiSt N → Out of.bytes bs loSt hiSt →
      Piv oe.bytes bs med lo hi ltLo gtHi unLo unHi →
      ∃ k ltLo' unLo' gtHi' bs', lo ≤ ltLo' ∧ ltLo' ≤ unLo' ∧ unLo' ≤ gtHi' + 1 ∧ gtHi' ≤ hi ∧
        (lo < ltLo' ∨ gtHi' < hi) ∧
        bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        (∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
          partLoop p eclass med.toNat unLo.toNat ltLo.toNat unHi gtHi =
            (p', unLo'.toNat, ltLo'.toNat, unLo' - 1, gtHi') ∧ Holds bs' loSt hiSt p') ∧
        k ≤ 6 * n + 12 ∧
        ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb76 (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unHi)
              (BitVec.ofInt 32 unLo) fp ep pi pj a33 a36 a39 a46 med)).run (fm M bf of bs) =
          (Step.run (step E) fuel
            (.bb154 fp ep pi pj a33 a36 a39 a46 (BitVec.ofInt 32 ltLo') (BitVec.ofInt 32 unLo')
              (BitVec.ofInt 32 gtHi') (BitVec.ofInt 32 (unLo' - 1)))).run (fm M bf of bs') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ltLo unLo unHi gtHi bs hn hl0 hl1 hu1 hg hg' hs hw ho hp
  have hsz := h.f_size
  obtain ⟨k1, ltLo1, unLo1, bs1, p1, p2, p3, p4, p5, p6, p7, p8, p9, x1', hk1, hrun1⟩ :=
    scanLo (E := E) h he loSt lo hi gtHi unHi h0 hl hh h30 (by omega) hg hg' med hmed fp ep hfp
      hep pi pj a33 a36 a39 a46 _ ltLo unLo bs rfl hl0 hl1 hu1 hs hw ho hp
  obtain ⟨k2, gtHi2, unHi2, bs2, q1, q2, q3, q4, q5, q6, q7, q8, q9, x2', hk2, hrun2⟩ :=
    scanHi (E := E) h he loSt lo hi ltLo1 unLo1 h0 hl hh h30 (by omega) p2 med hmed fp ep hfp
      hep pi pj a33 a36 a39 a46 _ gtHi unHi bs1 rfl p4 hg hg' p5 p6 p7 p8 p9
  subst hfp hep
  have c1 := slt_ofInt32 unHi2 unLo1 (by omega) (by omega) (by omega) (by omega)
  by_cases hc : unHi2 < unLo1
  · -- `unLo > unHi`: the partition ends (`blocksort.c:158`)
    obtain rfl : unHi2 = unLo1 - 1 := by omega
    have hend : lo < ltLo1 ∨ gtHi2 < hi := by
      rcases q8 with e | e | ⟨j, hj0, hj1, _⟩
      · exact Or.inl e
      · exact Or.inr e
      · omega
    have hkb : 1 + k1 + k2 + 1 ≤ 6 * n + 12 := part_end_bound hn p3 q1 hk1 hk2
    have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
        partLoop p eclass med.toNat unLo.toNat ltLo.toNat unHi gtHi =
          (p', unLo1.toNat, ltLo1.toNat, unLo1 - 1, gtHi2) ∧ Holds bs2 loSt hiSt p' := by
      intro p eclass hq hk
      obtain ⟨p1', e1, hq1⟩ := x1' p eclass hq hk
      obtain ⟨p2', e2, hq2⟩ := x2' p1' eclass hq1 hk
      refine ⟨p2', ?_, hq2⟩
      rw [partLoop_step _ _ _ _ _ _ _ e1 e2, ite_eq_left (by omega)]
    refine ⟨1 + k1 + k2 + 1, ltLo1, unLo1, gtHi2, bs2, by omega, p2, by omega, by omega, hend,
      q5, q6, q7, hx, hkb, fun fuel => ?_⟩
    rw [show fuel + (1 + k1 + k2 + 1) = fuel + 1 + k2 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb76, run_bind, bits_simp, run_pure]
    rw [hrun1, hrun2]
    simp only [run_step_succ, step, bb138, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_true hc, ↓reduceIte, run_pure]
  · -- `fswap (fmap[unLo], fmap[unHi]); unLo++; unHi--` (`blocksort.c:159`)
    have hle : unLo1 ≤ unHi2 := Int.not_lt.mp hc
    obtain ⟨⟨cl, hcl, hcl'⟩, ch, hch, hch'⟩ := q9 hle
    clear q9 p9
    have hne : unLo1 ≠ unHi2 := by
      intro e; subst e; have := EC_unique hcl hch; subst this; omega
    have hdec : (unHi2 + -1 + 1 - (unLo1 + 1)).toNat < n := by omega
    obtain ⟨w1, hw1v, hw1N⟩ := q6 unLo1 (by omega) (by omega)
    obtain ⟨w2, hw2v, hw2N⟩ := q6 unHi2 (by omega) (by omega)
    have x1 := toInt_sext unLo1 (by omega) (by omega)
    have x2 := toInt_sext unHi2 (by omega) (by omega)
    have g1 := fallbackSimpleSort.gep_f h bs2 q5 unLo1 (by omega) (by omega)
    have l1 := fallbackSimpleSort.load_f h bs2 q5 unLo1 (by omega) (by omega) w1 hw1v
    have g2 := fallbackSimpleSort.gep_f h bs2 q5 unHi2 (by omega) (by omega)
    have l2 := fallbackSimpleSort.load_f h bs2 q5 unHi2 (by omega) (by omega) w2 hw2v
    have st1 := fallbackSimpleSort.store_f h bs2 q5 unLo1 (by omega) (by omega) w2
    have hs1 : (writeBytes bs2 (4 * unLo1.toNat) (encode 32 w2)).size = of.bytes.size := by
      rw [fallbackSimpleSort.writeBytes_size]; exact q5
    have g3 := fallbackSimpleSort.gep_f h _ hs1 unHi2 (by omega) (by omega)
    have st2 := fallbackSimpleSort.store_f h _ hs1 unHi2 (by omega) (by omega) w1
    obtain ⟨hs', hw', ho'⟩ := swp_win q5 (by omega) q6 q7 h0 unLo1 unHi2 (by omega) (by omega)
      (by omega) (by omega) w1 w2 hw1N hw2N
    have a1 := run_add_ofInt unLo1 1 (fm M bf of (swp bs2 unLo1 unHi2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := run_add_ofInt unHi2 (-1) (fm M bf of (swp bs2 unLo1 unHi2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hp' : Piv oe.bytes (swp bs2 unLo1 unHi2 w1 w2) med lo hi ltLo1 gtHi2 (unLo1 + 1)
        (unHi2 + -1) := by
      rcases q8 with e | e | ⟨j, hj0, hj1, hj⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · have e1 : j ≠ unLo1 := by
          intro e; subst e; have := EC_unique hcl hj; subst this; omega
        have e2 : j ≠ unHi2 := by
          intro e; subst e; have := EC_unique hch hj; subst this; omega
        exact Or.inr (Or.inr ⟨j, by omega, by omega, EC_swp w1 w2 (by omega) (by omega)
          (by omega) (by omega) (by omega) e1 e2 hj⟩)
    obtain ⟨k, ltLo', unLo', gtHi', bs', r1, r2, r3, r4, r5, r6, r7, r8, rx, hk, hrun⟩ :=
      ih _ hdec ltLo1 (unLo1 + 1) (unHi2 + -1) gtHi2 _ rfl (by omega) (by omega) (by omega)
        (by omega) (by omega) hs' hw' ho' hp'
    have hx : ∀ p eclass, Holds bs loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass → ∃ p',
        partLoop p eclass med.toNat unLo.toNat ltLo.toNat unHi gtHi =
          (p', unLo'.toNat, ltLo'.toNat, unLo' - 1, gtHi') ∧ Holds bs' loSt hiSt p' := by
      intro p eclass hq hk
      obtain ⟨p1', e1, hq1⟩ := x1' p eclass hq hk
      obtain ⟨p2', e2, hq2⟩ := x2' p1' eclass hq1 hk
      obtain ⟨p', e, hq'⟩ := rx _ eclass
        (holds_swp hq2 (by omega) h0 (i := unLo1) (j := unHi2) (by omega) (by omega) (by omega)
          (by omega) hw1v hw2v) hk
      refine ⟨p', ?_, hq'⟩
      rw [partLoop_step _ _ _ _ _ _ _ e1 e2, ite_eq_right (by omega),
        show unLo1.toNat + 1 = (unLo1 + 1).toNat by omega]
      exact e
    refine ⟨1 + k1 + k2 + 2 + k, ltLo', unLo', gtHi', bs', r1, r2, r3, r4, r5, r6, r7, r8, hx,
      part_step_bound hn p3 q1 (lt_of_le_of_ne hle hne) rfl hk1 hk2 hk, fun fuel => ?_⟩
    rw [show fuel + (1 + k1 + k2 + 2 + k) = fuel + k + 1 + 1 + k2 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb76, run_bind, bits_simp, run_pure]
    rw [hrun1, hrun2]
    simp only [run_step_succ, step, bb138, bb141, run_bind, bits_simp, Bits.run_branch, c1,
      decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, x2, g1,
      l1, g2, l2, st1, g3, st2]
    rw [show writeBytes (writeBytes bs2 (4 * unLo1.toNat) (encode 32 w2)) (4 * unHi2.toNat)
        (encode 32 w1) = swp bs2 unLo1 unHi2 w1 w2 from rfl]
    simp only [ofInt_one32, a1, a2, bits_simp]
    exact hrun fuel

/-- **The first `fvswap` loop** (`blocksort.c:166`): `cnt` swaps of `fmap[p1 + t]` and
`fmap[p2 + t]`, from `bb168` to `bb184`. -/
theorem vswap1 (h : Hyps M bf be of oe hiSt N) (loSt : Int) (h0 : 0 ≤ loSt)
    (h30 : hiSt < 2 ^ 30) (fp : Ptr) (hfp : fp = .mem bf 0) (ep pi pj : Ptr)
    (a33 a36 a39 a46 b18 b1 b110 b16 : Bits 32) :
    ∀ (n : Nat) (p1 p2 cnt : Int) (bs : Array Byte), cnt.toNat = n → 0 ≤ cnt → loSt ≤ p1 →
      p1 + cnt ≤ hiSt + 1 → loSt ≤ p2 → p2 + cnt ≤ hiSt + 1 →
      bs.size = of.bytes.size → Win bs loSt hiSt N → Out of.bytes bs loSt hiSt →
      ∃ k bs', bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        (∀ p, Holds bs loSt hiSt p →
          Holds bs' loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat)) ∧
        k ≤ 2 * n + 1 ∧ ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb168 (BitVec.ofInt 32 p1) (BitVec.ofInt 32 p2) (BitVec.ofInt 32 cnt) fp ep pi pj a33
              a36 a39 a46 b18 b1 b110 b16)).run (fm M bf of bs) =
          (Step.run (step E) fuel
            (.bb184 fp ep pi pj a33 a36 a39 a46 b18 b1 b110 b16)).run (fm M bf of bs') := by
  subst hfp
  intro n
  induction n with
  | zero =>
    intro p1 p2 cnt bs hn hc0 _ _ _ _ hs hw ho
    have c0 : BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 cnt) = false := by
      rw [ofInt_zero32, slt_ofInt32 0 cnt (by omega) (by omega) (by omega) (by omega)]
      simp; omega
    have hx : ∀ p, Holds bs loSt hiSt p →
        Holds bs loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat) :=
      fun p hq => by rw [hn, swapBlock_zero]; exact hq
    refine ⟨1, bs, hs, hw, ho, hx, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb168, run_bind, bits_simp, Bits.run_branch, c0,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro p1 p2 cnt bs hn hc0 h1 h2 h3 h4 hs hw ho
    have hsz := h.f_size
    have c0 : BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 cnt) = true := by
      rw [ofInt_zero32, slt_ofInt32 0 cnt (by omega) (by omega) (by omega) (by omega)]
      simp; omega
    obtain ⟨w1, hw1v, hw1N⟩ := hw p1 (by omega) (by omega)
    obtain ⟨w2, hw2v, hw2N⟩ := hw p2 (by omega) (by omega)
    have x1 := toInt_sext p1 (by omega) (by omega)
    have x2 := toInt_sext p2 (by omega) (by omega)
    have g1 := fallbackSimpleSort.gep_f h bs hs p1 (by omega) (by omega)
    have l1 := fallbackSimpleSort.load_f h bs hs p1 (by omega) (by omega) w1 hw1v
    have g2 := fallbackSimpleSort.gep_f h bs hs p2 (by omega) (by omega)
    have l2 := fallbackSimpleSort.load_f h bs hs p2 (by omega) (by omega) w2 hw2v
    have st1 := fallbackSimpleSort.store_f h bs hs p1 (by omega) (by omega) w2
    have hs1 : (writeBytes bs (4 * p1.toNat) (encode 32 w2)).size = of.bytes.size := by
      rw [fallbackSimpleSort.writeBytes_size]; exact hs
    have g3 := fallbackSimpleSort.gep_f h _ hs1 p2 (by omega) (by omega)
    have st2 := fallbackSimpleSort.store_f h _ hs1 p2 (by omega) (by omega) w1
    obtain ⟨hs', hw', ho'⟩ := swp_win hs (by omega) hw ho h0 p1 p2 (by omega) (by omega)
      (by omega) (by omega) w1 w2 hw1N hw2N
    have a1 := run_add_ofInt p1 1 (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := run_add_ofInt p2 1 (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have a3 := run_add_ofInt cnt (-1) (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨k, bs', r1, r2, r3, rx, hk, hrun⟩ :=
      ih (p1 + 1) (p2 + 1) (cnt + -1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hs' hw' ho'
    have hx : ∀ p, Holds bs loSt hiSt p →
        Holds bs' loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat) := by
      intro p hq
      have := rx _ (holds_swp hq (by omega) h0 (i := p1) (j := p2) (by omega) (by omega)
        (by omega) (by omega) hw1v hw2v)
      rw [hn, swapBlock_succ, show p1.toNat + 1 = (p1 + 1).toNat by omega,
        show p2.toNat + 1 = (p2 + 1).toNat by omega, show n = (cnt + -1).toNat by omega]
      exact this
    refine ⟨k + 2, bs', r1, r2, r3, hx, by omega, fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
    simp only [run_step_succ, step, bb168, bb170, run_bind, bits_simp, Bits.run_branch, c0,
      ↓reduceIte, run_pure, Bits.run_index, x1, x2, g1, l1, g2, l2, st1, g3, st2]
    rw [show writeBytes (writeBytes bs (4 * p1.toNat) (encode 32 w2)) (4 * p2.toNat)
        (encode 32 w1) = swp bs p1 p2 w1 w2 from rfl]
    simp only [ofInt_one32, a1, a2, a3, bits_simp]
    exact hrun fuel

/-- **The second `fvswap` loop** (`blocksort.c:167`): `cnt` swaps of `fmap[p1 + t]` and
`fmap[p2 + t]`, from `bb196` to `bb212`. -/
theorem vswap2 (h : Hyps M bf be of oe hiSt N) (loSt : Int) (h0 : 0 ≤ loSt)
    (h30 : hiSt < 2 ^ 30) (fp : Ptr) (hfp : fp = .mem bf 0) (ep pi pj : Ptr)
    (a33 a36 a39 a46 b18 b1 b110 b16 : Bits 32) :
    ∀ (n : Nat) (p1 p2 cnt : Int) (bs : Array Byte), cnt.toNat = n → 0 ≤ cnt → loSt ≤ p1 →
      p1 + cnt ≤ hiSt + 1 → loSt ≤ p2 → p2 + cnt ≤ hiSt + 1 →
      bs.size = of.bytes.size → Win bs loSt hiSt N → Out of.bytes bs loSt hiSt →
      ∃ k bs', bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
        (∀ p, Holds bs loSt hiSt p →
          Holds bs' loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat)) ∧
        k ≤ 2 * n + 1 ∧ ∀ fuel, (Step.run (step E) (fuel + k)
            (.bb196 (BitVec.ofInt 32 p1) (BitVec.ofInt 32 p2) (BitVec.ofInt 32 cnt) fp ep pi pj a33
              a36 a39 a46 b18 b1 b110 b16)).run (fm M bf of bs) =
          (Step.run (step E) fuel
            (.bb212 fp ep pi pj a33 a36 a39 a46 b18 b1 b110 b16)).run (fm M bf of bs') := by
  subst hfp
  intro n
  induction n with
  | zero =>
    intro p1 p2 cnt bs hn hc0 _ _ _ _ hs hw ho
    have c0 : BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 cnt) = false := by
      rw [ofInt_zero32, slt_ofInt32 0 cnt (by omega) (by omega) (by omega) (by omega)]
      simp; omega
    have hx : ∀ p, Holds bs loSt hiSt p →
        Holds bs loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat) :=
      fun p hq => by rw [hn, swapBlock_zero]; exact hq
    refine ⟨1, bs, hs, hw, ho, hx, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb196, run_bind, bits_simp, Bits.run_branch, c0,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro p1 p2 cnt bs hn hc0 h1 h2 h3 h4 hs hw ho
    have hsz := h.f_size
    have c0 : BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 cnt) = true := by
      rw [ofInt_zero32, slt_ofInt32 0 cnt (by omega) (by omega) (by omega) (by omega)]
      simp; omega
    obtain ⟨w1, hw1v, hw1N⟩ := hw p1 (by omega) (by omega)
    obtain ⟨w2, hw2v, hw2N⟩ := hw p2 (by omega) (by omega)
    have x1 := toInt_sext p1 (by omega) (by omega)
    have x2 := toInt_sext p2 (by omega) (by omega)
    have g1 := fallbackSimpleSort.gep_f h bs hs p1 (by omega) (by omega)
    have l1 := fallbackSimpleSort.load_f h bs hs p1 (by omega) (by omega) w1 hw1v
    have g2 := fallbackSimpleSort.gep_f h bs hs p2 (by omega) (by omega)
    have l2 := fallbackSimpleSort.load_f h bs hs p2 (by omega) (by omega) w2 hw2v
    have st1 := fallbackSimpleSort.store_f h bs hs p1 (by omega) (by omega) w2
    have hs1 : (writeBytes bs (4 * p1.toNat) (encode 32 w2)).size = of.bytes.size := by
      rw [fallbackSimpleSort.writeBytes_size]; exact hs
    have g3 := fallbackSimpleSort.gep_f h _ hs1 p2 (by omega) (by omega)
    have st2 := fallbackSimpleSort.store_f h _ hs1 p2 (by omega) (by omega) w1
    obtain ⟨hs', hw', ho'⟩ := swp_win hs (by omega) hw ho h0 p1 p2 (by omega) (by omega)
      (by omega) (by omega) w1 w2 hw1N hw2N
    have a1 := run_add_ofInt p1 1 (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := run_add_ofInt p2 1 (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have a3 := run_add_ofInt cnt (-1) (fm M bf of (swp bs p1 p2 w1 w2)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨k, bs', r1, r2, r3, rx, hk, hrun⟩ :=
      ih (p1 + 1) (p2 + 1) (cnt + -1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) hs' hw' ho'
    have hx : ∀ p, Holds bs loSt hiSt p →
        Holds bs' loSt hiSt (Partition.swapBlock p p1.toNat p2.toNat cnt.toNat) := by
      intro p hq
      have := rx _ (holds_swp hq (by omega) h0 (i := p1) (j := p2) (by omega) (by omega)
        (by omega) (by omega) hw1v hw2v)
      rw [hn, swapBlock_succ, show p1.toNat + 1 = (p1 + 1).toNat by omega,
        show p2.toNat + 1 = (p2 + 1).toNat by omega, show n = (cnt + -1).toNat by omega]
      exact this
    refine ⟨k + 2, bs', r1, r2, r3, hx, by omega, fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
    simp only [run_step_succ, step, bb196, bb198, run_bind, bits_simp, Bits.run_branch, c0,
      ↓reduceIte, run_pure, Bits.run_index, x1, x2, g1, l1, g2, l2, st1, g3, st2]
    rw [show writeBytes (writeBytes bs (4 * p1.toNat) (encode 32 w2)) (4 * p2.toNat)
        (encode 32 w1) = swp bs p1 p2 w1 w2 from rfl]
    simp only [ofInt_one32, a1, a2, a3, bits_simp]
    exact hrun fuel

end

end Bzip2.Bridge.Fn.fallbackQSort3
