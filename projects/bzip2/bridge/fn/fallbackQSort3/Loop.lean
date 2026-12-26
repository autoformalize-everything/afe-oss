import fn.fallbackQSort3.Part

/-!
# `fallbackQSort3`: one iteration of the outer loop, and the loop

The outer loop of `blocksort.c:109-179`, from its head `bb27`, in the memories
`fm (stk E m L H) bf of bs` of `State.lean`:

* `run_pivot`: a pop of a range `[lo, hi]` with `hi - lo ≥ 10` and the choice of the pivot
  (`blocksort.c:111-125`), up to the partition's head `bb76`;
* `run_after`: from the partition's end `bb154`: the `continue` of `blocksort.c:154`, or the two
  `fvswap`s and the two `fpush`es (`blocksort.c:156-178`), back to `bb27`;
* `loop`: from `bb27` to the return, by induction on a measure of the stack.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open fallbackSimpleSort (fm Win Out Hyps)

theorem one_toNat32 : (1 : BitVec 32).toNat = 1 := rfl

theorem b10 : ((1 : BitVec 32) == (0 : BitVec 32)) = false := by decide

section
variable {E : Env} {m : Mem} {bf be : Nat} {of oe : Obj} {hiSt : Int} {N : Nat}

/-- **A pop of a large range, and the pivot** (`blocksort.c:111-125`): from the loop head with
`sp = k + 1 < 99` and `stackLo[k] = lo`, `stackHi[k] = hi`, `hi - lo ≥ 10`, six blocks pop the
range, step `r` and load the pivot `med = eclass[fmap[p]]` for `p` one of `lo`, `(lo + hi) >> 1`,
`hi`. -/
theorem run_pivot (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (loSt : Int) (h0 : 0 ≤ loSt) (h30 : hiSt < 2 ^ 30)
    (r : BitVec 32) (k : Nat) (hk : k + 1 < 99) (L H : Nat → Option Nat) (lo hi : Int)
    (hL : L k = some (BitVec.ofInt 32 lo).toNat) (hH : H k = some (BitVec.ofInt 32 hi).toNat)
    (hl : loSt ≤ lo) (hh : hi ≤ hiSt) (hbig : 10 ≤ hi - lo) (bs : Array Byte)
    (hs : bs.size = of.bytes.size) (hw : Win bs loSt hiSt N) :
    ∃ med : BitVec 32, med.toNat < 2 ^ 31 ∧ (∃ j, lo ≤ j ∧ j ≤ hi ∧ EC oe.bytes bs j med) ∧
      ∀ fuel, (Step.run (step E) (fuel + 6)
          (.bb27 r (BitVec.ofNat 32 (k + 1)) (.mem bf 0) (.mem be 0) (.mem m.size 0)
            (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs) =
        (Step.run (step E) fuel
          (.bb76 (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo)
            (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
            (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (((r * 7621 + 1) % 32768 : BitVec 32)) med)).run
          (fm (stk E m L H) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have h' := stk_hyps h E L H
  have hsz := h.f_size
  have hk31 : k + 1 < 2 ^ 31 := by omega
  have c0 : BitVec.slt 0 (BitVec.ofNat 32 (k + 1)) = true := by
    rw [zero32, slt_ofNat32 0 (k + 1) (by omega) hk31]; simp
  have c1 : BitVec.slt (BitVec.ofNat 32 (k + 1)) 99 = true := by
    rw [show (99 : BitVec 32) = BitVec.ofNat 32 99 from rfl,
      slt_ofNat32 (k + 1) 99 hk31 (by omega)]; simp; omega
  have ix : ((BitVec.ofNat 32 k).signExtend 64).toInt = (k : Int) :=
    toInt_signExtend_ofNat32 k (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have l1 := run_load_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) _ hL
  have l2 := run_load_arr (fm_hi (E := E) (of := of) hb L H bs) k (by omega) _ hH
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at l1 l2
  have s1 := run_sub_ofInt hi lo (fm (stk E m L H) bf of bs) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have c2 : BitVec.slt (BitVec.ofInt 32 (hi - lo)) 10 = false := by
    rw [ofInt_ten32, slt_ofInt32 _ _ (by omega) (by omega) (by omega) (by omega)]; simp; omega
  have mu := run_mul (a := r) (b := (7621 : BitVec 32)) (m := fm (stk E m L H) bf of bs)
    (nsw := false) (nuw := false) (by simp) (by simp)
  have ad := run_add_plain (r * 7621) 1 (fm (stk E m L H) bf of bs)
  have u1 := run_urem (a := r * 7621 + 1) (b := (32768 : BitVec 32))
    (m := fm (stk E m L H) bf of bs) (by decide)
  have u2 := run_urem (a := (r * 7621 + 1) % 32768) (b := (3 : BitVec 32))
    (m := fm (stk E m L H) bf of bs) (by decide)
  -- the three choices of the pivot's position
  have hpos : ∃ p, lo ≤ p ∧ p ≤ hi ∧ ∀ fuel, ∀ (w c : BitVec 32), FW bs p w → w.toNat < N →
      readBytes oe.bytes (4 * w.toNat) 4 = encode 32 c →
      (Step.run (step E) (fuel + 6)
          (.bb27 r (BitVec.ofNat 32 (k + 1)) (.mem bf 0) (.mem be 0) (.mem m.size 0)
            (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs) =
        (Step.run (step E) fuel
          (.bb76 (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofInt 32 lo)
            (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
            (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (((r * 7621 + 1) % 32768 : BitVec 32)) c)).run
          (fm (stk E m L H) bf of bs) := by
    have pre : ∀ fuel, fuel + 6 = fuel + 1 + 1 + 1 + 1 + 1 + 1 := fun _ => rfl
    by_cases e0 : (r * 7621 + 1) % 32768 % 3 = 0
    · refine ⟨lo, le_refl _, by omega, fun fuel w c hwv hwN hcv => ?_⟩
      have x1 := toInt_sext lo (by omega) (by omega)
      have gf := fallbackSimpleSort.gep_f h' bs hs lo (by omega) (by omega)
      have lf := fallbackSimpleSort.load_f h' bs hs lo (by omega) (by omega) w hwv
      have x2 := fallbackSimpleSort.toInt_setWidth_lt w
      have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
      have le := load_e' h' bs w.toNat hwN c hcv
      rw [pre]
      simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb49, bb75, run_bind, bits_simp,
        Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
        run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
        g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, e0,
        beq_self_eq_true, x1, gf, lf, x2, ge, le]
    · by_cases e1 : (r * 7621 + 1) % 32768 % 3 = 1
      · refine ⟨(lo + hi) / 2, by omega, by omega, fun fuel w c hwv hwN hcv => ?_⟩
        have a1 := run_add_ofInt lo hi (fm (stk E m L H) bf of bs) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        have sh := run_ashr (a := BitVec.ofInt 32 (lo + hi)) (b := (1 : BitVec 32))
          (m := fm (stk E m L H) bf of bs) (by decide)
        rw [one_toNat32, sshiftRight_ofInt (lo + hi) (by omega) (by omega)] at sh
        have x1 := toInt_sext ((lo + hi) / 2) (by omega) (by omega)
        have gf := fallbackSimpleSort.gep_f h' bs hs ((lo + hi) / 2) (by omega) (by omega)
        have lf := fallbackSimpleSort.load_f h' bs hs ((lo + hi) / 2) (by omega) (by omega) w hwv
        have x2 := fallbackSimpleSort.toInt_setWidth_lt w
        have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
        have le := load_e' h' bs w.toNat hwN c hcv
        have n0 : ((r * 7621 + 1) % 32768 % 3 == (0 : BitVec 32)) = false := by simpa using e0
        rw [pre]
        simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb58, bb75, run_bind, bits_simp,
          Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
          run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
          g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, n0, e1,
          beq_self_eq_true, b10, a1, sh, x1, gf, lf, x2, ge, le]
      · refine ⟨hi, by omega, le_refl _, fun fuel w c hwv hwN hcv => ?_⟩
        have x1 := toInt_sext hi (by omega) (by omega)
        have gf := fallbackSimpleSort.gep_f h' bs hs hi (by omega) (by omega)
        have lf := fallbackSimpleSort.load_f h' bs hs hi (by omega) (by omega) w hwv
        have x2 := fallbackSimpleSort.toInt_setWidth_lt w
        have ge := fallbackSimpleSort.gep_e h' bs w.toNat hwN
        have le := load_e' h' bs w.toNat hwN c hcv
        have n0 : ((r * 7621 + 1) % 32768 % 3 == (0 : BitVec 32)) = false := by simpa using e0
        have n1 : ((r * 7621 + 1) % 32768 % 3 == (1 : BitVec 32)) = false := by simpa using e1
        rw [pre]
        simp only [run_step_succ, step, bb27, bb29, bb32, bb43, bb67, bb75, run_bind, bits_simp,
          Bits.run_branch, c0, c1, ↓reduceIte, run_pure,
          run_add_minus_one32 (k + 1) _ (by omega) hk31, Nat.add_sub_cancel, Bits.run_index, ix,
          g1, g2, l1, l2, s1, c2, Bool.false_eq_true, mu, ad, u1, u2, Bits.run_switch, n0, n1,
          x1, gf, lf, x2, ge, le]
  obtain ⟨p, hp0, hp1, hrun⟩ := hpos
  obtain ⟨w, c, hwv, hwN, hcv, hc31⟩ := word_at h he hw p (by omega) (by omega)
  exact ⟨c, hc31, ⟨p, hp0, hp1, w, hwv, hcv⟩, fun fuel => hrun fuel w c hwv hwN hcv⟩

/-- `n = fmin (ltLo - lo, unLo - ltLo)` and the start of `fvswap (lo, unLo - n, n)`
(`blocksort.c:166`, block `bb157`). -/
theorem run_157 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a46 : Bits 32) (lo hi ltLo unLo gtHi unHi : Int)
    (b0 : 0 ≤ lo) (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo < 2 ^ 31) :
    ∃ n1, 0 ≤ n1 ∧ n1 ≤ ltLo - lo ∧ n1 ≤ unLo - ltLo ∧ ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb157 fp ep pi pj a33 (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi))).run M0 =
      (Step.run (step E) fuel (.bb168 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 (unLo - n1))
        (BitVec.ofInt 32 n1) fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) a46
        (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
        (BitVec.ofInt 32 unHi))).run M0 := by
  have s1 := run_sub_ofInt ltLo lo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s2 := run_sub_ofInt unLo ltLo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have c1 := slt_ofInt32 (ltLo - lo) (unLo - ltLo) (by omega) (by omega) (by omega) (by omega)
  by_cases hc : ltLo - lo < unLo - ltLo
  · have s3 := run_sub_ofInt unLo (ltLo - lo) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨ltLo - lo, by omega, le_refl _, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb157, run_bind, bits_simp, s1, s2, c1, decide_eq_true hc,
      Bits.run_select, ↓reduceIte, s3, run_pure]
  · have s3 := run_sub_ofInt unLo (unLo - ltLo) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨unLo - ltLo, by omega, by omega, le_refl _, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb157, run_bind, bits_simp, s1, s2, c1, decide_eq_false hc,
      Bits.run_select, Bool.false_eq_true, ↓reduceIte, s3, run_pure]

/-- `m = fmin (hi - gtHi, gtHi - unHi)` and the start of `fvswap (unLo, hi - m + 1, m)`
(`blocksort.c:167`, block `bb184`). -/
theorem run_184 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a36 a46 : Bits 32) (hi ltLo unLo gtHi unHi : Int)
    (b0 : -1 ≤ unHi) (b1 : unHi ≤ gtHi) (b2 : gtHi ≤ hi) (b3 : hi < 2 ^ 30) :
    ∃ m1, 0 ≤ m1 ∧ m1 ≤ hi - gtHi ∧ m1 ≤ gtHi - unHi ∧ ∀ fuel,
      (Step.run (step E) (fuel + 1) (.bb184 fp ep pi pj a33 a36
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi))).run M0 =
      (Step.run (step E) fuel (.bb196 (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 (hi - m1 + 1))
        (BitVec.ofInt 32 m1) fp ep pi pj a33 a36 (BitVec.ofInt 32 hi) a46
        (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
        (BitVec.ofInt 32 unHi))).run M0 := by
  have s1 := run_sub_ofInt hi gtHi M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s2 := run_sub_ofInt gtHi unHi M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have c1 := slt_ofInt32 (hi - gtHi) (gtHi - unHi) (by omega) (by omega) (by omega) (by omega)
  by_cases hc : hi - gtHi < gtHi - unHi
  · have s3 := run_sub_ofInt hi (hi - gtHi) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have a1 := run_add_ofInt (hi - (hi - gtHi)) 1 M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    refine ⟨hi - gtHi, by omega, le_refl _, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb184, run_bind, bits_simp, s1, s2, c1, decide_eq_true hc,
      Bits.run_select, ↓reduceIte, s3, ofInt_one32, a1, run_pure]
  · have s3 := run_sub_ofInt hi (gtHi - unHi) M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have a1 := run_add_ofInt (hi - (gtHi - unHi)) 1 M0 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨gtHi - unHi, by omega, by omega, le_refl _, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb184, run_bind, bits_simp, s1, s2, c1, decide_eq_false hc,
      Bits.run_select, Bool.false_eq_true, ↓reduceIte, s3, ofInt_one32, a1, run_pure]

/-- `n = lo + unLo - ltLo - 1`, `m = hi - (gtHi - unHi) + 1` and the comparison of the two parts
(`blocksort.c:169-172`, block `bb212`). -/
theorem run_212 (M0 : Mem) (fp ep pi pj : Ptr) (a33 a46 : Bits 32) (lo hi ltLo unLo gtHi : Int)
    (b0 : 0 ≤ lo) (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo ≤ gtHi + 1) (b4 : gtHi ≤ hi)
    (b5 : hi < 2 ^ 30) (b6 : lo + 10 ≤ hi) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb212 fp ep pi pj a33 (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi) a46 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
        (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run M0 =
      if hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo then
        (Step.run (step E) fuel (.bb222 fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi)
          a46 (BitVec.ofInt 32 (lo + unLo - ltLo - 1))
          (BitVec.ofInt 32 (hi - (gtHi - (unLo - 1)) + 1)))).run M0
      else
        (Step.run (step E) fuel (.bb233 fp ep pi pj a33 (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi)
          a46 (BitVec.ofInt 32 (lo + unLo - ltLo - 1))
          (BitVec.ofInt 32 (hi - (gtHi - (unLo - 1)) + 1)))).run M0 := by
  have a1 := run_add_ofInt lo unLo M0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have s1 := run_sub_ofInt (lo + unLo) ltLo M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s2 := run_sub_ofInt (lo + unLo - ltLo) 1 M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s3 := run_sub_ofInt gtHi (unLo - 1) M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have s4 := run_sub_ofInt hi (gtHi - (unLo - 1)) M0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have a2 := run_add_ofInt (hi - (gtHi - (unLo - 1))) 1 M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s5 := run_sub_ofInt (lo + unLo - ltLo - 1) lo M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s6 := run_sub_ofInt hi (hi - (gtHi - (unLo - 1)) + 1) M0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have c1 := slt_ofInt32 (hi - (hi - (gtHi - (unLo - 1)) + 1)) (lo + unLo - ltLo - 1 - lo)
    (by omega) (by omega) (by omega) (by omega)
  by_cases hc : hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo
  · rw [ite_cond_eq_true _ _ (eq_true hc)]
    simp only [run_step_succ, step, bb212, run_bind, bits_simp, ofInt_one32, a1, s1, s2, s3, s4,
      a2, s5, s6, c1, decide_eq_true hc, Bits.run_branch, ↓reduceIte, run_pure]
  · rw [ite_cond_eq_false _ _ (eq_false hc)]
    simp only [run_step_succ, step, bb212, run_bind, bits_simp, ofInt_one32, a1, s1, s2, s3, s4,
      a2, s5, s6, c1, decide_eq_false hc, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]

/-- **The pushes when the left part is larger** (`blocksort.c:173-174`, blocks `bb222` and `bb244`): `stackLo[k] = lo`,
`stackHi[k] = nn`, `stackLo[k + 1] = mm`, `stackHi[k + 1] = hi`, and back to the loop
head with `sp = k + 2`. -/
theorem run_222 (h : Hyps m bf be of oe hiSt N) (k : Nat) (hk : k + 2 ≤ 99)
    (L H : Nat → Option Nat) (bs : Array Byte) (fp ep : Ptr) (r' : BitVec 32) (lo hi nn mm : Int)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb222 fp ep (.mem m.size 0) (.mem (m.size + 1) 0)
        (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 nn)
        (BitVec.ofInt 32 mm))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) fp ep (.mem m.size 0)
        (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat)
          (upd (upd H k (BitVec.ofInt 32 nn).toNat) (k + 1) (BitVec.ofInt 32 hi).toNat)) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have ix0 := toInt_signExtend_ofNat32 k (by omega)
  have ix1 := toInt_signExtend_ofNat32 (k + 1) (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have st1 := run_store_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) (BitVec.ofInt 32 lo)
  rw [fm_set_lo hb] at st1
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) H bs) ((k : Int) * 4) (by omega) (by omega)
  have st2 := run_store_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) H bs) k (by omega) (BitVec.ofInt 32 nn)
  rw [fm_set_hi hb] at st2
  have a1 := run_add_ofNat32 k 1 (fm (stk E m (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat)) bf of bs) (by omega)
  have g3 := run_gep_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs) (((k + 1 : Nat) : Int) * 4)
    (by omega) (by omega)
  have st3 := run_store_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs) (k + 1) (by omega)
    (BitVec.ofInt 32 mm)
  rw [fm_set_lo hb] at st3
  have g4 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs)
    (((k + 1 : Nat) : Int) * 4) (by omega) (by omega)
  have st4 := run_store_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 nn).toNat) bs)
    (k + 1) (by omega) (BitVec.ofInt 32 hi)
  rw [fm_set_hi hb] at st4
  have a2 := run_add_ofNat32 (k + 1) 1 (fm (stk E m (upd (upd L k (BitVec.ofInt 32 lo).toNat) (k + 1) (BitVec.ofInt 32 mm).toNat)
    (upd (upd H k (BitVec.ofInt 32 nn).toNat) (k + 1) (BitVec.ofInt 32 hi).toNat)) bf of bs) (by omega)
  rw [show fuel + 2 = fuel + 1 + 1 by rfl]
  simp only [run_step_succ, step, bb222, bb244, run_bind, bits_simp, Bits.run_index, ix0, g1, st1, g2,
    st2, one32, a1, ix1, g3, st3, g4, st4, a2, run_pure]

/-- **The pushes when the right part is not smaller** (`blocksort.c:176-177`, blocks `bb233` and `bb244`): `stackLo[k] = mm`,
`stackHi[k] = hi`, `stackLo[k + 1] = lo`, `stackHi[k + 1] = nn`, and back to the loop
head with `sp = k + 2`. -/
theorem run_233 (h : Hyps m bf be of oe hiSt N) (k : Nat) (hk : k + 2 ≤ 99)
    (L H : Nat → Option Nat) (bs : Array Byte) (fp ep : Ptr) (r' : BitVec 32) (lo hi nn mm : Int)
    (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb233 fp ep (.mem m.size 0) (.mem (m.size + 1) 0)
        (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 nn)
        (BitVec.ofInt 32 mm))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) fp ep (.mem m.size 0)
        (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat)
          (upd (upd H k (BitVec.ofInt 32 hi).toNat) (k + 1) (BitVec.ofInt 32 nn).toNat)) bf of bs) := by
  have hb : bf < m.size := fallbackSimpleSort.lt_size_of_get? h.f_obj
  have ix0 := toInt_signExtend_ofNat32 k (by omega)
  have ix1 := toInt_signExtend_ofNat32 (k + 1) (by omega)
  have g1 := run_gep_arr (fm_lo (E := E) (of := of) hb L H bs) ((k : Int) * 4) (by omega) (by omega)
  have st1 := run_store_arr (fm_lo (E := E) (of := of) hb L H bs) k (by omega) (BitVec.ofInt 32 mm)
  rw [fm_set_lo hb] at st1
  have g2 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) H bs) ((k : Int) * 4) (by omega) (by omega)
  have st2 := run_store_arr (fm_hi (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) H bs) k (by omega) (BitVec.ofInt 32 hi)
  rw [fm_set_hi hb] at st2
  have a1 := run_add_ofNat32 k 1 (fm (stk E m (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat)) bf of bs) (by omega)
  have g3 := run_gep_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs) (((k + 1 : Nat) : Int) * 4)
    (by omega) (by omega)
  have st3 := run_store_arr (fm_lo (E := E) (of := of) hb (upd L k (BitVec.ofInt 32 mm).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs) (k + 1) (by omega)
    (BitVec.ofInt 32 lo)
  rw [fm_set_lo hb] at st3
  have g4 := run_gep_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs)
    (((k + 1 : Nat) : Int) * 4) (by omega) (by omega)
  have st4 := run_store_arr (fm_hi (E := E) (of := of) hb (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat) (upd H k (BitVec.ofInt 32 hi).toNat) bs)
    (k + 1) (by omega) (BitVec.ofInt 32 nn)
  rw [fm_set_hi hb] at st4
  have a2 := run_add_ofNat32 (k + 1) 1 (fm (stk E m (upd (upd L k (BitVec.ofInt 32 mm).toNat) (k + 1) (BitVec.ofInt 32 lo).toNat)
    (upd (upd H k (BitVec.ofInt 32 hi).toNat) (k + 1) (BitVec.ofInt 32 nn).toNat)) bf of bs) (by omega)
  rw [show fuel + 2 = fuel + 1 + 1 by rfl]
  simp only [run_step_succ, step, bb233, bb244, run_bind, bits_simp, Bits.run_index, ix0, g1, st1, g2,
    st2, one32, a1, ix1, g3, st3, g4, st4, a2, run_pure]

/-- **After the partition** (`blocksort.c:154-178`): from `bb154` back to the loop head. Either
`gtHi < ltLo` (every word equalled the pivot) and the loop goes on with `sp = k` (`continue`), or
the two `fvswap`s move the equal words to the middle and two `fpush`es put the parts
`[lo, n]` and `[m, hi]` at `k` and `k + 1`, the larger one first (`x`, then `y`). -/
theorem run_after (h : Hyps m bf be of oe hiSt N) (loSt : Int) (h0 : 0 ≤ loSt)
    (h30 : hiSt < 2 ^ 30) (r' : BitVec 32) (k : Nat) (hk : k + 2 ≤ 99) (L H : Nat → Option Nat)
    (lo hi ltLo unLo gtHi : Int) (hl : loSt ≤ lo) (hh : hi ≤ hiSt) (hbig : lo + 10 ≤ hi)
    (b1 : lo ≤ ltLo) (b2 : ltLo ≤ unLo) (b3 : unLo ≤ gtHi + 1) (b4 : gtHi ≤ hi)
    (bs : Array Byte) (hs : bs.size = of.bytes.size) (hw : Win bs loSt hiSt N)
    (ho : Out of.bytes bs loSt hiSt) :
    (gtHi < ltLo ∧ ∀ fuel, (Step.run (step E) (fuel + 1)
        (.bb154 (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
          (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0)
        (.mem m.size 0) (.mem (m.size + 1) 0))).run (fm (stk E m L H) bf of bs)) ∨
    (ltLo ≤ gtHi ∧ ∃ (j : Nat) (bs' : Array Byte) (x y : Int × Int), bs'.size = of.bytes.size ∧
      Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
      ((x = (lo, lo + unLo - ltLo - 1) ∧ y = (hi - (gtHi - (unLo - 1)) + 1, hi)) ∨
        (x = (hi - (gtHi - (unLo - 1)) + 1, hi) ∧ y = (lo, lo + unLo - ltLo - 1))) ∧
      y.2 - y.1 ≤ x.2 - x.1 ∧
      ∀ fuel, (Step.run (step E) (fuel + j)
        (.bb154 (.mem bf 0) (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)
          (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 (unLo - 1)))).run (fm (stk E m L H) bf of bs) =
      (Step.run (step E) fuel (.bb27 r' (BitVec.ofNat 32 (k + 2)) (.mem bf 0) (.mem be 0)
        (.mem m.size 0) (.mem (m.size + 1) 0))).run
        (fm (stk E m (upd (upd L k (BitVec.ofInt 32 x.1).toNat) (k + 1) (BitVec.ofInt 32 y.1).toNat)
          (upd (upd H k (BitVec.ofInt 32 x.2).toNat) (k + 1) (BitVec.ofInt 32 y.2).toNat)) bf of
          bs')) := by
  have h' := stk_hyps h E L H
  have c := slt_ofInt32 gtHi ltLo (by omega) (by omega) (by omega) (by omega)
  by_cases hc : gtHi < ltLo
  · refine Or.inl ⟨hc, fun fuel => ?_⟩
    simp only [run_step_succ, step, bb154, run_bind, bits_simp, Bits.run_branch, c,
      decide_eq_true hc, ↓reduceIte, run_pure]
  · refine Or.inr ⟨by omega, ?_⟩
    obtain ⟨n1, n0, n1a, n1b, hr1⟩ := run_157 (E := E) (fm (stk E m L H) bf of bs) (.mem bf 0)
      (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) r' lo hi ltLo unLo gtHi
      (unLo - 1) (by omega) b1 b2 (by omega)
    obtain ⟨k1, bs1, s1, w1, o1, hv1⟩ := vswap1 (E := E) h' loSt h0 h30 _ rfl (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo)
      (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
      (BitVec.ofInt 32 (unLo - 1)) n1.toNat lo (unLo - n1) n1 bs rfl n0 hl (by omega) (by omega)
      (by omega) hs hw ho
    obtain ⟨m1, m0, m1a, m1b, hr2⟩ := run_184 (E := E) (fm (stk E m L H) bf of bs1) (.mem bf 0)
      (.mem be 0) (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo) r'
      hi ltLo unLo gtHi (unLo - 1) (by omega) (by omega) b4 (by omega)
    obtain ⟨k2, bs2, s2, w2, o2, hv2⟩ := vswap2 (E := E) h' loSt h0 h30 _ rfl (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) (BitVec.ofInt 32 lo)
      (BitVec.ofInt 32 hi) r' (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi)
      (BitVec.ofInt 32 (unLo - 1)) m1.toNat unLo (hi - m1 + 1) m1 bs1 rfl m0 (by omega) (by omega)
      (by omega) (by omega) s1 w1 o1
    have hr3 := run_212 (E := E) (fm (stk E m L H) bf of bs2) (.mem bf 0) (.mem be 0)
      (.mem m.size 0) (.mem (m.size + 1) 0) (BitVec.ofNat 32 k) r' lo hi ltLo unLo gtHi (by omega)
      b1 b2 b3 b4 (by omega) hbig
    by_cases hd : hi - (hi - (gtHi - (unLo - 1)) + 1) < lo + unLo - ltLo - 1 - lo
    · refine ⟨1 + 1 + k1 + 1 + k2 + 1 + 2, bs2, (lo, lo + unLo - ltLo - 1),
        (hi - (gtHi - (unLo - 1)) + 1, hi), s2, w2, o2, Or.inl ⟨rfl, rfl⟩, by simp only; omega,
        fun fuel => ?_⟩
      rw [show fuel + (1 + 1 + k1 + 1 + k2 + 1 + 2) = fuel + 2 + 1 + k2 + 1 + k1 + 1 + 1 by omega,
        run_step_succ]
      simp only [step, bb154, run_bind, bits_simp, Bits.run_branch, c,
        decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure]
      rw [hr1, hv1, hr2, hv2, hr3, ite_cond_eq_true _ _ (eq_true hd)]
      exact run_222 h k hk L H bs2 _ _ r' lo hi _ _ fuel
    · refine ⟨1 + 1 + k1 + 1 + k2 + 1 + 2, bs2, (hi - (gtHi - (unLo - 1)) + 1, hi),
        (lo, lo + unLo - ltLo - 1), s2, w2, o2, Or.inr ⟨rfl, rfl⟩, by simp only; omega,
        fun fuel => ?_⟩
      rw [show fuel + (1 + 1 + k1 + 1 + k2 + 1 + 2) = fuel + 2 + 1 + k2 + 1 + k1 + 1 + 1 by omega,
        run_step_succ]
      simp only [step, bb154, run_bind, bits_simp, Bits.run_branch, c,
        decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, run_pure]
      rw [hr1, hv1, hr2, hv2, hr3, ite_cond_eq_false _ _ (eq_false hd)]
      exact run_233 h k hk L H bs2 _ _ r' lo hi _ _ fuel

end

end Bzip2.Bridge.Fn.fallbackQSort3
