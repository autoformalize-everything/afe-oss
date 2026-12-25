import fn.unRLE_obuf_to_output_SMALL.RandWalk

/-!
# `unRLE_obuf_to_output_SMALL`: the randomised loop against `smallLoop`

* `sl_ret`, `sl_pass`: one pass of the Oracle's `smallLoop`, by its cases.
* `rhead`: from the top of the loop (`bb4`), the writes, then `return False` on a full buffer
  or at the end of the block, `return True` past it, or the first byte of a new run (`bb98`).
* `rand_loop`: by induction on `smallLoop`'s fuel, from the top of the loop the lifted run
  returns what `smallLoop` returns, with the memory `MR` of `smallLoop`'s registers, within
  `5 * avail + 40 * (nb + 3 - used)` blocks.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-! ## The Oracle's pass -/

theorem sl_ret (tt : Array UInt32) (nb F : Nat) (r r1 : Regs)
    (h1 : r.write (min r.len r.avail) = r1) :
    (r1.avail = 0 → smallLoop tt true nb (F + 1) r = (r1, false)) ∧
    (r1.avail ≠ 0 → r1.walk.used = nb + 1 → smallLoop tt true nb (F + 1) r = (r1, false)) ∧
    (r1.avail ≠ 0 → r1.walk.used ≠ nb + 1 → nb + 1 < r1.walk.used →
      smallLoop tt true nb (F + 1) r = (r1, true)) := by
  refine ⟨fun ha => ?_, fun ha hu => ?_, fun ha hu hb => ?_⟩
  · simp only [smallLoop, h1, ha, beq_self_eq_true, ↓reduceIte]
  · have ca : (r1.avail == 0) = false := by simpa using ha
    simp only [smallLoop, h1, ca, hu, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · have ca : (r1.avail == 0) = false := by simpa using ha
    have cu : (r1.walk.used == nb + 1) = false := by simpa using hu
    have cb : r1.walk.used > nb + 1 := hb
    simp only [smallLoop, h1, ca, cu, cb, Bool.false_eq_true, ↓reduceIte]

theorem sl_pass (tt : Array UInt32) (nb F : Nat) (r r1 : Regs)
    (h1 : r.write (min r.len r.avail) = r1) (ha : r1.avail ≠ 0) (hu : r1.walk.used ≠ nb + 1)
    (hb : ¬ nb + 1 < r1.walk.used) (k1 k2 k3 k4 k5 : UInt8) (w1 w2 w3 w4 w5 : Walk)
    (hw1 : r1.walk.next tt true = (k1, w1)) (hw2 : w1.next tt true = (k2, w2))
    (hw3 : w2.next tt true = (k3, w3)) (hw4 : w3.next tt true = (k4, w4))
    (hw5 : w4.next tt true = (k5, w5)) :
    smallLoop tt true nb (F + 1) r =
      if w1.used == nb + 1 then smallLoop tt true nb F { r1 with len := 1, ch := r1.k0, walk := w1 }
      else if k1 != r1.k0 then
        smallLoop tt true nb F { r1 with len := 1, ch := r1.k0, walk := w1, k0 := k1 }
      else if w2.used == nb + 1 then
        smallLoop tt true nb F { r1 with len := 2, ch := r1.k0, walk := w2 }
      else if k2 != r1.k0 then
        smallLoop tt true nb F { r1 with len := 2, ch := r1.k0, walk := w2, k0 := k2 }
      else if w3.used == nb + 1 then
        smallLoop tt true nb F { r1 with len := 3, ch := r1.k0, walk := w3 }
      else if k3 != r1.k0 then
        smallLoop tt true nb F { r1 with len := 3, ch := r1.k0, walk := w3, k0 := k3 }
      else
        smallLoop tt true nb F
          { r1 with len := k4.toNat + 4, ch := r1.k0, k0 := k5, walk := w5 } := by
  have ca : (r1.avail == 0) = false := by simpa using ha
  have cu : (r1.walk.used == nb + 1) = false := by simpa using hu
  have cb : ¬ r1.walk.used > nb + 1 := hb
  simp only [smallLoop, h1, ca, cu, cb, hw1, hw2, hw3, hw4, hw5, Bool.false_eq_true, ↓reduceIte]

/-- What the randomised loop keeps true at its top. -/
structure InvR (nb A : Nat) (r : Regs) : Prop where
  tpos : r.walk.tPos < nb
  used : r.walk.used ≤ nb + 2
  len : r.len < 2 ^ 31
  rn : r.walk.rand.rNToGo < 2 ^ 31
  rt : r.walk.rand.rTPos < 512
  room : r.out.size + r.avail = A

theorem inv_new {nb A : Nat} (r1 : Regs) (len : Nat) (ch k0 : UInt8) (w : Walk)
    (hroom : r1.out.size + r1.avail = A) (ht : w.tPos < nb) (hu : w.used ≤ nb + 2)
    (hl : len < 2 ^ 31) (hx : w.rand.rNToGo < 2 ^ 31) (hy : w.rand.rTPos < 512) :
    InvR nb A { r1 with len := len, ch := ch, k0 := k0, walk := w } :=
  ⟨ht, hu, hl, hx, hy, hroom⟩

section loop
variable {E : Env} {m : Mem} {L : Lay}

/-- From the top of the randomised loop (`bb4`) with the registers `r`, the lifted run returns
what `smallLoop` returns, within `5 * avail + 40 * (nb + 3 - used)` blocks. The output and
remaining space together still account for the initial `A` bytes. -/
def GoodR (E : Env) (m : Mem) (L : Lay) (z0 : ZSv) (tt : Array UInt32) (nb A F : Nat)
    (r : Regs) : Prop :=
  (smallLoop tt true nb F r).1.out.size + (smallLoop tt true nb F r).1.avail = A ∧
  ∃ k, k ≤ 5 * r.avail + 40 * (nb + 3 - r.walk.used) ∧ ∀ fuel,
    (Step.run (step E) (fuel + k) (.bb4 (.mem L.sb L.so))).run (MR m L z0 r) =
      .ok (if (smallLoop tt true nb F r).2 then 1 else 0, MR m L z0 (smallLoop tt true nb F r).1)

theorem goodR_step {z0 : ZSv} {tt : Array UInt32} {nb A F : Nat} {r r' : Regs} (p : Nat)
    (hpre : ∀ fuel, (Step.run (step E) (fuel + p) (.bb4 (.mem L.sb L.so))).run (MR m L z0 r) =
      (Step.run (step E) fuel (.bb4 (.mem L.sb L.so))).run (MR m L z0 r'))
    (hO : smallLoop tt true nb (F + 1) r = smallLoop tt true nb F r')
    (hg : GoodR E m L z0 tt nb A F r')
    (hb : p + 5 * r'.avail + 40 * (nb + 3 - r'.walk.used) ≤
      5 * r.avail + 40 * (nb + 3 - r.walk.used)) :
    GoodR E m L z0 tt nb A (F + 1) r := by
  obtain ⟨ha, k, hk, e⟩ := hg
  refine ⟨by rw [hO]; exact ha, k + p, by omega, fun fuel => ?_⟩
  rw [show fuel + (k + p) = fuel + k + p by omega, hpre, e, hO]

theorem goodR_ret {z0 : ZSv} {tt : Array UInt32} {nb A F : Nat} {r r1 : Regs} {b : Bool} (p : Nat)
    (hpre : ∀ fuel, (Step.run (step E) (fuel + p) (.bb4 (.mem L.sb L.so))).run (MR m L z0 r) =
      .ok (if b then 1 else 0, MR m L z0 r1))
    (hO : smallLoop tt true nb (F + 1) r = (r1, b))
    (ha : r1.out.size + r1.avail = A)
    (hb : p ≤ 5 * r.avail + 40 * (nb + 3 - r.walk.used)) :
    GoodR E m L z0 tt nb A (F + 1) r :=
  ⟨by rw [hO]; exact ha, p, hb, fun fuel => by rw [hpre, hO]⟩

/-- From the top of the loop: the writes (`bzlib.c:714-724`), then the tests of `bzlib.c:727-731`
and, for a new run, `bb85` (`bzlib.c:733-735`). -/
theorem rhead (h : LayOk E.glob m L) {nb : Nat} (hnb : nb + 8 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs) (z0 : ZSv) (A : Nat) (hA : A < 2 ^ 32)
    (hroom : L.oo + A ≤ L.limit) (r r1 : Regs) (hi : InvR nb A r)
    (hr1 : r.write (min r.len r.avail) = r1) :
    ∃ k, k ≤ 5 * min r.len r.avail + 7 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) (.bb4 (.mem L.sb L.so))).run (MR m L z0 r) =
        if r1.avail = 0 then .ok ((0 : BitVec 8), MR m L z0 r1)
        else if r1.walk.used = nb + 1 then .ok ((0 : BitVec 8), MR m L z0 r1)
        else if nb + 1 < r1.walk.used then .ok ((1 : BitVec 8), MR m L z0 r1)
        else (Step.run (step E) fuel (.bb98 (.mem L.sb L.so))).run
          (cur m L (randDs (dR { r1 with len := 1, ch := r1.k0 })) (zsF (zR L z0 r1))
            r1.out.data.toList) := by
  have hr := hi.room
  have hl := hi.len
  have hu := hi.used
  have ht := hi.tpos
  obtain ⟨kw, hkw, ew⟩ := rwrite_loop h z0 (min r.len r.avail) r (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) (by omega) hl (by omega)
  rw [hr1] at ew
  have e_len : r1.len = r.len - min r.len r.avail := by rw [← hr1]; rfl
  have e_av : r1.avail = r.avail - min r.len r.avail := by rw [← hr1]; rfl
  have e_walk : r1.walk = r.walk := by rw [← hr1]; rfl
  have pre : ∀ fuel, (Step.run (step E) (fuel + kw + 1) (.bb4 (.mem L.sb L.so))).run
      (MR m L z0 r) = (Step.run (step E) fuel (.bb5 (.mem L.sb L.so))).run
        (cur m L (randDs (dR r1)) (zsF (zR L z0 r1)) r1.out.data.toList) := by
    intro fuel
    rw [run_jump (rbb4 _), ew fuel]
    rfl
  have c35 : ((zR L z0 r1).avail == 0) = (r1.avail == 0) := by
    simp only [zR]; rw [zero32]; exact bv_beq _ _ (by omega) (by norm_num)
  by_cases ha : r1.avail = 0
  · refine ⟨kw + 3, by omega, fun fuel => ?_⟩
    have ca : (r1.avail == 0) = true := by simp [ha]
    simp only [ha, ↓reduceIte]
    rw [show fuel + (kw + 3) = fuel + 1 + 1 + kw + 1 by omega, pre,
      run_jump (rbb5 h (clear_rand _).1 _ _), c35, ca]
    simp only [↓reduceIte]
    rw [run_ret (bb870_run _ _)]
    rfl
  · have ca : (r1.avail == 0) = false := by simpa using ha
    have hl0 : r1.len = 0 := by omega
    have cl : ((dR r1).len == (0 : BitVec 32)) = true := by simp only [dR, hl0]; decide
    have hu1 : r1.walk.used < 2 ^ 31 := by rw [e_walk]; omega
    by_cases hb : r1.walk.used = nb + 1
    · refine ⟨kw + 5, by omega, fun fuel => ?_⟩
      have cb : (r1.walk.used == nb + 1) = true := by simp [hb]
      simp only [ha, hb, ↓reduceIte]
      rw [show fuel + (kw + 5) = fuel + 1 + 1 + 1 + 1 + kw + 1 by omega, pre,
        run_jump (rbb5 h (clear_rand _).1 _ _), c35, ca]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_jump (rbb12 h _ _ _), cl]
      simp only [↓reduceIte]
      rw [run_jump (rbb69 h nb (by omega) hnbv _ hu1 _ rfl _ _), cb]
      simp only [↓reduceIte]
      rw [run_ret (bb870_run _ _)]
      rfl
    · have cb : (r1.walk.used == nb + 1) = false := by simpa using hb
      by_cases hc : nb + 1 < r1.walk.used
      · refine ⟨kw + 6, by omega, fun fuel => ?_⟩
        simp only [ha, hb, hc, ↓reduceIte]
        rw [show fuel + (kw + 6) = fuel + 1 + 1 + 1 + 1 + 1 + kw + 1 by omega, pre,
          run_jump (rbb5 h (clear_rand _).1 _ _), c35, ca]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [run_jump (rbb12 h _ _ _), cl]
        simp only [↓reduceIte]
        rw [run_jump (rbb69 h nb (by omega) hnbv _ hu1 _ rfl _ _), cb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [run_jump (rbb77 h nb (by omega) hnbv _ hu1 _ rfl _ _)]
        simp only [hc, decide_true, ↓reduceIte]
        rw [run_ret (bb870_run _ _)]
        rfl
      · refine ⟨kw + 6, by omega, fun fuel => ?_⟩
        simp only [ha, hb, hc, ↓reduceIte]
        rw [show fuel + (kw + 6) = fuel + 1 + 1 + 1 + 1 + 1 + kw + 1 by omega, pre,
          run_jump (rbb5 h (clear_rand _).1 _ _), c35, ca]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [run_jump (rbb12 h _ _ _), cl]
        simp only [↓reduceIte]
        rw [run_jump (rbb69 h nb (by omega) hnbv _ hu1 _ rfl _ _), cb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [run_jump (rbb77 h nb (by omega) hnbv _ hu1 _ rfl _ _)]
        simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        have ht1 : r1.walk.tPos < 100000 * bs := by rw [e_walk]; omega
        simp only [dR]
        rw [run_jump (rbb85 h bs hbs hbsv _ ht1 _ _ _ _ _ _ _ _ _)]

/-- The randomised loop (`bzlib.c:712-757`) against `smallLoop`, by induction on its fuel. -/
theorem rand_loop (h : LayOk E.glob m L) (hr : RandOk E.glob m L) {tt : Array UInt32} {nb : Nat}
    (hix : IndexIntoF E) (hs : StackRoom E m 0) {c : Nat → Nat}
    (htt : LL L tt nb c) (h20 : nb ≤ 2 ^ 20) (hnb : nb + 8 < 2 ^ 31)
    (hnbv : readBytes L.os.bytes (L.so + 64080) 4 = encode 32 (BitVec.ofNat 32 nb))
    (bs : Nat) (hbs : bs ≤ 9)
    (hbsv : readBytes L.os.bytes (L.so + 40) 4 = encode 32 (BitVec.ofNat 32 bs))
    (hnbs : nb ≤ 100000 * bs) (z0 : ZSv) (A : Nat) (hA : A < 2 ^ 32)
    (hroom : L.oo + A ≤ L.limit) :
    ∀ F r, InvR nb A r → nb + 3 - r.walk.used ≤ F → GoodR E m L z0 tt nb A F r
  | 0, r, hi, hF => by have := hi.used; omega
  | F + 1, r, hi, hF => by
    obtain ⟨r1, hr1⟩ : ∃ r1, r.write (min r.len r.avail) = r1 := ⟨_, rfl⟩
    obtain ⟨k0', hk0, e0⟩ := rhead h hnb hnbv bs hbs hbsv hnbs z0 A hA hroom r r1 hi hr1
    have hR := hi.room
    have hU := hi.used
    have e_av : r1.avail = r.avail - min r.len r.avail := by rw [← hr1]; rfl
    have e_walk : r1.walk = r.walk := by rw [← hr1]; rfl
    have e_used : r1.walk.used = r.walk.used := by rw [e_walk]
    have e_out : r1.out.size = r.out.size + min r.len r.avail := by
      rw [← hr1, write_eq]; exact emit_size r.out r.crc r.ch _
    have hR1 : r1.out.size + r1.avail = A := by omega
    have hO := sl_ret tt nb F r r1 hr1
    by_cases ha : r1.avail = 0
    · simp only [ha, ↓reduceIte] at e0
      exact goodR_ret (b := false) k0' e0 (hO.1 ha) hR1 (by omega)
    by_cases hb : r1.walk.used = nb + 1
    · simp only [ha, hb, ↓reduceIte] at e0
      exact goodR_ret (b := false) k0' e0 (hO.2.1 ha hb) hR1 (by omega)
    by_cases hc : nb + 1 < r1.walk.used
    · simp only [ha, hb, hc, ↓reduceIte] at e0
      exact goodR_ret (b := true) k0' e0 (hO.2.2 ha hb hc) hR1 (by omega)
    simp only [ha, hb, hc, ↓reduceIte] at e0
    have hu0 : r1.walk.used ≤ nb := by omega
    have t0 : r1.walk.tPos < nb := by rw [e_walk]; exact hi.tpos
    have x0 : r1.walk.rand.rNToGo < 2 ^ 31 := by rw [e_walk]; exact hi.rn
    have y0 : r1.walk.rand.rTPos < 512 := by rw [e_walk]; exact hi.rt
    obtain ⟨k1, w1, hw1⟩ : ∃ k w, r1.walk.next tt true = (k, w) := ⟨_, _, rfl⟩
    obtain ⟨k2, w2, hw2⟩ : ∃ k w, w1.next tt true = (k, w) := ⟨_, _, rfl⟩
    obtain ⟨k3, w3, hw3⟩ : ∃ k w, w2.next tt true = (k, w) := ⟨_, _, rfl⟩
    obtain ⟨k4, w4, hw4⟩ : ∃ k w, w3.next tt true = (k, w) := ⟨_, _, rfl⟩
    obtain ⟨k5, w5, hw5⟩ : ∃ k w, w4.next tt true = (k, w) := ⟨_, _, rfl⟩
    have eS := sl_pass tt nb F r r1 hr1 ha hb hc k1 k2 k3 k4 k5 w1 w2 w3 w4 w5 hw1 hw2 hw3 hw4
      hw5
    have f1 := next_fields tt r1.walk
    have b1 := next_bounds tt r1.walk x0 y0
    rw [hw1] at f1 b1
    have f2 := next_fields tt w1
    have b2 := next_bounds tt w1 b1.1 b1.2
    rw [hw2] at f2 b2
    have f3 := next_fields tt w2
    have b3 := next_bounds tt w2 b2.1 b2.2
    rw [hw3] at f3 b3
    have f4 := next_fields tt w3
    have b4 := next_bounds tt w3 b3.1 b3.2
    rw [hw4] at f4 b4
    have f5 := next_fields tt w4
    have b5 := next_bounds tt w4 b4.1 b4.2
    rw [hw5] at f5 b5
    simp only at f1 b1 f2 b2 f3 b3 f4 b4 f5 b5
    have l1 := htt.links _ t0
    have t1 : w1.tPos < nb := by omega
    have l2 := htt.links _ t1
    have t2 : w2.tPos < nb := by omega
    have l3 := htt.links _ t2
    have t3 : w3.tPos < nb := by omega
    have l4 := htt.links _ t3
    have t4 : w4.tPos < nb := by omega
    have l5 := htt.links _ t4
    have t5 : w5.tPos < nb := by omega
    have IH := rand_loop h hr hix hs htt h20 hnb hnbv bs hbs hbsv hnbs z0 A hA hroom F
    obtain ⟨j1, hj1, g1⟩ := grp_bb98 h hr hix hs htt h20 (by omega) hnbv bs hbs hbsv hnbs
      { r1 with len := 1, ch := r1.k0 } t0 (by show r1.walk.used + 1 < 2 ^ 31; omega)
      x0 y0 k1 w1 hw1 (zsF (zR L z0 r1))
      r1.out.data.toList
    by_cases c1 : w1.used = nb + 1
    · have c1' : (w1.used == nb + 1) = true := by simp [c1]
      refine goodR_step (r' := { r1 with len := 1, ch := r1.k0, walk := w1 }) (j1 + k0') ?_ ?_
        (IH _ (inv_new r1 1 r1.k0 r1.k0 w1 hR1 t1 (by omega) (by norm_num) b1.1 b1.2)
          (by show nb + 3 - w1.used ≤ F; omega)) ?_
      · intro fuel
        have g := g1 fuel
        simp only [c1', ↓reduceIte] at g
        rw [show fuel + (j1 + k0') = fuel + j1 + k0' by omega]
        exact (e0 _).trans g
      · rw [eS]; simp only [c1', ↓reduceIte]
      · show j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w1.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c1' : (w1.used == nb + 1) = false := by simpa using c1
    by_cases c2 : (k1 != r1.k0) = true
    · refine goodR_step (r' := { r1 with len := 1, ch := r1.k0, walk := w1, k0 := k1 }) (j1 + k0')
        ?_ ?_ (IH _ (inv_new r1 1 r1.k0 k1 w1 hR1 t1 (by omega) (by norm_num) b1.1 b1.2)
          (by show nb + 3 - w1.used ≤ F; omega)) ?_
      · intro fuel
        have g := g1 fuel
        simp only [c1', c2, Bool.false_eq_true, ↓reduceIte] at g
        rw [show fuel + (j1 + k0') = fuel + j1 + k0' by omega]
        exact (e0 _).trans g
      · rw [eS]; simp only [c1', c2, Bool.false_eq_true, ↓reduceIte]
      · show j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w1.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c2' : (k1 != r1.k0) = false := by simpa using c2
    obtain ⟨j2, hj2, g2⟩ := grp_bb189 h hr hix hs htt h20 (by omega) hnbv bs hbs hbsv hnbs
      { r1 with len := 2, ch := r1.k0, walk := w1 } t1
      (by show w1.used + 1 < 2 ^ 31; omega) b1.1 b1.2 k2 w2 hw2
      (zsF (zR L z0 r1)) r1.out.data.toList
    by_cases c3 : w2.used = nb + 1
    · have c3' : (w2.used == nb + 1) = true := by simp [c3]
      refine goodR_step (r' := { r1 with len := 2, ch := r1.k0, walk := w2 }) (j2 + j1 + k0') ?_ ?_
        (IH _ (inv_new r1 2 r1.k0 r1.k0 w2 hR1 t2 (by omega) (by norm_num) b2.1 b2.2)
          (by show nb + 3 - w2.used ≤ F; omega)) ?_
      · intro fuel
        have ga := g1 (fuel + j2)
        simp only [c1', c2', Bool.false_eq_true, ↓reduceIte] at ga
        have gb := g2 fuel
        simp only [c3', ↓reduceIte] at gb
        rw [show fuel + (j2 + j1 + k0') = fuel + j2 + j1 + k0' by omega]
        exact (e0 _).trans (ga.trans gb)
      · rw [eS]; simp only [c1', c2', c3', Bool.false_eq_true, ↓reduceIte]
      · show j2 + j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w2.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c3' : (w2.used == nb + 1) = false := by simpa using c3
    by_cases c4 : (k2 != r1.k0) = true
    · refine goodR_step (r' := { r1 with len := 2, ch := r1.k0, walk := w2, k0 := k2 })
        (j2 + j1 + k0') ?_ ?_
        (IH _ (inv_new r1 2 r1.k0 k2 w2 hR1 t2 (by omega) (by norm_num) b2.1 b2.2)
          (by show nb + 3 - w2.used ≤ F; omega)) ?_
      · intro fuel
        have ga := g1 (fuel + j2)
        simp only [c1', c2', Bool.false_eq_true, ↓reduceIte] at ga
        have gb := g2 fuel
        simp only [c3', c4, Bool.false_eq_true, ↓reduceIte] at gb
        rw [show fuel + (j2 + j1 + k0') = fuel + j2 + j1 + k0' by omega]
        exact (e0 _).trans (ga.trans gb)
      · rw [eS]; simp only [c1', c2', c3', c4, Bool.false_eq_true, ↓reduceIte]
      · show j2 + j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w2.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c4' : (k2 != r1.k0) = false := by simpa using c4
    obtain ⟨j3, hj3, g3⟩ := grp_bb280 h hr hix hs htt h20 (by omega) hnbv bs hbs hbsv hnbs
      { r1 with len := 3, ch := r1.k0, walk := w2 } t2
      (by show w2.used + 1 < 2 ^ 31; omega) b2.1 b2.2 k3 w3 hw3
      (zsF (zR L z0 r1)) r1.out.data.toList
    by_cases c5 : w3.used = nb + 1
    · have c5' : (w3.used == nb + 1) = true := by simp [c5]
      refine goodR_step (r' := { r1 with len := 3, ch := r1.k0, walk := w3 }) (j3 + j2 + j1 + k0')
        ?_ ?_ (IH _ (inv_new r1 3 r1.k0 r1.k0 w3 hR1 t3 (by omega) (by norm_num) b3.1 b3.2)
          (by show nb + 3 - w3.used ≤ F; omega)) ?_
      · intro fuel
        have ga := g1 (fuel + j3 + j2)
        simp only [c1', c2', Bool.false_eq_true, ↓reduceIte] at ga
        have gb := g2 (fuel + j3)
        simp only [c3', c4', Bool.false_eq_true, ↓reduceIte] at gb
        have gc := g3 fuel
        simp only [c5', ↓reduceIte] at gc
        rw [show fuel + (j3 + j2 + j1 + k0') = fuel + j3 + j2 + j1 + k0' by omega]
        exact (e0 _).trans (ga.trans (gb.trans gc))
      · rw [eS]; simp only [c1', c2', c3', c4', c5', Bool.false_eq_true, ↓reduceIte]
      · show j3 + j2 + j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w3.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c5' : (w3.used == nb + 1) = false := by simpa using c5
    by_cases c6 : (k3 != r1.k0) = true
    · refine goodR_step (r' := { r1 with len := 3, ch := r1.k0, walk := w3, k0 := k3 })
        (j3 + j2 + j1 + k0') ?_ ?_
        (IH _ (inv_new r1 3 r1.k0 k3 w3 hR1 t3 (by omega) (by norm_num) b3.1 b3.2)
          (by show nb + 3 - w3.used ≤ F; omega)) ?_
      · intro fuel
        have ga := g1 (fuel + j3 + j2)
        simp only [c1', c2', Bool.false_eq_true, ↓reduceIte] at ga
        have gb := g2 (fuel + j3)
        simp only [c3', c4', Bool.false_eq_true, ↓reduceIte] at gb
        have gc := g3 fuel
        simp only [c5', c6, Bool.false_eq_true, ↓reduceIte] at gc
        rw [show fuel + (j3 + j2 + j1 + k0') = fuel + j3 + j2 + j1 + k0' by omega]
        exact (e0 _).trans (ga.trans (gb.trans gc))
      · rw [eS]; simp only [c1', c2', c3', c4', c5', c6, Bool.false_eq_true, ↓reduceIte]
      · show j3 + j2 + j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w3.used) ≤
          5 * r.avail + 40 * (nb + 3 - r.walk.used)
        omega
    have c6' : (k3 != r1.k0) = false := by simpa using c6
    obtain ⟨j4, hj4, g4⟩ := grp4 h hr hix hs htt h20 (by omega) bs hbs hbsv hnbs
      { r1 with len := 3, ch := r1.k0, walk := w3 } t3
      (by show w3.used + 3 < 2 ^ 31; omega) b3.1 b3.2 k4 w4 hw4 k5 w5 hw5
      (zsF (zR L z0 r1)) r1.out.data.toList
    have hk4 := k4.toNat_lt
    refine goodR_step (r' := { r1 with len := k4.toNat + 4, ch := r1.k0, k0 := k5, walk := w5 })
      (j4 + j3 + j2 + j1 + k0') ?_ ?_
      (IH _ (inv_new r1 (k4.toNat + 4) r1.k0 k5 w5 hR1 t5 (by omega) (by omega) b5.1 b5.2)
        (by show nb + 3 - w5.used ≤ F; omega)) ?_
    · intro fuel
      have ga := g1 (fuel + j4 + j3 + j2)
      simp only [c1', c2', Bool.false_eq_true, ↓reduceIte] at ga
      have gb := g2 (fuel + j4 + j3)
      simp only [c3', c4', Bool.false_eq_true, ↓reduceIte] at gb
      have gc := g3 (fuel + j4)
      simp only [c5', c6', Bool.false_eq_true, ↓reduceIte] at gc
      rw [show fuel + (j4 + j3 + j2 + j1 + k0') = fuel + j4 + j3 + j2 + j1 + k0' by omega]
      exact (e0 _).trans (ga.trans (gb.trans (gc.trans (g4 fuel))))
    · rw [eS]; simp only [c1', c2', c3', c4', c5', c6', Bool.false_eq_true, ↓reduceIte]
    · show j4 + j3 + j2 + j1 + k0' + 5 * r1.avail + 40 * (nb + 3 - w5.used) ≤
        5 * r.avail + 40 * (nb + 3 - r.walk.used)
      omega

end loop

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
