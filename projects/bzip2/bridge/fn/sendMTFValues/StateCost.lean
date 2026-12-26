import fn.sendMTFValues.StateFrame

/-!
# `sendMTFValues`: one trip of the slow cost loop (`compress.c:389-392`)

`cost_trip`: from the loop's test with `i ≤ ge` (`bb1440`), one trip loads `icv = mtfv[i]`, adds
`len[t][icv]` to `cost[t]` for each of the `nGroups` tables, in 16 bits as the C does
(`UInt16 cost[]`), and is back at the test with `i + 1`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- `cost[t] += s->len[t][icv]` on a `UInt16` (`compress.c:391`), as the lifted code computes
it: through `int`, then truncated. -/
private theorem cost_add (a : BitVec 16) (b : BitVec 8) :
    (a.setWidth 32 + b.setWidth 32).setWidth 16 = a + b.setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  have := b.isLt
  simp [BitVec.toNat_add, BitVec.toNat_setWidth]

private theorem cost_no_overflow (a : BitVec 16) (b : BitVec 8) :
    BitVec.saddOverflow (a.setWidth 32) (b.setWidth 32) = false := by
  have := a.isLt
  have := b.isLt
  have ea : (a.setWidth 32).toInt = a.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      if_pos (by omega)]
  have eb : (b.setWidth 32).toInt = b.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      if_pos (by omega)]
  rw [BitVec.saddOverflow, ea, eb]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

section
variable (E : Env) (c : Call) (st : Nat) (iter nsel totc gs : BitVec 32) (ge : Nat)

/-- The test of the loop over the group's symbols (`compress.c:389`), at symbol `i` of the group
that ends at `ge`. `iter`, `nsel`, `totc` and `gs` are the other live values, which a trip leaves
as they are. -/
def costHead (i : Nat) : Label :=
  .bb1440 (BitVec.ofNat 32 i) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) iter nsel totc gs (BitVec.ofNat 32 ge)

/-- The test of the loop over the tables (`compress.c:391`). -/
private def costInner (i t : Nat) (icv : BitVec 16) : Label :=
  .bb1446 (BitVec.ofNat 32 t) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) iter nsel totc gs (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i) icv

private def costAfter (i : Nat) : Label :=
  .bb1465 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) iter nsel totc gs (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i)

private theorem cost_tables (i : Nat) (icv : BitVec 16) (hicv : icv.toNat < 258)
    (cost : Nat → BitVec 16) (len : Nat → BitVec 8) :
    ∀ n t, t + n = c.nGroups → ∀ m : Mem, Obj8 m c.sb (c.so + 55768) → Obj8 m st 12 →
      st ≠ c.sb →
      (∀ j, t ≤ j → j < c.nGroups → readBytes (bytesOf m st) (2 * j) 2 = encode 16 (cost j)) →
      (∀ j, t ≤ j → j < c.nGroups →
        (bytesOf m c.sb)[c.so + 37708 + 258 * j + icv.toNat]! = .val (len j)) →
      ∃ m', Reach E (2 * n + 1) (costInner c st iter nsel totc gs ge i t icv) m
          (costAfter c st iter nsel totc gs ge i) m' ∧
        Unchanged (fun b k => b = st ∧ 2 * t ≤ k ∧ k < 2 * c.nGroups) m m' ∧
        ∀ j, t ≤ j → j < c.nGroups →
          readBytes (bytesOf m' st) (2 * j) 2 = encode 16 (cost j + (len j).setWidth 16) := by
  have hg := (nGroups_bounds c).2
  intro n
  induction n with
  | zero =>
    intro t ht m _ _ _ _ _
    refine ⟨m, Reach.block ?_, Unchanged.refl _ _, fun j h1 h2 => by omega⟩
    simp only [step, costInner, costAfter, bb1446, run_bind, br_slt t c.nGroups (by omega)
      (by omega), show ¬ t < c.nGroups by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  | succ n ih =>
    intro t ht m hm hc hne hcost hlen
    have hlt : t < c.nGroups := by omega
    obtain ⟨m1, s1, u1, r1⟩ := store_enc hc 16 (2 * t) 2 (cost t + (len t).setWidth 16)
      (by omega) (by omega)
    have keep : ∀ j, t + 1 ≤ j → j < c.nGroups →
        readBytes (bytesOf m1 st) (2 * j) 2 = encode 16 (cost j) := by
      intro j h1 h2
      rw [u1.read hc.lt fun k _ _ => by omega]
      exact hcost j (by omega) h2
    have keepl : ∀ j, t + 1 ≤ j → j < c.nGroups →
        (bytesOf m1 c.sb)[c.so + 37708 + 258 * j + icv.toNat]! = .val (len j) := by
      intro j h1 h2
      rw [u1.byte hm.lt (by omega)]
      exact hlen j (by omega) h2
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 (u1.obj8 hm) (u1.obj8 hc) hne keep keepl
    have h1 : Reach E 1 (costInner c st iter nsel totc gs ge i t icv) m
        (.bb1448 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) iter nsel totc gs
          (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i) icv (BitVec.ofNat 32 t)) m := by
      refine Reach.block ?_
      simp only [step, costInner, bb1446, run_bind, br_slt t c.nGroups (by omega) (by omega), hlt,
        decide_true, ↓reduceIte, run_pure]
    have h2 : Reach E 1 (.bb1448 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) iter nsel totc gs
          (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i) icv (BitVec.ofNat 32 t)) m
        (costInner c st iter nsel totc gs ge i (t + 1) icv) m1 := by
      refine Reach.block ?_
      have g1 : (gep (.mem c.sb c.so) [37708]).run m =
          .ok (.mem c.sb (c.so + 37708 : Nat), m) := by
        exact_mod_cast gep1 hm c.so 37708 (by omega) (by omega) (by omega) (by omega)
      have g2 : (gep (.mem c.sb (c.so + 37708 : Nat)) [(t : Int) * 258]).run m =
          .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; push_cast; ring
      have g3 : (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) [(icv.toNat : Int)]).run m =
          .ok (.mem c.sb (c.so + 37708 + 258 * t + icv.toNat : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3
      have l1 : (load 8 (.mem c.sb (c.so + 37708 + 258 * t + icv.toNat : Nat)) 1).run m =
          .ok (Bits.ofBitVec (len t), m) :=
        load_8 hm _ _ (by omega) (hlen t le_rfl hlt)
      have g4 : (gep (.mem (st : Nat) 0) [(t : Int) * 2]).run m =
          .ok (.mem st (2 * t : Nat), m) := by
        rw [gep1 hc _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; push_cast; ring
      have l2 : (load 16 (.mem st (2 * t : Nat)) 2).run m = .ok (Bits.ofBitVec (cost t), m) :=
        load_16 hc _ _ _ (by omega) (by omega) (hcost t le_rfl hlt)
      have a1 : (add true false (Bits.ofBitVec ((cost t).setWidth 32))
          (Bits.ofBitVec ((len t).setWidth 32))).run m =
          .ok (Bits.ofBitVec ((cost t).setWidth 32 + (len t).setWidth 32), m) :=
        run_add_nsw (by rw [cost_no_overflow]; simp)
      simp only [step, bb1448, costInner, run_bind, run_pure, bits_simp, g1, g2, g3, l1, g4, l2,
        a1, cost_add, s1, idx32 t (by omega), idx16, inc32 t (by omega)]
    refine ⟨m', ?_, (u1.mono ?_).trans (u.mono ?_), ?_⟩
    · rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
      exact (h1.trans h2).trans r
    · rintro b k ⟨e1, e2, e3⟩; exact ⟨e1, by omega, by omega⟩
    · rintro b k ⟨e1, e2, e3⟩; exact ⟨e1, by omega, e3⟩
    · intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with e | hj
      · subst e
        rw [u.read (u1.obj8 hc).lt fun k _ _ => by omega]
        exact r1
      · exact f j hj hj2

end

/-- **One trip of the slow cost loop** (`compress.c:389-392`): at a cut's facts, with the lengths
`len t` at `s->len[t][mtfv[i]]` and the costs `cost t` in `cost[t]`, the run from the test at
`i ≤ ge` comes back to it at `i + 1` after `2 * nGroups + 4` blocks, with
`cost[t] + len t` in each `cost[t]`, `t < nGroups`, and nothing but `cost` changed. -/
theorem cost_trip (E : Env) (c : Call) (st : Nat) (m : Mem) (h : AtCut E c st m)
    (iter nsel totc gs : BitVec 32) (i ge : Nat) (hi : i ≤ ge) (hge : ge < c.nMTF)
    (cost : Nat → BitVec 16) (len : Nat → BitVec 8)
    (hcost : ∀ t < c.nGroups, readBytes (bytesOf m st) (2 * t) 2 = encode 16 (cost t))
    (hlen : ∀ t < c.nGroups,
      (bytesOf m c.sb)[c.so + 37708 + 258 * t + (c.mtfv[i]!).toNat]! = .val (len t)) :
    ∃ m', Reach E (2 * c.nGroups + 4) (costHead c st iter nsel totc gs ge i) m
        (costHead c st iter nsel totc gs ge (i + 1)) m' ∧
      Unchanged (fun b k => b = st ∧ k < 2 * c.nGroups) m m' ∧ AtCut E c st m' ∧
      ∀ t < c.nGroups,
        readBytes (bytesOf m' st) (2 * t) 2 = encode 16 (cost t + (len t).setWidth 16) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have hn := H.nMTF_le
  have hi' : i < c.nMTF := by omega
  have hsym := H.sym_lt i hi'
  have hin := H.nInUse_le
  have ha : c.alpha ≤ 258 := by unfold Call.alpha; omega
  have va := H.v_align
  have hcobj : Obj8 m st 12 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.cost
    exact ⟨o, ho, hl, hw, by omega⟩
  have hsb := h.locals.s_lt
  have hvb := h.locals.v_lt
  have hzb := h.locals.z_lt
  have hicv : ((c.mtfv[i]!).toBitVec).toNat = (c.mtfv[i]!).toNat := rfl
  obtain ⟨m', r, u, f⟩ := cost_tables E c st iter nsel totc gs ge i (c.mtfv[i]!).toBitVec
    (by omega) cost len c.nGroups 0 (by omega) m H.s_obj hcobj (by omega)
    (fun j _ hj => hcost j hj) (fun j _ hj => hlen j hj)
  have h1 : Reach E 1 (costHead c st iter nsel totc gs ge i) m
      (.bb1442 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
        (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) iter nsel totc gs
        (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i)) m := by
    refine Reach.block ?_
    simp only [step, costHead, bb1440, run_bind, br_sle i ge (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure]
  have h2 : Reach E 1 (.bb1442 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
        (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) iter nsel totc gs
        (BitVec.ofNat 32 ge) (BitVec.ofNat 32 i)) m
      (costInner c st iter nsel totc gs ge i 0 (c.mtfv[i]!).toBitVec) m := by
    refine Reach.block ?_
    have g1 : (gep (.mem c.vb c.vo) [(i : Int) * 2]).run m =
        .ok (.mem c.vb (c.vo + 2 * i : Nat), m) := by
      rw [gep1 H.v_obj _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3; push_cast; ring
    have l1 : (load 16 (.mem c.vb (c.vo + 2 * i : Nat)) 2).run m =
        .ok (Bits.ofBitVec (c.mtfv[i]!).toBitVec, m) :=
      load_16 H.v_obj _ _ _ (by omega) (by omega) (H.mtfv_bytes i hi')
    simp only [step, bb1442, costInner, run_bind, run_pure, bits_simp, g1, l1,
      idx32 i (by omega)]
    rfl
  have h3 : Reach E 1 (costAfter c st iter nsel totc gs ge i) m'
      (costHead c st iter nsel totc gs ge (i + 1)) m' := by
    refine Reach.block ?_
    simp only [step, costAfter, costHead, bb1465, run_bind, run_pure, bits_simp,
      inc32 i (by omega)]
  have u' : Unchanged (fun b k => b = st ∧ k < 2 * c.nGroups) m m' :=
    u.mono fun _ _ ⟨e1, _, e3⟩ => ⟨e1, e3⟩
  refine ⟨m', ?_, u', ?_, fun t ht => f t (by omega) ht⟩
  · rw [show 2 * c.nGroups + 4 = 1 + 1 + (2 * c.nGroups + 1) + 1 by omega]
    exact ((h1.trans h2).trans r).trans h3
  · exact h.unchanged u' (fun k _ e => by omega) (fun k e => by omega) (fun k _ _ e => by omega)

end Bzip2.Bridge.Fn.sendMTFValues
