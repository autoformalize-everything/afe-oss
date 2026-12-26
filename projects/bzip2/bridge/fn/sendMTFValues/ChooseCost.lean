import fn.sendMTFValues.ChooseClear
import fn.sendMTFValues.StateCost

/-!
# `sendMTFValues`: the cost of a group under each table (`compress.c:346-393`)

* `group_start`: the group's end `ge` and `cost[t] = 0` (`compress.c:348-356`);
* `cost_slow`: the loop over the group's symbols (`compress.c:389-392`), from `cost_trip`;
* `cost_fast`: the unrolled block for six tables and 50 symbols (`compress.c:358-385`), which adds
  two 16-bit sums in each word of `len_pack` and never carries between them;
* `cost_run`: either way `cost[t]` ends as the Oracle's `costOf`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- A block of the group of `k` (`nSelectors`), `totc`, `gs` and `ge`, at `compress.c:358`. -/
def costStart (c : Call) (st iter k totc gs ge : Nat) : Label :=
  .bb314 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)

/-- The choice of the best table (`compress.c:399`). -/
def bestStart (c : Call) (st iter k totc gs ge : Nat) : Label :=
  .bb1468 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)

section
variable (E : Env) (c : Call) (st iter k totc gs : Nat)

private def zeroHead (ge t : Nat) : Label :=
  .bb307 (BitVec.ofNat 32 t) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)

/-- `compress.c:356`: `cost[t] = 0`. -/
private theorem zero_run (ge : Nat) :
    ∀ n t, t + n = 6 → ∀ m, AtCut E c st m →
      ∃ m', Run E (2 * n + 1) (zeroHead c st iter k totc gs ge t) m
          (costStart c st iter k totc gs ge) m' ∧
        Unchanged (fun b i => b = st ∧ 2 * t ≤ i) m m' ∧
        ∀ j, t ≤ j → j < 6 →
          readBytes (bytesOf m' st) (2 * j) 2 = encode 16 (BitVec.ofNat 16 0) := by
  intro n
  induction n with
  | zero =>
    intro t ht m h
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, fun j h1 h2 => by omega⟩
    simp only [step, zeroHead, costStart, bb307, run_bind,
      show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega),
      show ¬ t < 6 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro t ht m h
    have hlt : t < 6 := by omega
    have hc := h.cost_obj
    obtain ⟨m1, s1, u1, r1⟩ := store16 hc (2 * t) 2 0 (by omega) (by omega)
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun _ _ ⟨e, _⟩ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    have b1 : Run E 1 (zeroHead c st iter k totc gs ge t) m (.bb309 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 t))
        m := by
      refine Run.one ?_
      simp only [step, zeroHead, bb307, run_bind,
        show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega),
        hlt, decide_true, ↓reduceIte, run_pure]
    have b2 : Run E 1 (.bb309 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 t)) m
        (zeroHead c st iter k totc gs ge (t + 1)) m1 := by
      refine Run.one ?_
      have g : (gep (.mem (st : Nat) 0) [(t : Int) * 2]).run m =
          .ok (.mem (st : Nat) (2 * t : Nat), m) := by
        rw [gep1 hc _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; push_cast; ring
      simp only [step, zeroHead, bb309, run_bind, run_pure, bits_simp,
        idx32 t (by omega), g, s1, inc32 t (by omega)]
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 h1
    refine ⟨m', ((b1.trans b2).trans r).mono (by omega),
      (u1.mono fun _ _ ⟨e, x, _⟩ => ⟨e, x⟩).trans (u.mono fun _ _ ⟨e, x⟩ => ⟨e, by omega⟩),
      fun j h2 h3 => ?_⟩
    rcases Nat.eq_or_lt_of_le h2 with e | hj
    · subst e
      rw [u.read (u1.obj8 hc).lt fun i h4 h5 x => by omega]
      exact r1
    · exact f j hj h3

/-- **`compress.c:346-356`**: with `gs < nMTF`, the group is `gs .. geOf`, and the costs start at
zero. -/
theorem group_start (hk : gs < c.nMTF) (m : Mem) (h : AtCut E c st m) :
    ∃ m', Run E 20 (groupHead c st iter k totc gs) m
        (costStart c st iter k totc gs (geOf c.nMTF gs)) m' ∧
      Unchanged (fun b i => b = st) m m' ∧ CostAt m' st 6 (fun _ => 0) := by
  have H := h.hyps
  have hn := H.nMTF_le
  have so8 := H.s_align
  have g : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
    gepN H.s_obj _ 668 _ rfl (by omega)
  have l : (load 32 (.mem c.sb (c.so + 668 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF), m) :=
    load_32 H.s_obj _ _ _ (by omega) (by omega) H.nMTF_word
  have b0 : Run E 1 (groupHead c st iter k totc gs) m (.bb296 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m := by
    refine Run.one ?_
    simp only [step, groupHead, bb291, run_bind, g, l, run_pure,
      br_sle c.nMTF gs (by omega) (by omega), show ¬ c.nMTF ≤ gs by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  have a1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 gs))
      (Bits.ofBitVec (50 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (gs + 50)), m) :=
    addN gs 50 (by omega) m
  have a2 : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 (gs + 50)))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (gs + 49)), m) := by
    have e : BitVec.ofNat 32 (gs + 50) - 1 = BitVec.ofNat 32 (gs + 49) := by
      rw [show gs + 50 = gs + 49 + 1 from rfl, ← bsW.ofNat_add_one32, BitVec.add_sub_cancel]
    rw [run_sub_nsw, e]
    rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 (gs + 50) (by omega),
      show (1 : BitVec 32).toInt = 1 from rfl]
    simp
    omega
  have z : ∀ m0, AtCut E c st m0 → ∃ m', Run E 14 (.bb306 (BitVec.ofNat 32 (geOf c.nMTF gs))
      (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m0
        (costStart c st iter k totc gs (geOf c.nMTF gs)) m' ∧
      Unchanged (fun b i => b = st) m0 m' ∧ CostAt m' st 6 (fun _ => 0) := by
    intro m0 h0
    have b : Run E 1 (.bb306 (BitVec.ofNat 32 (geOf c.nMTF gs))
        (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m0
        (zeroHead c st iter k totc gs (geOf c.nMTF gs) 0) m0 := by
      refine Run.one ?_
      simp only [step, zeroHead, bb306, run_pure]
      rfl
    obtain ⟨m', r, u, f⟩ := zero_run E c st iter k totc gs (geOf c.nMTF gs) 6 0 rfl m0 h0
    exact ⟨m', (b.trans r).mono (by omega), u.mono fun _ _ x => x.1,
      fun t ht => f t (Nat.zero_le _) ht⟩
  have c1 := bsW.sle_ofNat32 c.nMTF (gs + 49) (by omega) (by omega)
  by_cases hlast : c.nMTF ≤ gs + 49
  · have e : geOf c.nMTF gs = c.nMTF - 1 := by unfold geOf; omega
    have b1 : Run E 1 (.bb296 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m (.bb302 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m := by
      refine Run.one ?_
      simp only [step, bb296, run_bind, run_pure, bits_simp, a1, a2, g, l, c1,
        decide_eq_true hlast, Bits.run_branch, ↓reduceIte]
    have b2 : Run E 1 (.bb302 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m (.bb306
        (BitVec.ofNat 32 (geOf c.nMTF gs))
        (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m := by
      refine Run.one ?_
      have d : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF))
          (Bits.ofBitVec (1 : BitVec 32))).run m =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (c.nMTF - 1)), m) := by
        have e' : BitVec.ofNat 32 c.nMTF - 1 = BitVec.ofNat 32 (c.nMTF - 1) := by
          have : c.nMTF = c.nMTF - 1 + 1 := by omega
          conv_lhs => rw [this]
          rw [← bsW.ofNat_add_one32, BitVec.add_sub_cancel]
        rw [run_sub_nsw, e']
        rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 c.nMTF (by omega),
          show (1 : BitVec 32).toInt = 1 from rfl]
        simp
        omega
      simp only [step, bb302, run_bind, run_pure, bits_simp, g, l, d, e]
    obtain ⟨m', r, u, f⟩ := z m h
    exact ⟨m', (((b0.trans b1).trans b2).trans r).mono (by omega), u, f⟩
  · have e : geOf c.nMTF gs = gs + 49 := by unfold geOf; omega
    have b1 : Run E 1 (.bb296 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m (.bb306
        (BitVec.ofNat 32 (geOf c.nMTF gs))
        (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)) m := by
      refine Run.one ?_
      simp only [step, bb296, run_bind, run_pure, bits_simp, a1, a2, g, l, c1,
        decide_eq_false hlast, Bool.false_eq_true, Bits.run_branch, ↓reduceIte, e]
    obtain ⟨m', r, u, f⟩ := z m h
    exact ⟨m', ((b0.trans b1).trans r).mono (by omega), u, f⟩

end

/-! ### The slow loop (`compress.c:389-392`) -/

private theorem widen8 (l : Nat) (h : l < 256) :
    (BitVec.ofNat 8 l).setWidth 16 = BitVec.ofNat 16 l := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

section
variable (E : Env) (c : Call) (st iter k totc gs ge : Nat) (len : Array (Array Nat))

private theorem cost_slow (hok : LenOK len c.nGroups c.alpha) (hgs : gs ≤ ge)
    (hge : ge < c.nMTF) (m : Mem) (h : AtCut E c st m) (hl : LenAt m c len c.nGroups)
    (hz : CostAt m st 6 (fun _ => 0)) (hspan : ge - gs < 50) :
    ∃ m', Run E 1000 (.bb1439 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
          (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)
          (BitVec.ofNat 32 ge)) m (bestStart c st iter k totc gs ge) m' ∧
      Unchanged (fun b i => b = st) m m' ∧
      CostAt m' st c.nGroups (fun t => costOf c.mtfv len t gs (ge + 1 - gs)) := by
  have hg := nGroups_bounds c
  have loop : ∀ n i, i + n = ge + 1 → gs ≤ i → ∀ m0, AtCut E c st m0 →
      LenAt m0 c len c.nGroups →
      CostAt m0 st c.nGroups (fun t => costOf c.mtfv len t gs (i - gs)) →
      ∃ m', Run E (n * 16 + 1) (costHead c st (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
            (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) ge i) m0
          (bestStart c st iter k totc gs ge) m' ∧
        Unchanged (fun b i => b = st) m0 m' ∧
        CostAt m' st c.nGroups (fun t => costOf c.mtfv len t gs (ge + 1 - gs)) := by
    intro n
    induction n with
    | zero =>
      intro i hi _ m0 h0 _ hcost
      have hn := h0.hyps.nMTF_le
      have ei : i = ge + 1 := by omega
      subst ei
      refine ⟨m0, Run.one ?_, Unchanged.refl _ _, hcost⟩
      simp only [step, costHead, bestStart, bb1440, run_bind,
        br_sle (ge + 1) ge (by omega) (by omega), show ¬ ge + 1 ≤ ge by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, run_pure]
    | succ n ih =>
      intro i hi hig m0 h0 hl0 hcost
      have H := h0.hyps
      have ha := (alpha_bounds H.toInputs).2
      have hle : i ≤ ge := by omega
      have hsym : sym c.mtfv i < c.alpha := H.sym_lt i (by omega)
      have small : ∀ t < c.nGroups, (len[t]!)[sym c.mtfv i]! < 256 := fun t ht => by
        have := hok.le t ht _ hsym
        omega
      obtain ⟨m1, r1, u1, h1, f1⟩ := cost_trip E c st m0 h0 (BitVec.ofNat 32 iter)
        (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) i ge hle hge
        (fun t => BitVec.ofNat 16 (costOf c.mtfv len t gs (i - gs)))
        (fun t => BitVec.ofNat 8 ((len[t]!)[sym c.mtfv i]!)) hcost
        (fun t ht => hl0 t ht _ hsym)
      have hl1 : LenAt m1 c len c.nGroups :=
        hl0.frame u1 H.s_obj.lt ha (by omega) fun x _ _ y => by
          have := h0.locals.s_lt
          omega
      have hc1 : CostAt m1 st c.nGroups (fun t => costOf c.mtfv len t gs (i + 1 - gs)) := by
        intro t ht
        rw [f1 t ht, widen8 _ (small t ht), ← BitVec.ofNat_add]
        congr 2
        unfold costOf
        dsimp only
        rw [show i + 1 - gs = i - gs + 1 by omega, gsum_succ,
          show gs + (i - gs) = i by omega]
      obtain ⟨m', r, u, f⟩ := ih (i + 1) (by omega) (by omega) m1 h1 hl1 hc1
      have r1' : Run E (2 * c.nGroups + 4) (costHead c st (BitVec.ofNat 32 iter)
          (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) ge i) m0
          (costHead c st (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc)
            (BitVec.ofNat 32 gs) ge (i + 1)) m1 := ⟨_, le_rfl, r1⟩
      exact ⟨m', (r1'.trans r).mono (by omega), (u1.mono fun _ _ x => x.1).trans u, f⟩
  have b0 : Run E 1 (.bb1439 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
      (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
      (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m
      (costHead c st (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc)
        (BitVec.ofNat 32 gs) ge gs) m := by
    refine Run.one ?_
    simp only [step, costHead, bb1439, run_pure]
    rfl
  have c0 : CostAt m st c.nGroups (fun t => costOf c.mtfv len t gs (gs - gs)) := by
    intro t ht
    rw [Nat.sub_self]
    exact hz t (by omega)
  obtain ⟨m', r, u, f⟩ := loop (ge + 1 - gs) gs (by omega) le_rfl m h hl c0
  exact ⟨m', (b0.trans r).mono (by omega), u, f⟩

end

/-! ### The fast path (`compress.c:358-385`) -/

/-- One `BZ_ITER` (`compress.c:363-367`), as the lifted block has it, with the rest of the block
`K`. -/
private def packIter {α : Type} (arg i55 : Ptr) (gs n c0 c1 c2 : Bits 32)
    (K : Bits 32 → Bits 32 → Bits 32 → M α) : M α := do
  let i ← add true false gs n
  let w := (i.signExtend 64)
  let ix ← w.index
  let p ← gep i55 [ix * 2]
  let icv ← load 16 p 2
  let b0 ← gep arg [51640]
  let z0 := (icv.setWidth 64)
  let ix0 ← z0.index
  let r0 ← gep b0 [ix0 * 16]
  let q0 ← gep r0 []
  let v0 ← load 32 q0 8
  let s0 ← add false false c0 v0
  let b1 ← gep arg [51640]
  let z1 := (icv.setWidth 64)
  let ix1 ← z1.index
  let r1 ← gep b1 [ix1 * 16]
  let q1 ← gep r1 [4]
  let v1 ← load 32 q1 4
  let s1 ← add false false c1 v1
  let b2 ← gep arg [51640]
  let z2 := (icv.setWidth 64)
  let ix2 ← z2.index
  let r2 ← gep b2 [ix2 * 16]
  let q2 ← gep r2 [8]
  let v2 ← load 32 q2 8
  let s2 ← add false false c2 v2
  K s0 s1 s2

private def packLoop {α : Type} (arg i55 : Ptr) (gs : Bits 32)
    (K : Bits 32 → Bits 32 → Bits 32 → M α) :
    List (BitVec 32) → Bits 32 → Bits 32 → Bits 32 → M α
  | [], c0, c1, c2 => K c0 c1 c2
  | n :: ns, c0, c1, c2 =>
    packIter arg i55 gs (Bits.ofBitVec n) c0 c1 c2 (packLoop arg i55 gs K ns)

/-- The end of the block: the six 16-bit costs (`compress.c:381-383`). -/
private def packTail (arg i i51 i52 i53 i55 : Ptr)
    (i71 x_346 x_034 x_136 x_029 x_123 x_227 c0 c1 c2 : Bits 32) : M (Step Label Unit) := do
  let a0 := (c0 &&& (Bits.ofBitVec (65535 : BitVec 32)))
  let h0 := (a0.setWidth 16)
  let p0 ← gep i []
  store h0 p0 2
  let l0 ← lshr c0 (Bits.ofBitVec (16 : BitVec 32))
  let h1 := (l0.setWidth 16)
  let p1 ← gep i [2]
  store h1 p1 2
  let a1 := (c1 &&& (Bits.ofBitVec (65535 : BitVec 32)))
  let h2 := (a1.setWidth 16)
  let p2 ← gep i [4]
  store h2 p2 2
  let l1 ← lshr c1 (Bits.ofBitVec (16 : BitVec 32))
  let h3 := (l1.setWidth 16)
  let p3 ← gep i [6]
  store h3 p3 2
  let a2 := (c2 &&& (Bits.ofBitVec (65535 : BitVec 32)))
  let h4 := (a2.setWidth 16)
  let p4 ← gep i [8]
  store h4 p4 2
  let l2 ← lshr c2 (Bits.ofBitVec (16 : BitVec 32))
  let h5 := (l2.setWidth 16)
  let p5 ← gep i [10]
  store h5 p5 2
  pure (.jump (.bb1468 arg i i51 i52 i53 i55 i71 x_346 x_034 x_136 x_029 x_123 x_227))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem bb320_eq (E : Env) (arg i i51 i52 i53 i55 : Ptr)
    (i71 x_346 x_034 x_136 x_029 x_123 x_227 : Bits 32) :
    bb320 E arg i i51 i52 i53 i55 i71 x_346 x_034 x_136 x_029 x_123 x_227 =
      packLoop arg i55 x_123
        (packTail arg i i51 i52 i53 i55 i71 x_346 x_034 x_136 x_029 x_123 x_227)
        ((List.range' 0 50).map (BitVec.ofNat 32)) (Bits.ofBitVec (0 : BitVec 32))
        (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)) := by
  rfl

/-- The word `len_pack[v][j]`: two lengths, 16 bits apart. -/
private def pw (len : Array (Array Nat)) (j v : Nat) : Nat :=
  (len[2 * j]!)[v]! + 65536 * (len[2 * j + 1]!)[v]!

section
variable (E : Env) (c : Call) (st gs : Nat) (len : Array (Array Nat))

private theorem pack_iter {α : Type} (K : Bits 32 → Bits 32 → Bits 32 → M α) (m : Mem)
    (h : AtCut E c st m) (hp : PackAt m c len) (n : Nat) (hn : gs + n < c.nMTF)
    (a b d : Nat) :
    (packIter (.mem c.sb c.so) (.mem c.vb c.vo) (Bits.ofBitVec (BitVec.ofNat 32 gs))
        (Bits.ofBitVec (BitVec.ofNat 32 n)) (Bits.ofBitVec (BitVec.ofNat 32 a))
        (Bits.ofBitVec (BitVec.ofNat 32 b)) (Bits.ofBitVec (BitVec.ofNat 32 d)) K).run m =
      (K (Bits.ofBitVec (BitVec.ofNat 32 (a + pw len 0 (sym c.mtfv (gs + n)))))
        (Bits.ofBitVec (BitVec.ofNat 32 (b + pw len 1 (sym c.mtfv (gs + n)))))
        (Bits.ofBitVec (BitVec.ofNat 32 (d + pw len 2 (sym c.mtfv (gs + n)))))).run m := by
  have H := h.hyps
  have ha := (alpha_bounds H.toInputs).2
  have hmtf := H.nMTF_le
  have so8 := H.s_align
  have va := H.v_align
  have hv : sym c.mtfv (gs + n) < c.alpha := H.sym_lt _ hn
  have i1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 gs))
      (Bits.ofBitVec (BitVec.ofNat 32 n))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (gs + n)), m) := addN gs n (by omega) m
  have g1 : (gep (.mem c.vb c.vo) [((gs + n : Nat) : Int) * 2]).run m =
      .ok (.mem c.vb (c.vo + 2 * (gs + n) : Nat), m) :=
    gepN H.v_obj _ (2 * (gs + n)) _ (by push_cast; ring) (by omega)
  have l1 : (load 16 (.mem c.vb (c.vo + 2 * (gs + n) : Nat)) 2).run m =
      .ok (Bits.ofBitVec (c.mtfv[gs + n]!).toBitVec, m) :=
    load_16 H.v_obj _ _ _ (by omega) (by omega) (H.mtfv_bytes _ hn)
  have ix : (Bits.index (Bits.ofBitVec ((c.mtfv[gs + n]!).toBitVec.setWidth 64))).run m =
      .ok ((sym c.mtfv (gs + n) : Int), m) := idx16 _ m
  have g2 : (gep (.mem c.sb c.so) [51640]).run m = .ok (.mem c.sb (c.so + 51640 : Nat), m) :=
    gepN H.s_obj _ 51640 _ rfl (by omega)
  have g3 : (gep (.mem c.sb (c.so + 51640 : Nat)) [(sym c.mtfv (gs + n) : Int) * 16]).run m =
      .ok (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) : Nat), m) :=
    gepN H.s_obj _ (16 * sym c.mtfv (gs + n)) _ (by push_cast; ring) (by omega)
  have q0 : (gep (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) : Nat)) []).run m =
      .ok (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) : Nat), m) :=
    gep0 H.s_obj _ (by omega) (by omega)
  have q : ∀ (o : Nat) (d : Int), d = (o : Nat) → o ≤ 8 →
      (gep (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) : Nat)) [d]).run m =
        .ok (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) + o : Nat), m) :=
    fun o d hd ho => gepN H.s_obj _ o _ hd (by omega)
  have w0 : (load 32 (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) : Nat)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (pw len 0 (sym c.mtfv (gs + n)))), m) :=
    load_32 H.s_obj _ _ _ (by omega) (by omega) (by
      have := hp _ hv 0 (by omega)
      simpa [pw] using this)
  have w1 : (load 32 (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) + 4 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (pw len 1 (sym c.mtfv (gs + n)))), m) :=
    load_32 H.s_obj _ _ _ (by omega) (by omega) (hp _ hv 1 (by omega))
  have w2 : (load 32 (.mem c.sb (c.so + 51640 + 16 * sym c.mtfv (gs + n) + 8 : Nat)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (pw len 2 (sym c.mtfv (gs + n)))), m) :=
    load_32 H.s_obj _ _ _ (by omega) (by omega) (hp _ hv 2 (by omega))
  have s : ∀ x y : Nat, (add false false (Bits.ofBitVec (BitVec.ofNat 32 x))
      (Bits.ofBitVec (BitVec.ofNat 32 y))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (x + y)), m) := fun x y => by
    rw [run_add (by simp) (by simp), bsW.ofNat_add32]
  simp only [packIter, run_bind, bits_simp, i1, idx32 (gs + n) (by omega), g1, l1, ix, g2, g3,
    q0, w0, s, q 4 4 rfl (by omega), w1, q 8 8 rfl (by omega), w2]

private theorem pack_loop {α : Type} (K : Bits 32 → Bits 32 → Bits 32 → M α) (m : Mem)
    (h : AtCut E c st m) (hp : PackAt m c len) :
    ∀ (ns : List Nat), (∀ n ∈ ns, gs + n < c.nMTF) → ∀ a b d : Nat,
    (packLoop (.mem c.sb c.so) (.mem c.vb c.vo) (Bits.ofBitVec (BitVec.ofNat 32 gs)) K
        (ns.map (BitVec.ofNat 32)) (Bits.ofBitVec (BitVec.ofNat 32 a))
        (Bits.ofBitVec (BitVec.ofNat 32 b)) (Bits.ofBitVec (BitVec.ofNat 32 d))).run m =
      (K (Bits.ofBitVec (BitVec.ofNat 32 (a + (ns.map fun n => pw len 0 (sym c.mtfv (gs + n))).sum)))
        (Bits.ofBitVec (BitVec.ofNat 32 (b + (ns.map fun n => pw len 1 (sym c.mtfv (gs + n))).sum)))
        (Bits.ofBitVec (BitVec.ofNat 32
          (d + (ns.map fun n => pw len 2 (sym c.mtfv (gs + n))).sum)))).run m := by
  intro ns
  induction ns with
  | nil => intro _ a b d; simp [packLoop]
  | cons n ns ih =>
    intro hn a b d
    simp only [List.map_cons, packLoop]
    rw [pack_iter E c st gs len _ m h hp n (hn n (by simp)), ih (fun x hx => hn x (by simp [hx]))]
    simp only [List.sum_cons, Nat.add_assoc]

end

theorem gsum_shift (f : Nat → Nat) (a n : Nat) :
    gsum f a n = ((List.range' 0 n).map fun k => f (a + k)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gsum_succ, ih, List.range'_concat]
    simp

private theorem sum_pw (mtfv : Array UInt16) (len : Array (Array Nat)) (j gs : Nat) :
    ((List.range' 0 50).map fun n => pw len j (sym mtfv (gs + n))).sum =
      costOf mtfv len (2 * j) gs 50 + 65536 * costOf mtfv len (2 * j + 1) gs 50 := by
  unfold costOf
  rw [gsum_shift, gsum_shift]
  generalize List.range' 0 50 = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons]
    simp only [pw]
    omega

/-- The low half of a word of two sums: the low sum never carries into the high one. -/
private theorem low_half (x y : Nat) (hx : x < 65536) :
    (BitVec.ofNat 32 (x + 65536 * y) &&& (65535 : BitVec 32)).setWidth 16 = BitVec.ofNat 16 x := by
  apply BitVec.eq_of_toNat_eq
  have e : (65535 : BitVec 32).toNat = 2 ^ 16 - 1 := rfl
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, e,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem high_half (x y : Nat) (hx : x < 65536) (hy : y < 65536) :
    (BitVec.ofNat 32 (x + 65536 * y) >>> 16).setWidth 16 = BitVec.ofNat 16 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

section
variable (E : Env) (c : Call) (st iter k totc gs ge : Nat) (len : Array (Array Nat))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem cost_fast (h6 : c.nGroups = 6) (hok : LenOK len c.nGroups c.alpha)
    (hgs : gs + 49 = ge) (hge : ge < c.nMTF) (m : Mem) (h : AtCut E c st m)
    (hp : PackAt m c len) :
    ∃ m', Run E 1 (.bb320 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
          (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs)
          (BitVec.ofNat 32 ge)) m (bestStart c st iter k totc gs ge) m' ∧
      Unchanged (fun b i => b = st) m m' ∧
      CostAt m' st c.nGroups (fun t => costOf c.mtfv len t gs 50) := by
  have H := h.hyps
  have hc := h.cost_obj
  have small : ∀ t < 6, costOf c.mtfv len t gs 50 < 65536 := by
    intro t ht
    have : costOf c.mtfv len t gs 50 ≤ 50 * 17 := by
      refine gsum_le _ _ _ _ fun i _ h2 => ?_
      exact hok.le t (by omega) _ (H.sym_lt i (by omega))
    omega
  obtain ⟨m1, s1, u1, r1⟩ := store16 hc 0 2 (BitVec.ofNat 16 (costOf c.mtfv len 0 gs 50))
    (by omega) (by omega)
  have o1 := u1.obj8 hc
  obtain ⟨m2, s2, u2, r2⟩ := store16 o1 2 2 (BitVec.ofNat 16 (costOf c.mtfv len 1 gs 50))
    (by omega) (by omega)
  have o2 := u2.obj8 o1
  obtain ⟨m3, s3, u3, r3⟩ := store16 o2 4 2 (BitVec.ofNat 16 (costOf c.mtfv len 2 gs 50))
    (by omega) (by omega)
  have o3 := u3.obj8 o2
  obtain ⟨m4, s4, u4, r4⟩ := store16 o3 6 2 (BitVec.ofNat 16 (costOf c.mtfv len 3 gs 50))
    (by omega) (by omega)
  have o4 := u4.obj8 o3
  obtain ⟨m5, s5, u5, r5⟩ := store16 o4 8 2 (BitVec.ofNat 16 (costOf c.mtfv len 4 gs 50))
    (by omega) (by omega)
  have o5 := u5.obj8 o4
  obtain ⟨m6, s6, u6, r6⟩ := store16 o5 10 2 (BitVec.ofNat 16 (costOf c.mtfv len 5 gs 50))
    (by omega) (by omega)
  have gz : ∀ m0, Obj8 m0 st 12 → (gep (.mem (st : Nat) 0) []).run m0 =
      .ok (.mem (st : Nat) (0 : Nat), m0) := fun m0 o => gep0 o _ (by omega) (by omega)
  have gk : ∀ (o : Nat) (d : Int), d = (o : Nat) → o ≤ 12 → ∀ m0, Obj8 m0 st 12 →
      (gep (.mem (st : Nat) 0) [d]).run m0 = .ok (.mem (st : Nat) (o : Nat), m0) := by
    intro o d hd ho m0 ob
    subst hd
    have := gepN ob 0 o o rfl (by omega)
    simpa using this
  have sr : ∀ (x : BitVec 32) (m0 : Mem),
      (lshr (Bits.ofBitVec x) (Bits.ofBitVec (16 : BitVec 32))).run m0 =
        .ok (Bits.ofBitVec (x >>> 16), m0) := fun x m0 => by
    rw [run_lshr (by decide)]
    rfl
  refine ⟨m6, Run.one ?_, ?_, ?_⟩
  · show (bb320 E _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
    rw [bb320_eq]
    have z : (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBitVec (BitVec.ofNat 32 0) := rfl
    rw [z, pack_loop E c st gs len _ m h hp _ (fun n hn => by
      have := List.mem_range'_1.mp hn
      omega)]
    simp only [Nat.zero_add, sum_pw]
    simp only [packTail, bestStart, run_bind, run_pure, bits_simp, sr,
      low_half _ _ (small _ (by omega : 2 * 0 < 6)),
      low_half _ _ (small _ (by omega : 2 * 1 < 6)),
      low_half _ _ (small _ (by omega : 2 * 2 < 6)),
      high_half _ _ (small _ (by omega : 2 * 0 < 6)) (small _ (by omega : 2 * 0 + 1 < 6)),
      high_half _ _ (small _ (by omega : 2 * 1 < 6)) (small _ (by omega : 2 * 1 + 1 < 6)),
      high_half _ _ (small _ (by omega : 2 * 2 < 6)) (small _ (by omega : 2 * 2 + 1 < 6)),
      show 2 * 0 = 0 from rfl, show 0 + 1 = 1 from rfl, show 2 * 1 = 2 from rfl,
      show 2 + 1 = 3 from rfl, show 2 * 2 = 4 from rfl, show 4 + 1 = 5 from rfl]
    have s1' : (store (Bits.ofBitVec (BitVec.ofNat 16 (costOf c.mtfv len 0 gs 50)))
        (.mem (st : Nat) (0 : Nat)) 2).run m = .ok ((), m1) := s1
    simp only [gz m hc, s1', run_bind, gk 2 2 rfl (by omega) m1 o1, s2,
      gk 4 4 rfl (by omega) m2 o2, s3, gk 6 6 rfl (by omega) m3 o3, s4,
      gk 8 8 rfl (by omega) m4 o4, s5, gk 10 10 rfl (by omega) m5 o5, s6, run_pure]
  · exact (((((u1.mono fun _ _ x => x.1).trans (u2.mono fun _ _ x => x.1)).trans
      (u3.mono fun _ _ x => x.1)).trans (u4.mono fun _ _ x => x.1)).trans
      (u5.mono fun _ _ x => x.1)).trans (u6.mono fun _ _ x => x.1)
  · intro t ht
    rw [h6] at ht
    have t6 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases t6 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [u6.read o5.lt fun i _ _ x => by omega, u5.read o4.lt fun i _ _ x => by omega,
        u4.read o3.lt fun i _ _ x => by omega, u3.read o2.lt fun i _ _ x => by omega,
        u2.read o1.lt fun i _ _ x => by omega]
      exact r1
    · rw [u6.read o5.lt fun i _ _ x => by omega, u5.read o4.lt fun i _ _ x => by omega,
        u4.read o3.lt fun i _ _ x => by omega, u3.read o2.lt fun i _ _ x => by omega]
      exact r2
    · rw [u6.read o5.lt fun i _ _ x => by omega, u5.read o4.lt fun i _ _ x => by omega,
        u4.read o3.lt fun i _ _ x => by omega]
      exact r3
    · rw [u6.read o5.lt fun i _ _ x => by omega, u5.read o4.lt fun i _ _ x => by omega]
      exact r4
    · rw [u6.read o5.lt fun i _ _ x => by omega]
      exact r5
    · exact r6

/-- **The costs of a group** (`compress.c:358-393`): by the fast path for six tables and 50
symbols, else by the loop, `cost[t]` ends as the Oracle's cost of the group under table `t`. -/
theorem cost_run (hok : LenOK len c.nGroups c.alpha) (hgs : gs ≤ ge) (hge : ge < c.nMTF)
    (hspan : ge - gs < 50) (m : Mem) (h : AtCut E c st m) (hl : LenAt m c len c.nGroups)
    (hp : c.nGroups = 6 → PackAt m c len) (hz : CostAt m st 6 (fun _ => 0)) :
    ∃ m', Run E 1100 (costStart c st iter k totc gs ge) m (bestStart c st iter k totc gs ge) m' ∧
      Unchanged (fun b i => b = st) m m' ∧
      CostAt m' st c.nGroups (fun t => costOf c.mtfv len t gs (ge + 1 - gs)) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have hn := H.nMTF_le
  have six : (BitVec.ofNat 32 c.nGroups == (6 : BitVec 32)) = decide (c.nGroups = 6) := by
    have : ∀ k < 7, (BitVec.ofNat 32 k == (6 : BitVec 32)) = decide (k = 6) := by decide
    exact this _ (by omega)
  have slow := cost_slow E c st iter k totc gs ge len hok hgs hge m h hl hz hspan
  by_cases h6 : c.nGroups = 6
  swap
  · have b1 : Run E 1 (costStart c st iter k totc gs ge) m (.bb1439 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m := by
      refine Run.one ?_
      simp only [step, costStart, bb314, run_bind, run_pure, bits_simp, six, decide_eq_false h6,
        Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
    obtain ⟨m', r, u, f⟩ := slow
    exact ⟨m', (b1.trans r).mono (by omega), u, f⟩
  have b1 : Run E 1 (costStart c st iter k totc gs ge) m (.bb316 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m := by
    refine Run.one ?_
    simp only [step, costStart, bb314, run_bind, run_pure, bits_simp, six, decide_eq_true h6,
      Bits.run_branch, ↓reduceIte]
  have d : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 ge))
      (Bits.ofBitVec (BitVec.ofNat 32 gs))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (ge - gs)), m) := by
    have e : BitVec.ofNat 32 ge - BitVec.ofNat 32 gs = BitVec.ofNat 32 (ge - gs) := by
      have : BitVec.ofNat 32 ge = BitVec.ofNat 32 (ge - gs) + BitVec.ofNat 32 gs := by
        rw [bsW.ofNat_add32, Nat.sub_add_cancel hgs]
      rw [this, BitVec.add_sub_cancel]
    rw [run_sub_nsw, e]
    rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 ge (by omega), bsW.toInt_ofNat32 gs (by omega)]
    simp
    omega
  have a : (add true false (Bits.ofBitVec (BitVec.ofNat 32 (ge - gs)))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (ge - gs + 1)), m) := inc32 _ (by omega) m
  have q : ((50 : BitVec 32) == BitVec.ofNat 32 (ge - gs + 1)) = decide (gs + 49 = ge) := by
    have : ∀ j < 51, ((50 : BitVec 32) == BitVec.ofNat 32 j) = decide (j = 50) := by decide
    rw [this _ (by omega)]
    congr 1
    apply propext
    omega
  by_cases h50 : gs + 49 = ge
  · have b2 : Run E 1 (.bb316 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m
        (.bb320 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m := by
      refine Run.one ?_
      simp only [step, bb316, run_bind, run_pure, bits_simp, d, a, q, decide_eq_true h50,
        Bits.run_branch, ↓reduceIte]
    obtain ⟨m', r, u, f⟩ := cost_fast E c st iter k totc gs ge len h6 hok h50 hge m h (hp h6)
    refine ⟨m', ((b1.trans b2).trans r).mono (by omega), u, ?_⟩
    rw [show ge + 1 - gs = 50 by omega]
    exact f
  · have b2 : Run E 1 (.bb316 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m
        (.bb1439 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m := by
      refine Run.one ?_
      simp only [step, bb316, run_bind, run_pure, bits_simp, d, a, q, decide_eq_false h50,
        Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
    obtain ⟨m', r, u, f⟩ := slow
    exact ⟨m', ((b1.trans b2).trans r).mono (by omega), u, f⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
