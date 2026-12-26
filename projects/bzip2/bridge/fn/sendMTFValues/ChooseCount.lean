import fn.sendMTFValues.ChooseCost

/-!
# `sendMTFValues`: counting a group's symbols for its table (`compress.c:410-432`)

* `count_cell`: one `rfreq[bt][v]++`;
* `count_fast`: the unrolled block for six tables and 50 symbols (`compress.c:410-427`);
* `count_slow`: the loop (`compress.c:430-431`);
* `count_run`: either way `rfreq` ends as the Oracle's `countRange` of the group.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops

/-- The block at the group's end (`compress.c:434`): `k` and `totc` are already those of the
next group. -/
def groupEnd (c : Call) (st iter k totc ge : Nat) : Label :=
  .bb2069 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)

/-- The test of the fast counting path (`compress.c:410`), taken with six tables. -/
def countTest (c : Call) (st iter k totc gs ge bt : Nat) : Label :=
  .bb1497 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 gs)
    (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)

/-- The slow counting loop (`compress.c:430`). -/
def countSlow (c : Call) (st iter k totc gs ge bt : Nat) : Label :=
  .bb2052 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 gs)
    (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)

section
variable (E : Env) (c : Call) (st : Nat)

/-- **`rfreq[bt][v]++`**: the load and the store, and what `rfreq` holds after. -/
private theorem count_cell (bt v n : Nat) (hbt : bt < c.nGroups) (hv : v < c.alpha)
    (hn : n < 1000000) (rf : Array (Array Nat)) (hok : CountsOK rf c.nGroups c.alpha n) (m : Mem)
    (h : AtCut E c st m) (hr : RfAt m c rf) :
    ∃ x m', x + 1 < 2 ^ 31 ∧
      (load 32 (.mem c.sb (c.so + 45448 + 1032 * bt + 4 * v : Nat)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 x), m) ∧
      (store (Bits.ofBitVec (BitVec.ofNat 32 (x + 1)))
        (.mem c.sb (c.so + 45448 + 1032 * bt + 4 * v : Nat)) 4).run m = .ok ((), m') ∧
      AtCut E c st m' ∧ Unchanged (InField c 45448 6192) m m' ∧ RfAt m' c (bump bt v rf) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have ha := (alpha_bounds H.toInputs).2
  have so8 := H.s_align
  have xle := hok.le bt hbt v hv
  obtain ⟨m', s, u, r⟩ := store32 H.s_obj (c.so + 45448 + 1032 * bt + 4 * v) 4
    (BitVec.ofNat 32 ((rf[bt]!)[v]! + 1)) (by omega) (by omega)
  have u' : Unchanged (InField c 45448 6192) m m' := u.mono fun _ _ ⟨e, x, y⟩ =>
    ⟨e, by omega, by omega⟩
  refine ⟨(rf[bt]!)[v]!, m', by omega,
    load_32 H.s_obj _ _ _ (by omega) (by omega) (hr bt hbt v hv), s,
    h.of_chooseWrites (u'.mono fun _ _ x => Or.inr (Or.inr (Or.inl x))), u', ?_⟩
  intro t ht w hw
  have hbt' : bt < rf.size := by rw [hok.shape.1]; exact hbt
  have hv' : v < (rf[bt]!).size := by rw [hok.shape.2 bt hbt']; exact hv
  rw [bump_get _ _ _ _ _ hbt' hv']
  by_cases e : bt = t ∧ v = w
  · obtain ⟨rfl, rfl⟩ := e
    simpa using r
  · rw [if_neg e, Nat.add_zero, u.read H.s_obj.lt fun i x y z => by omega]
    exact hr t ht w hw

/-- One `BZ_ITUR` (`compress.c:413`), as the lifted block has it, with the rest of the block
`K`. -/
private def countIter {α : Type} (arg i55 : Ptr) (gs bt n : Bits 32) (K : M α) : M α := do
  let b ← gep arg [45448]
  let w := (bt.signExtend 64)
  let ix ← w.index
  let row ← gep b [ix * 1032]
  let i ← add true false gs n
  let z := (i.signExtend 64)
  let ix2 ← z.index
  let p ← gep i55 [ix2 * 2]
  let icv ← load 16 p 2
  let y := (icv.setWidth 64)
  let ix3 ← y.index
  let q ← gep row [ix3 * 4]
  let x ← load 32 q 4
  let x1 ← add true false x (Bits.ofBitVec (1 : BitVec 32))
  store x1 q 4
  K

private def countLoop {α : Type} (arg i55 : Ptr) (gs bt : Bits 32) (K : M α) :
    List (BitVec 32) → M α
  | [] => K
  | n :: ns => countIter arg i55 gs bt (Bits.ofBitVec n) (countLoop arg i55 gs bt K ns)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem bb1501_eq (E : Env) (arg i i51 i52 i53 i55 : Ptr)
    (i71 x_346 x_034 x_123 x_227 x_030 i1486 i1495 : Bits 32) :
    bb1501 E arg i i51 i52 i53 i55 i71 x_346 x_034 x_123 x_227 x_030 i1486 i1495 =
      countLoop arg i55 x_123 x_030
        (pure (.jump (.bb2069 arg i i51 i52 i53 i55 i71 x_346 x_034 x_227 i1486 i1495)))
        ((List.range' 0 50).map (BitVec.ofNat 32)) := by
  rfl

/-- One symbol of the block, counted for table `bt`, from the load of the symbol on. -/
private theorem count_iter {α : Type} (K : M α) (gs n bt cnt : Nat) (hbt : bt < c.nGroups)
    (hi : gs + n < c.nMTF) (hcnt : cnt < 1000000) (rf : Array (Array Nat))
    (hok : CountsOK rf c.nGroups c.alpha cnt) (m : Mem) (h : AtCut E c st m) (hr : RfAt m c rf) :
    ∃ m', (countIter (.mem c.sb c.so) (.mem c.vb c.vo) (Bits.ofBitVec (BitVec.ofNat 32 gs))
        (Bits.ofBitVec (BitVec.ofNat 32 bt)) (Bits.ofBitVec (BitVec.ofNat 32 n)) K).run m =
        K.run m' ∧
      AtCut E c st m' ∧ Unchanged (InField c 45448 6192) m m' ∧
      RfAt m' c (bump bt (sym c.mtfv (gs + n)) rf) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have ha := (alpha_bounds H.toInputs).2
  have hmtf := H.nMTF_le
  have va := H.v_align
  have hv : sym c.mtfv (gs + n) < c.alpha := H.sym_lt _ hi
  obtain ⟨x, m', hx, l2, s2, h', u, r⟩ := count_cell E c st bt (sym c.mtfv (gs + n)) cnt hbt hv
    hcnt rf hok m h hr
  have g0 : (gep (.mem c.sb c.so) [45448]).run m = .ok (.mem c.sb (c.so + 45448 : Nat), m) :=
    gepN H.s_obj _ 45448 _ rfl (by omega)
  have g1 : (gep (.mem c.sb (c.so + 45448 : Nat)) [(bt : Int) * 1032]).run m =
      .ok (.mem c.sb (c.so + 45448 + 1032 * bt : Nat), m) :=
    gepN H.s_obj _ (1032 * bt) _ (by omega) (by omega)
  have i1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 gs))
      (Bits.ofBitVec (BitVec.ofNat 32 n))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (gs + n)), m) := addN gs n (by omega) m
  have g2 : (gep (.mem c.vb c.vo) [((gs + n : Nat) : Int) * 2]).run m =
      .ok (.mem c.vb (c.vo + 2 * (gs + n) : Nat), m) :=
    gepN H.v_obj _ (2 * (gs + n)) _ (by push_cast; ring) (by omega)
  have l1 : (load 16 (.mem c.vb (c.vo + 2 * (gs + n) : Nat)) 2).run m =
      .ok (Bits.ofBitVec (c.mtfv[gs + n]!).toBitVec, m) :=
    load_16 H.v_obj _ _ _ (by omega) (by omega) (H.mtfv_bytes _ hi)
  have ix : (Bits.index (Bits.ofBitVec ((c.mtfv[gs + n]!).toBitVec.setWidth 64))).run m =
      .ok ((sym c.mtfv (gs + n) : Int), m) := idx16 _ m
  have g3 : (gep (.mem c.sb (c.so + 45448 + 1032 * bt : Nat))
      [(sym c.mtfv (gs + n) : Int) * 4]).run m =
      .ok (.mem c.sb (c.so + 45448 + 1032 * bt + 4 * sym c.mtfv (gs + n) : Nat), m) :=
    gepN H.s_obj _ (4 * sym c.mtfv (gs + n)) _ (by push_cast; ring) (by omega)
  have a1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 x))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (x + 1)), m) := inc32 x hx m
  refine ⟨m', ?_, h', u, r⟩
  simp only [countIter, run_bind, bits_simp, g0, idx32 bt (by omega), g1, i1,
    idx32 (gs + n) (by omega), g2, l1, ix, g3, l2, a1, s2]

private theorem count_loop {α : Type} (K : M α) (gs bt : Nat) (hbt : bt < c.nGroups)
    (rf0 : Array (Array Nat)) :
    ∀ (ns : List Nat), (∀ n ∈ ns, gs + n < c.nMTF) → ∀ (cnt : Nat) (rf : Array (Array Nat)),
      cnt + ns.length < 1000000 → CountsOK rf c.nGroups c.alpha cnt → ∀ m, AtCut E c st m →
      RfAt m c rf →
      ∃ m', (countLoop (.mem c.sb c.so) (.mem c.vb c.vo) (Bits.ofBitVec (BitVec.ofNat 32 gs))
          (Bits.ofBitVec (BitVec.ofNat 32 bt)) K (ns.map (BitVec.ofNat 32))).run m = K.run m' ∧
        AtCut E c st m' ∧ Unchanged (InField c 45448 6192) m m' ∧
        RfAt m' c (ns.foldl (fun r n => bump bt (sym c.mtfv (gs + n)) r) rf) := by
  intro ns
  induction ns with
  | nil =>
    intro _ cnt rf _ _ m h hr
    exact ⟨m, rfl, h, Unchanged.refl _ _, hr⟩
  | cons n ns ih =>
    intro hn cnt rf hcnt hok m h hr
    simp only [List.length_cons] at hcnt
    have hi := hn n (by simp)
    obtain ⟨m1, e1, h1, u1, r1⟩ := count_iter E c st
      (countLoop (.mem c.sb c.so) (.mem c.vb c.vo) (Bits.ofBitVec (BitVec.ofNat 32 gs))
        (Bits.ofBitVec (BitVec.ofNat 32 bt)) K (ns.map (BitVec.ofNat 32)))
      gs n bt cnt hbt hi (by omega) rf hok m h hr
    obtain ⟨m', e, h', u, r⟩ := ih (fun x hx => hn x (by simp [hx])) (cnt + 1) _ (by omega)
      (hok.bump bt _ hbt (h.hyps.sym_lt _ hi)) m1 h1 r1
    refine ⟨m', ?_, h', u1.trans u, r⟩
    simp only [List.map_cons, countLoop]
    rw [e1, e]

theorem countRange_shift (mtfv : Array UInt16) (bt gs n : Nat) (rf : Array (Array Nat)) :
    countRange mtfv bt gs n rf =
      (List.range' 0 n).foldl (fun r k => bump bt (sym mtfv (gs + k)) r) rf := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countRange_succ, ih, List.range'_concat]
    simp

variable (iter k totc gs ge bt : Nat)

private theorem count_slow (hbt : bt < c.nGroups) (hgs : gs ≤ ge) (hge : ge < c.nMTF)
    (hspan : ge - gs < 50) (cnt : Nat) (hcnt : cnt + 50 < 1000000) (rf : Array (Array Nat))
    (hok : CountsOK rf c.nGroups c.alpha cnt) (m : Mem) (h : AtCut E c st m) (hr : RfAt m c rf) :
    ∃ m', Run E 200 (countSlow c st iter k totc gs ge bt) m (groupEnd c st iter k totc ge) m' ∧
      Unchanged (InField c 45448 6192) m m' ∧
      RfAt m' c (countRange c.mtfv bt gs (ge + 1 - gs) rf) := by
  have hg := nGroups_bounds c
  have head : ∀ i, Label := fun i => .bb2053 (BitVec.ofNat 32 i) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
    (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc)
    (BitVec.ofNat 32 k)
  have loop : ∀ n i, i + n = ge + 1 → gs ≤ i → ∀ m0, AtCut E c st m0 →
      RfAt m0 c (countRange c.mtfv bt gs (i - gs) rf) →
      ∃ m', Run E (n * 2 + 1) (.bb2053 (BitVec.ofNat 32 i) (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
            (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)) m0
          (groupEnd c st iter k totc ge) m' ∧
        Unchanged (InField c 45448 6192) m0 m' ∧
        RfAt m' c (countRange c.mtfv bt gs (ge + 1 - gs) rf) := by
    intro n
    induction n with
    | zero =>
      intro i hi _ m0 h0 hr0
      have hn := h0.hyps.nMTF_le
      have ei : i = ge + 1 := by omega
      subst ei
      refine ⟨m0, Run.one ?_, Unchanged.refl _ _, hr0⟩
      simp only [step, groupEnd, bb2053, run_bind,
        br_sle (ge + 1) ge (by omega) (by omega), show ¬ ge + 1 ≤ ge by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, run_pure]
    | succ n ih =>
      intro i hi hig m0 h0 hr0
      have H := h0.hyps
      have ha := (alpha_bounds H.toInputs).2
      have hmtf := H.nMTF_le
      have va := H.v_align
      have hle : i ≤ ge := by omega
      have hin : i < c.nMTF := by omega
      have hsym : sym c.mtfv i < c.alpha := H.sym_lt i hin
      have ok0 : CountsOK (countRange c.mtfv bt gs (i - gs) rf) c.nGroups c.alpha
          (cnt + (i - gs)) :=
        hok.countRange bt gs _ hbt fun j h1 h2 => H.sym_lt j (by omega)
      obtain ⟨x, m1, hx, l2, s2, h1, u1, r1⟩ := count_cell E c st bt (sym c.mtfv i)
        (cnt + (i - gs)) hbt hsym (by omega) _ ok0 m0 h0 hr0
      have next : countRange c.mtfv bt gs (i + 1 - gs) rf =
          bump bt (sym c.mtfv i) (countRange c.mtfv bt gs (i - gs) rf) := by
        rw [show i + 1 - gs = i - gs + 1 by omega, countRange_succ,
          show gs + (i - gs) = i by omega]
      rw [← next] at r1
      have b1 : Run E 1 (.bb2053 (BitVec.ofNat 32 i) (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)) m0
          (.bb2055 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 i)) m0 := by
        refine Run.one ?_
        simp only [step, bb2053, run_bind, br_sle i ge (by omega) (by omega), hle,
          decide_true, ↓reduceIte, run_pure]
      have b2 : Run E 1 (.bb2055 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 i)) m0
          (.bb2053 (BitVec.ofNat 32 (i + 1)) (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)) m1 := by
        refine Run.one ?_
        have g0 : (gep (.mem c.sb c.so) [45448]).run m0 =
            .ok (.mem c.sb (c.so + 45448 : Nat), m0) :=
          gepN H.s_obj _ 45448 _ rfl (by omega)
        have g1 : (gep (.mem c.sb (c.so + 45448 : Nat)) [(bt : Int) * 1032]).run m0 =
            .ok (.mem c.sb (c.so + 45448 + 1032 * bt : Nat), m0) :=
          gepN H.s_obj _ (1032 * bt) _ (by omega) (by omega)
        have g2 : (gep (.mem c.vb c.vo) [(i : Int) * 2]).run m0 =
            .ok (.mem c.vb (c.vo + 2 * i : Nat), m0) :=
          gepN H.v_obj _ (2 * i) _ (by push_cast; ring) (by omega)
        have l1 : (load 16 (.mem c.vb (c.vo + 2 * i : Nat)) 2).run m0 =
            .ok (Bits.ofBitVec (c.mtfv[i]!).toBitVec, m0) :=
          load_16 H.v_obj _ _ _ (by omega) (by omega) (H.mtfv_bytes _ hin)
        have ix : (Bits.index (Bits.ofBitVec ((c.mtfv[i]!).toBitVec.setWidth 64))).run m0 =
            .ok ((sym c.mtfv i : Int), m0) := idx16 _ m0
        have g3 : (gep (.mem c.sb (c.so + 45448 + 1032 * bt : Nat))
            [(sym c.mtfv i : Int) * 4]).run m0 =
            .ok (.mem c.sb (c.so + 45448 + 1032 * bt + 4 * sym c.mtfv i : Nat), m0) :=
          gepN H.s_obj _ (4 * sym c.mtfv i) _ (by push_cast; ring) (by omega)
        have a1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 x))
            (Bits.ofBitVec (1 : BitVec 32))).run m0 =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (x + 1)), m0) := inc32 x hx m0
        have a2 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 i))
            (Bits.ofBitVec (1 : BitVec 32))).run m1 =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (i + 1)), m1) := inc32 i (by omega) m1
        simp only [step, bb2055, run_bind, run_pure, bits_simp, g0, idx32 bt (by omega), g1,
          idx32 i (by omega), g2, l1, ix, g3, l2, a1, s2, a2]
      obtain ⟨m', r, u, f⟩ := ih (i + 1) (by omega) (by omega) m1 h1 r1
      exact ⟨m', ((b1.trans b2).trans r).mono (by omega), u1.trans u, f⟩
  have b0 : Run E 1 (countSlow c st iter k totc gs ge bt) m (.bb2053 (BitVec.ofNat 32 gs)
      (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 ge)
      (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k)) m := by
    refine Run.one ?_
    simp only [step, countSlow, bb2052, run_pure]
    rfl
  have r0 : RfAt m c (countRange c.mtfv bt gs (gs - gs) rf) := by
    rw [Nat.sub_self]
    exact hr
  obtain ⟨m', r, u, f⟩ := loop (ge + 1 - gs) gs (by omega) le_rfl m h r0
  exact ⟨m', (b0.trans r).mono (by omega), u, f⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem count_fast (hbt : bt < c.nGroups) (hgs : gs + 49 = ge) (hge : ge < c.nMTF)
    (cnt : Nat) (hcnt : cnt + 50 < 1000000) (rf : Array (Array Nat))
    (hok : CountsOK rf c.nGroups c.alpha cnt) (m : Mem) (h : AtCut E c st m) (hr : RfAt m c rf) :
    ∃ m', Run E 1 (.bb1501 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
          (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc)
          (BitVec.ofNat 32 k)) m (groupEnd c st iter k totc ge) m' ∧
      Unchanged (InField c 45448 6192) m m' ∧ RfAt m' c (countRange c.mtfv bt gs 50 rf) := by
  obtain ⟨m', e, -, u, r⟩ := count_loop E c st
    (pure (Step.jump (groupEnd c st iter k totc ge)) : M (Step Label Unit)) gs bt hbt rf (List.range' 0 50)
    (fun n hn => by
      have := List.mem_range'_1.mp hn
      omega) cnt rf (by simpa using hcnt) hok m h hr
  rw [← countRange_shift] at r
  refine ⟨m', Run.one ?_, u, r⟩
  show (bb1501 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
  rw [bb1501_eq]
  exact e

/-- The test of the fast path, and then either way of counting (`compress.c:410-432`). -/
theorem count_run (hbt : bt < c.nGroups) (hgs : gs ≤ ge) (hge : ge < c.nMTF)
    (hspan : ge - gs < 50) (cnt : Nat) (hcnt : cnt + 50 < 1000000) (rf : Array (Array Nat))
    (hok : CountsOK rf c.nGroups c.alpha cnt) (m : Mem) (h : AtCut E c st m) (hr : RfAt m c rf) :
    ∃ m', Run E 300 (if c.nGroups = 6 then countTest c st iter k totc gs ge bt
          else countSlow c st iter k totc gs ge bt) m (groupEnd c st iter k totc ge) m' ∧
      Unchanged (InField c 45448 6192) m m' ∧
      RfAt m' c (countRange c.mtfv bt gs (ge + 1 - gs) rf) := by
  have hmtf := h.hyps.nMTF_le
  have slow := count_slow E c st iter k totc gs ge bt hbt hgs hge hspan cnt hcnt rf hok m h hr
  split
  swap
  · obtain ⟨m', r, u, f⟩ := slow
    exact ⟨m', r.mono (by omega), u, f⟩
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
  · have b1 : Run E 1 (countTest c st iter k totc gs ge bt) m (.bb1501 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 gs)
        (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 k))
        m := by
      refine Run.one ?_
      simp only [step, countTest, bb1497, run_bind, run_pure, bits_simp, d, a, q,
        decide_eq_true h50, Bits.run_branch, ↓reduceIte]
    obtain ⟨m', r, u, f⟩ := count_fast E c st iter k totc gs ge bt hbt h50 hge cnt hcnt rf hok
      m h hr
    refine ⟨m', (b1.trans r).mono (by omega), u, ?_⟩
    rw [show ge + 1 - gs = 50 by omega]
    exact f
  · have b1 : Run E 1 (countTest c st iter k totc gs ge bt) m
        (countSlow c st iter k totc gs ge bt) m := by
      refine Run.one ?_
      simp only [step, countTest, countSlow, bb1497, run_bind, run_pure, bits_simp, d, a, q,
        decide_eq_false h50, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
    obtain ⟨m', r, u, f⟩ := slow
    exact ⟨m', (b1.trans r).mono (by omega), u, f⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
