import fn.sendMTFValues.ChooseCount

/-!
# `sendMTFValues`: the loop over the groups of 50 symbols (`compress.c:342-435`)

* `best_run`: the table of least cost (`compress.c:399-401`);
* `record_run`: `totc`, `fave[bt]++`, `selector[nSelectors] = bt` (`compress.c:402-405`);
* `group_run`: one group, from the costs to the counts, is the Oracle's `grp`;
* `groups_run`: all of them, leaving `selector` and `rfreq` as the Oracle's `grps`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops
open Bzip2.Proofs.Huffman.Choose (bestTable)

/-- The exit of the loop over the groups (`compress.c:436`). -/
def groupsExit (c : Call) (st iter k totc : Nat) : Label :=
  .bb2071 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc)

section
variable (E : Env) (c : Call) (st iter k totc gs ge : Nat)

private def bestHead (bc bt t : Nat) : Label :=
  .bb1469 (BitVec.ofNat 32 bc) (BitVec.ofNat 32 bt) (BitVec.ofNat 32 t)
    (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)

private def bestEnd (bc bt : Nat) : Label :=
  .bb1485 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
    (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bc)
    (BitVec.ofNat 32 bt)

private theorem zext_cost (x : Nat) (h : x < 65536) :
    (BitVec.ofNat 16 x).setWidth 32 = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

private theorem best_trip (m : Mem) (h : AtCut E c st m) (cost : Nat → Nat)
    (hc : CostAt m st c.nGroups cost) (hb : ∀ t < c.nGroups, cost t ≤ 850) :
    ∀ n t, t + n = c.nGroups → ∀ bc bt, bc ≤ 999999999 → ∀ r,
      (List.range' t n).foldl (bestStep cost) (bc, bt) = r →
      Run E (4 * n + 1) (bestHead c st iter k totc gs ge bc bt t) m
        (bestEnd c st iter k totc gs ge r.1 r.2) m := by
  have hg := nGroups_bounds c
  have hcobj := h.cost_obj
  intro n
  induction n with
  | zero =>
    intro t ht bc bt _ r hr
    subst hr
    refine Run.one ?_
    simp only [step, bestHead, bestEnd, bb1469, run_bind, br_slt t c.nGroups (by omega)
      (by omega), show ¬ t < c.nGroups by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
      run_pure, List.range'_zero, List.foldl_nil]
  | succ n ih =>
    intro t ht bc bt hbc r hr
    have hlt : t < c.nGroups := by omega
    have hx := hb t hlt
    rw [List.range'_succ, List.foldl_cons] at hr
    have b1 : Run E 1 (bestHead c st iter k totc gs ge bc bt t) m (.bb1471 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bc)
        (BitVec.ofNat 32 bt) (BitVec.ofNat 32 t)) m := by
      refine Run.one ?_
      simp only [step, bestHead, bb1469, run_bind, br_slt t c.nGroups (by omega) (by omega), hlt,
        decide_true, ↓reduceIte, run_pure]
    have g : (gep (.mem (st : Nat) 0) [(t : Int) * 2]).run m =
        .ok (.mem (st : Nat) (2 * t : Nat), m) := by
      rw [gep1 hcobj _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3; push_cast; ring
    have l : (load 16 (.mem (st : Nat) (2 * t : Nat)) 2).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 16 (cost t)), m) :=
      load_16 hcobj _ _ _ (by omega) (by omega) (hc t hlt)
    have z := zext_cost (cost t) (by omega)
    have cmp : BitVec.slt (BitVec.ofNat 32 (cost t)) (BitVec.ofNat 32 bc) =
        decide (cost t < bc) := slt_ofNat32 _ _ (by omega) (by omega)
    have join : ∀ bc' bt' : Nat, Run E 1 (.bb1483 (BitVec.ofNat 32 bc') (BitVec.ofNat 32 bt')
        (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 t)) m
        (bestHead c st iter k totc gs ge bc' bt' (t + 1)) m := by
      intro bc' bt'
      refine Run.one ?_
      simp only [step, bestHead, bb1483, run_bind, run_pure, bits_simp, inc32 t (by omega)]
    by_cases x : cost t < bc
    · have e : bestStep cost (bc, bt) t = (cost t, t) := by simp [bestStep, x]
      rw [e] at hr
      have b2 : Run E 1 (.bb1471 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bc)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 t)) m (.bb1477 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 t)) m := by
        refine Run.one ?_
        simp only [step, bb1471, run_bind, run_pure, bits_simp, idx32 t (by omega), g, l, z, cmp,
          decide_eq_true x, Bits.run_branch, ↓reduceIte]
      have b3 : Run E 1 (.bb1477 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 t)) m (.bb1483 (BitVec.ofNat 32 (cost t)) (BitVec.ofNat 32 t)
          (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 t)) m := by
        refine Run.one ?_
        simp only [step, bb1477, run_bind, run_pure, bits_simp, idx32 t (by omega), g, l, z]
      have r' := ih (t + 1) (by omega) (cost t) t (by omega) r hr
      exact ((((b1.trans b2).trans b3).trans (join _ _)).trans r').mono (by omega)
    · have e : bestStep cost (bc, bt) t = (bc, bt) := by simp [bestStep, x]
      rw [e] at hr
      have b2 : Run E 1 (.bb1471 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 bc)
          (BitVec.ofNat 32 bt) (BitVec.ofNat 32 t)) m
          (.bb1483 (BitVec.ofNat 32 bc) (BitVec.ofNat 32 bt)
          (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
          (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)
          (BitVec.ofNat 32 t)) m := by
        refine Run.one ?_
        simp only [step, bb1471, run_bind, run_pure, bits_simp, idx32 t (by omega), g, l, z, cmp,
          decide_eq_false x, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
      have r' := ih (t + 1) (by omega) bc bt hbc r hr
      exact (((b1.trans b2).trans (join _ _)).trans r').mono (by omega)

/-- **The best table** (`compress.c:399-401`): the first of least cost, as the fold of
`bestStep`. -/
private theorem best_run (m : Mem) (h : AtCut E c st m) (cost : Nat → Nat)
    (hc : CostAt m st c.nGroups cost) (hb : ∀ t < c.nGroups, cost t ≤ 850) (r : Nat × Nat)
    (hr : (List.range' 0 c.nGroups).foldl (bestStep cost) (999999999, 0) = r) :
    Run E 30 (bestStart c st iter k totc gs ge) m (bestEnd c st iter k totc gs ge r.1 r.2) m := by
  have hg := nGroups_bounds c
  have hcobj := h.cost_obj
  have x0 := hb 0 (by omega)
  have b0 : Run E 1 (bestStart c st iter k totc gs ge) m (.bb1469
      (BitVec.ofNat 32 999999999) (BitVec.ofInt 32 (-1)) (BitVec.ofNat 32 0)
      (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m := by
    refine Run.one ?_
    simp only [step, bestStart, bb1468, run_pure]
    rfl
  have g : (gep (.mem (st : Nat) 0) [((0 : Nat) : Int) * 2]).run m =
      .ok (.mem (st : Nat) (0 : Nat), m) := by
    rw [gep1 hcobj _ _ (by omega) (by omega) (by omega) (by omega)]
    rfl
  have l : (load 16 (.mem (st : Nat) (0 : Nat)) 2).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 16 (cost 0)), m) :=
    load_16 hcobj _ _ _ (by omega) (by omega) (hc 0 (by omega))
  have z := zext_cost (cost 0) (by omega)
  have cmp : BitVec.slt (BitVec.ofNat 32 (cost 0)) (BitVec.ofNat 32 999999999) = true := by
    rw [slt_ofNat32 _ _ (by omega) (by omega), decide_eq_true_eq]
    omega
  have b1 : Run E 1 (.bb1469
      (BitVec.ofNat 32 999999999) (BitVec.ofInt 32 (-1)) (BitVec.ofNat 32 0)
      (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge)) m (.bb1471 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 999999999)
      (BitVec.ofInt 32 (-1)) (BitVec.ofNat 32 0)) m := by
    refine Run.one ?_
    simp only [step, bb1469, run_bind, br_slt 0 c.nGroups (by omega) (by omega),
      show 0 < c.nGroups by omega, decide_true, ↓reduceIte, run_pure]
  have b2 : Run E 1 (.bb1471 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 999999999)
      (BitVec.ofInt 32 (-1)) (BitVec.ofNat 32 0)) m (.bb1477 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 0)) m := by
    refine Run.one ?_
    simp only [step, bb1471, run_bind, run_pure, bits_simp, idx32 0 (by omega), g, l, z, cmp,
      Bits.run_branch, ↓reduceIte]
  have b3 : Run E 1 (.bb1477 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 0)) m
      (.bb1483 (BitVec.ofNat 32 (cost 0)) (BitVec.ofNat 32 0)
      (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 0)) m := by
    refine Run.one ?_
    simp only [step, bb1477, run_bind, run_pure, bits_simp, idx32 0 (by omega), g, l, z]
  have b4 : Run E 1 (.bb1483 (BitVec.ofNat 32 (cost 0)) (BitVec.ofNat 32 0)
      (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 k)
      (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 ge) (BitVec.ofNat 32 0)) m
      (bestHead c st iter k totc gs ge (cost 0) 0 1) m := by
    refine Run.one ?_
    simp only [step, bestHead, bb1483, run_bind, run_pure, bits_simp, inc32 0 (by omega)]
  have first : (List.range' 0 c.nGroups).foldl (bestStep cost) (999999999, 0) =
      (List.range' 1 (c.nGroups - 1)).foldl (bestStep cost) (cost 0, 0) := by
    conv_lhs => rw [show c.nGroups = c.nGroups - 1 + 1 by omega]
    rw [List.range'_succ, List.foldl_cons]
    have : bestStep cost (999999999, 0) 0 = (cost 0, 0) := by
      unfold bestStep
      rw [if_pos (by simp only; omega)]
    rw [this]
  rw [first] at hr
  have r5 := best_trip E c st iter k totc gs ge m h cost hc hb (c.nGroups - 1) 1 (by omega)
    (cost 0) 0 (by omega) r hr
  exact ((((((b0.trans b1).trans b2).trans b3).trans b4).trans r5)).mono (by omega)

/-- **`compress.c:402-405`**: the group's cost added to `totc`, `fave[bt]++`, the selector
stored, and on to the counts. -/
private theorem record_run (bc bt : Nat) (hbt : bt < c.nGroups) (hbc : bc ≤ 850)
    (hk : k < 18002) (htot : totc ≤ 850 * k) (F : Nat → Nat) (hF : ∀ t < 6, F t ≤ k)
    (sel : Array Nat) (hsel : sel.size = k) (m : Mem) (h : AtCut E c st m)
    (hf : FaveAt m st F) (hs : SelAt m c sel) :
    ∃ m', Run E 1 (bestEnd c st iter k totc gs ge bc bt) m
        (if c.nGroups = 6 then countTest c st iter (k + 1) (totc + bc) gs ge bt
          else countSlow c st iter (k + 1) (totc + bc) gs ge bt) m' ∧
      Unchanged (fun b i => b = st + 1 ∨ InField c (1704 + k) 1 b i) m m' ∧
      FaveAt m' st (fun t => F t + if bt = t then 1 else 0) ∧ SelAt m' c (sel.push bt) := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have so8 := H.s_align
  have hfo := h.fave_obj
  have hFb := hF bt (by omega)
  obtain ⟨m1, s1, u1, r1⟩ := store32 hfo (4 * bt) 4 (BitVec.ofNat 32 (F bt + 1)) (by omega)
    (by omega)
  have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun _ _ ⟨e, _⟩ =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
  obtain ⟨m2, s2, u2, r2⟩ := store_8 h1.hyps.s_obj (c.so + 1704 + k) (BitVec.ofNat 8 bt)
    (by omega)
  have a1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 totc))
      (Bits.ofBitVec (BitVec.ofNat 32 bc))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (totc + bc)), m) := addN _ _ (by omega) m
  have g1 : (gep (.mem (st + 1 : Nat) 0) [(bt : Int) * 4]).run m =
      .ok (.mem (st + 1 : Nat) (4 * bt : Nat), m) := by
    rw [gep1 hfo _ _ (by omega) (by omega) (by omega) (by omega)]
    congr 3; push_cast; ring
  have l1 : (load 32 (.mem (st + 1 : Nat) (4 * bt : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (F bt)), m) :=
    load_32 hfo _ _ _ (by omega) (by omega) (hf bt (by omega))
  have a2 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 (F bt)))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (F bt + 1)), m) := inc32 _ (by omega) m
  have tr : (BitVec.ofNat 32 bt).setWidth 8 = BitVec.ofNat 8 bt := by
    apply BitVec.eq_of_toNat_eq
    simp
  have g2 : (gep (.mem c.sb c.so) [1704]).run m1 = .ok (.mem c.sb (c.so + 1704 : Nat), m1) :=
    gepN h1.hyps.s_obj _ 1704 _ rfl (by omega)
  have g3 : (gep (.mem c.sb (c.so + 1704 : Nat)) [(k : Int)]).run m1 =
      .ok (.mem c.sb (c.so + 1704 + k : Nat), m1) :=
    gepN h1.hyps.s_obj _ k _ rfl (by omega)
  have a3 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 k))
      (Bits.ofBitVec (1 : BitVec 32))).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (k + 1)), m2) := inc32 _ (by omega) m2
  have six : (BitVec.ofNat 32 c.nGroups == (6 : BitVec 32)) = decide (c.nGroups = 6) := by
    have : ∀ j < 7, (BitVec.ofNat 32 j == (6 : BitVec 32)) = decide (j = 6) := by decide
    exact this _ (by omega)
  have u12 : Unchanged (fun b i => b = st + 1 ∨ InField c (1704 + k) 1 b i) m m2 :=
    (u1.mono fun _ _ x => Or.inl x.1).trans (u2.mono fun _ _ ⟨e, x⟩ =>
      Or.inr ⟨e, by omega, by omega⟩)
  refine ⟨m2, Run.one ?_, u12, ?_, ?_⟩
  · have br : ∀ m0 : Mem, (Bits.branch (Bits.ofBool (decide (c.nGroups = 6)))).run m0 =
        .ok (decide (c.nGroups = 6), m0) := fun m0 => Bits.run_branch _ _
    simp only [step, bestEnd, bb1485, run_bind, bits_simp, a1, idx32 bt (by omega), g1, l1, a2,
      s1, tr, g2, idx32 k (by omega), g3, s2, a3, six, br]
    by_cases x : c.nGroups = 6
    · simp only [x, decide_true, ↓reduceIte, run_pure, countTest]
    · simp only [x, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure, countSlow]
  · intro t ht
    have sbst : c.sb ≠ st + 1 := by have := h.locals.s_lt; omega
    rw [u2.read (u1.obj8 hfo).lt fun i _ _ x => sbst x.1.symm]
    dsimp only
    by_cases e : bt = t
    · subst e
      simpa using r1
    · rw [if_neg e, Nat.add_zero, u1.read hfo.lt fun i x y z => by omega]
      exact hf t ht
  · intro i hi
    rw [Array.size_push] at hi
    by_cases e : i = k
    · subst e
      rw [r2]
      congr 1
      rw [getElem!_pos (sel.push bt) i (by simp; omega)]
      simp [Array.getElem_push, hsel]
    · have hik : i < sel.size := by omega
      have sbst : c.sb ≠ st + 1 := by have := h.locals.s_lt; omega
      rw [u12.byte H.s_obj.lt (by
        rintro (x | x)
        · exact sbst x
        · unfold InField at x; omega)]
      rw [hs i hik]
      congr 2
      rw [getElem!_pos (sel.push bt) i (by simp; omega), getElem!_pos sel i hik,
        Array.getElem_push_lt]

/-- What holds at the head of the loop over the groups, after `k` of them. -/
structure GroupInv (E : Env) (c : Call) (st : Nat) (len : Array (Array Nat)) (k totc : Nat)
    (F : Nat → Nat) (m : Mem) : Prop where
  cut : AtCut E c st m
  lens : LenAt m c len c.nGroups
  pack : c.nGroups = 6 → PackAt m c len
  rf : RfAt m c (grps c.mtfv c.nGroups c.alpha len k).2
  sel : SelAt m c (grps c.mtfv c.nGroups c.alpha len k).1
  fave : FaveAt m st F
  fave_le : ∀ t < 6, F t ≤ k
  totc_le : totc ≤ 850 * k
  counts : CountsOK (grps c.mtfv c.nGroups c.alpha len k).2 c.nGroups c.alpha
    (min (50 * k) c.nMTF)

/-- **One group** (`compress.c:343-434`). -/
private theorem group_run (len : Array (Array Nat)) (hok : LenOK len c.nGroups c.alpha)
    (hk : 50 * k < c.nMTF) (F : Nat → Nat) (m : Mem) (h : GroupInv E c st len k totc F m) :
    ∃ totc' F' m', Run E 2000 (groupHead c st iter k totc (50 * k)) m
        (groupHead c st iter (k + 1) totc' (min (50 * (k + 1)) c.nMTF)) m' ∧
      Unchanged (chooseWrites c st) m m' ∧ GroupInv E c st len (k + 1) totc' F' m' := by
  have H := h.cut.hyps
  have hg := nGroups_bounds c
  have ha := (alpha_bounds H.toInputs).2
  have hmtf := H.nMTF_le
  have hsb := H.s_obj.lt
  have hstsb : c.sb < st := h.cut.locals.s_lt
  have hk18 : k < 18002 := by omega
  generalize hge : geOf c.nMTF (50 * k) = ge
  have ge_lt : ge < c.nMTF := by rw [← hge]; unfold geOf; omega
  have ge_ge : 50 * k ≤ ge := by rw [← hge]; unfold geOf; omega
  have ge_span : ge - 50 * k < 50 := by rw [← hge]; unfold geOf; omega
  have ge_next : ge + 1 = min (50 * (k + 1)) c.nMTF := by rw [← hge]; unfold geOf; omega
  -- the costs
  obtain ⟨m1, r1, u1, z1⟩ := group_start E c st iter k totc (50 * k) hk m h.cut
  rw [hge] at r1
  have w1 : Unchanged (chooseWrites c st) m m1 := u1.mono fun _ _ x =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))
  have h1 := h.cut.of_chooseWrites w1
  have l1 : LenAt m1 c len c.nGroups :=
    h.lens.frame u1 hsb ha (by omega) fun i _ _ x => by omega
  have p1 : c.nGroups = 6 → PackAt m1 c len := fun x =>
    (h.pack x).frame u1 hsb ha fun i _ _ y => by omega
  obtain ⟨m2, r2, u2, f2⟩ := cost_run E c st iter k totc (50 * k) ge len hok ge_ge ge_lt
    ge_span m1 h1 l1 p1 z1
  have w2 : Unchanged (chooseWrites c st) m1 m2 := u2.mono fun _ _ x =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))
  have h2 := h1.of_chooseWrites w2
  have u02 : Unchanged (fun b _ => b = st) m m2 := u1.trans u2
  -- the best table
  generalize hcost : (fun t => costOf c.mtfv len t (50 * k) (ge + 1 - 50 * k)) = cost at f2
  have cost_le : ∀ t < c.nGroups, cost t ≤ 850 := by
    intro t ht
    rw [← hcost]
    dsimp only
    have : costOf c.mtfv len t (50 * k) (ge + 1 - 50 * k) ≤ (ge + 1 - 50 * k) * 17 :=
      gsum_le _ _ _ _ fun i _ h2 => hok.le t ht _ (H.sym_lt i (by omega))
    omega
  generalize hr : (List.range' 0 c.nGroups).foldl (bestStep cost) (999999999, 0) = r
  have bf := (best_fold cost 0 (by have := cost_le 0 (by omega); omega) c.nGroups (by omega) 850
    cost_le).2
  rw [hr] at bf
  obtain ⟨bc_le, bt_lt⟩ := bf
  have bt_eq : r.2 = btOf c.mtfv c.nGroups len k := by
    rw [btOf, bestTable_eq, show c.mtfv.size = c.nMTF from rfl, hge, ← hr]
    congr 1
    refine List.foldl_ext _ _ _ fun s t ht => ?_
    have htg : t < c.nGroups := by
      have := List.mem_range'_1.mp ht
      omega
    have : cost t = (Bzip2.Proofs.Huffman.Choose.groupCosts c.mtfv c.nGroups len (50 * k)
        ge)[t]! := by
      rw [groupCosts_get _ _ _ _ _ t htg, ← hcost]
    simp only [bestStep, this]
  have r3 := best_run E c st iter k totc (50 * k) ge m2 h2 cost f2 cost_le r hr
  -- the record of the group
  have fv2 : FaveAt m2 st F :=
    h.fave.frame u02 h.cut.fave_obj.lt fun i _ x => by omega
  have sel2 : SelAt m2 c (grps c.mtfv c.nGroups c.alpha len k).1 :=
    h.sel.frame u02 hsb (by rw [grps_size]; omega) fun i _ _ x => by omega
  obtain ⟨m3, r4, u3, fv3, sel3⟩ := record_run E c st iter k totc (50 * k) ge r.1 r.2 bt_lt
    bc_le hk18 h.totc_le F h.fave_le _ (grps_size _ _ _ _ _) m2 h2 fv2 sel2
  have w3 : Unchanged (chooseWrites c st) m2 m3 := u3.mono fun b i x => by
    rcases x with x | ⟨e, x, y⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))
    · exact Or.inl ⟨e, by omega, by omega⟩
  have h3 := h2.of_chooseWrites w3
  have rf3 : RfAt m3 c (grps c.mtfv c.nGroups c.alpha len k).2 := by
    have a : RfAt m2 c (grps c.mtfv c.nGroups c.alpha len k).2 :=
      h.rf.frame u02 hsb ha fun i _ _ x => by omega
    refine a.frame u3 h2.hyps.s_obj.lt ha fun i _ _ x => ?_
    rcases x with x | x
    · omega
    · unfold InField at x; omega
  -- the counts
  have cnt : min (50 * k) c.nMTF + 50 < 1000000 := by omega
  obtain ⟨m4, r5, u4, f4⟩ := count_run E c st iter (k + 1) (totc + r.1) (50 * k) ge r.2 bt_lt
    ge_ge ge_lt ge_span _ cnt _ h.counts m3 h3 rf3
  have w4 : Unchanged (chooseWrites c st) m3 m4 := u4.mono fun _ _ x =>
    Or.inr (Or.inr (Or.inl x))
  have h4 := h3.of_chooseWrites w4
  have r6 : Run E 1 (groupEnd c st iter (k + 1) (totc + r.1) ge) m4
      (groupHead c st iter (k + 1) (totc + r.1) (ge + 1)) m4 := by
    refine Run.one ?_
    simp only [step, groupEnd, groupHead, bb2069, run_bind, run_pure, bits_simp,
      inc32 ge (by omega)]
  have next : grps c.mtfv c.nGroups c.alpha len (k + 1) =
      ((grps c.mtfv c.nGroups c.alpha len k).1.push r.2,
        countRange c.mtfv r.2 (50 * k) (ge + 1 - 50 * k)
          (grps c.mtfv c.nGroups c.alpha len k).2) := by
    rw [grps_succ, grp, ← bt_eq, show c.mtfv.size = c.nMTF from rfl, hge]
  rw [ge_next] at r6
  have keep : ∀ b i, b = c.sb → c.so + 37708 ≤ i → (i < c.so + 39256 ∨ c.so + 51640 ≤ i) →
      (bytesOf m4 b)[i]! = (bytesOf m b)[i]! := by
    intro b i e x y
    subst e
    rw [u4.byte h3.hyps.s_obj.lt (by unfold InField; omega),
      u3.byte h2.hyps.s_obj.lt (by
        rintro (z | z)
        · omega
        · unfold InField at z; omega),
      u02.byte hsb (by omega)]
  refine ⟨totc + r.1, fun t => F t + if r.2 = t then 1 else 0, m4,
    ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6)).mono (by omega),
    ((w1.trans w2).trans w3).trans w4, ?_⟩
  refine ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht v hv
    rw [keep _ _ rfl (by omega) (by omega)]
    exact h.lens t ht v hv
  · intro six v hv j hj
    have size : (bytesOf m4 c.sb).size = (bytesOf m c.sb).size :=
      (((w1.trans w2).trans w3).trans w4).size_bytesOf hsb
    rw [readBytes_ext size fun i x y => keep _ _ rfl (by omega) (by omega)]
    exact h.pack six v hv j hj
  · rw [next]; exact f4
  · rw [next]
    refine sel3.frame u4 h3.hyps.s_obj.lt (by rw [Array.size_push, grps_size]; omega)
      fun i _ _ x => by unfold InField at x; omega
  · exact fv3.frame u4 h3.fave_obj.lt fun i _ x => by unfold InField at x; omega
  · intro t ht
    have := h.fave_le t ht
    split <;> omega
  · have := h.totc_le
    omega
  · rw [next]
    have := h.counts.countRange (mtfv := c.mtfv) r.2 (50 * k) (ge + 1 - 50 * k) bt_lt
      fun i _ y => H.sym_lt i (by omega)
    rwa [show min (50 * k) c.nMTF + (ge + 1 - 50 * k) = min (50 * (k + 1)) c.nMTF by omega]
      at this

/-- **The loop over the groups** (`compress.c:342-435`). -/
theorem groups_run (len : Array (Array Nat)) (hok : LenOK len c.nGroups c.alpha) :
    ∀ n k, k + n = c.nSelectors → ∀ totc F m, GroupInv E c st len k totc F m →
      ∃ totc' F' m', Run E (n * 2000 + 1) (groupHead c st iter k totc (min (50 * k) c.nMTF)) m
          (groupsExit c st iter c.nSelectors totc') m' ∧
        Unchanged (chooseWrites c st) m m' ∧
        GroupInv E c st len c.nSelectors totc' F' m' := by
  intro n
  induction n with
  | zero =>
    intro k hk totc F m h
    have H := h.cut.hyps
    have hmtf := H.nMTF_le
    have so8 := H.s_align
    have e : min (50 * k) c.nMTF = c.nMTF := by
      unfold Call.nSelectors at hk
      omega
    have ek : k = c.nSelectors := by omega
    subst ek
    refine ⟨totc, F, m, (Run.one ?_).mono (by omega), Unchanged.refl _ _, h⟩
    have g : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
      gepN H.s_obj _ 668 _ rfl (by omega)
    have l : (load 32 (.mem c.sb (c.so + 668 : Nat)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF), m) :=
      load_32 H.s_obj _ _ _ (by omega) (by omega) H.nMTF_word
    rw [e]
    simp only [step, groupHead, groupsExit, bb291, run_bind, g, l, run_pure,
      br_sle c.nMTF c.nMTF (by omega) (by omega), Nat.le_refl, decide_true, ↓reduceIte]
  | succ n ih =>
    intro k hk totc F m h
    have lt : 50 * k < c.nMTF := by
      unfold Call.nSelectors at hk
      omega
    have e : min (50 * k) c.nMTF = 50 * k := by omega
    obtain ⟨totc1, F1, m1, r1, u1, h1⟩ := group_run E c st iter k totc len hok lt F m h
    obtain ⟨totc', F', m', r, u, f⟩ := ih (k + 1) (by omega) totc1 F1 m1 h1
    rw [e]
    exact ⟨totc', F', m', (r1.trans r).mono (by omega), u1.trans u, f⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
