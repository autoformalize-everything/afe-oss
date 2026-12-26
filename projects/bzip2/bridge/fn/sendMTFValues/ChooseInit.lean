import fn.sendMTFValues.ChooseBase
import fn.sendMTFValues.ChooseOracle

/-!
# `sendMTFValues`: the number of tables and the initial lengths (`compress.c:272-316`)

`init_tables`: from `compress.c:272` (`bb88`) the run passes `AssertH` 3001, sets `nGroups` to the
Oracle's `numTables`, and fills `len` as the Oracle's `initialLens` does (`parts`,
`initialLens_eq`), reaching the test of the four iterations (`bb200`) with `iter = 0`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (numTables)
open Bzip2.Proofs.Huffman.Choose (symbolFreq)
open Bzip2.Proofs.Huffman.Loops

section
variable (E : Env) (c : Call) (st : Nat)

private def lbl93 : Label :=
  .bb93 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)

private def lbl117 : Label :=
  .bb117 (BitVec.ofNat 32 c.nGroups) (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)

/-- The loop over the parts (`compress.c:285`). -/
private def partHead (remF nPart gs : Nat) : Label :=
  .bb120 (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)

/-- The test of the growing range (`compress.c:290`): `e` is `ge + 1`. -/
private def growHead (remF nPart gs tFreq e a : Nat) : Label :=
  .bb125 (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
    (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 tFreq)

private def afterGrow (remF nPart gs e a : Nat) : Label :=
  .bb139 (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
    (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)

private def afterGive (remF nPart gs e a : Nat) : Label :=
  .bb156 (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
    (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs)

private def lenHead (remF nPart gs e a v : Nat) : Label :=
  .bb172 (BitVec.ofNat 32 v) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
    (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)

/-- The test of the four iterations (`compress.c:322`): `nsel` is the `nSelectors` of the last
one, undefined before the first. -/
def iterHead (nsel : Bits 32) (iter : Nat) : Label :=
  .bb200 nsel (BitVec.ofNat 32 iter) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)

end

/-! ### `ge = gs - 1` and its comparisons -/

private theorem toInt_pred (e : Nat) (h : e < 2 ^ 31) :
    (BitVec.ofNat 32 e - 1 : BitVec 32).toInt = (e : Int) - 1 := by
  rcases e with - | e
  · rfl
  · have : BitVec.ofNat 32 (e + 1) - 1 = BitVec.ofNat 32 e := by
      rw [← bsW.ofNat_add_one32, BitVec.add_sub_cancel]
    rw [this, bsW.toInt_ofNat32 e (by omega)]
    omega

private theorem pred_add_one (e : Nat) : BitVec.ofNat 32 e - 1 + 1 = BitVec.ofNat 32 e :=
  BitVec.sub_add_cancel _ _

private theorem pred_of_succ (e : Nat) : BitVec.ofNat 32 (e + 1) - 1 = BitVec.ofNat 32 e := by
  rw [← bsW.ofNat_add_one32, BitVec.add_sub_cancel]

private theorem sub_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 31) (m : Mem) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - b)), m) := by
  have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
    have : BitVec.ofNat 32 a = BitVec.ofNat 32 (a - b) + BitVec.ofNat 32 b := by
      rw [bsW.ofNat_add32, Nat.sub_add_cancel h]
    rw [this, BitVec.add_sub_cancel]
  rw [run_sub_nsw, e]
  rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 a ha, bsW.toInt_ofNat32 b (by omega)]
  simp
  omega

private theorem sub_one_of (a : Nat) (ha : a < 2 ^ 31) (m : Mem) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 a - 1), m) := by
  rw [run_sub_nsw]
  rw [BitVec.ssubOverflow, bsW.toInt_ofNat32 a ha,
    show (1 : BitVec 32).toInt = 1 from rfl]
  simp
  omega

/-- `i + (-1)` in an `add nsw i32`. -/
private theorem add_neg_one (a : Nat) (ha : 0 < a) (ha' : a < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - 1)), m) := by
  have e : BitVec.ofNat 32 a + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (a - 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [← bsW.ofNat_add_one32, show BitVec.ofInt 32 (-1) = -1 from rfl, ← BitVec.sub_eq_add_neg,
      BitVec.add_sub_cancel]
    rfl
  rw [run_add_nsw, e]
  rw [BitVec.saddOverflow, bsW.toInt_ofNat32 a ha',
    show (BitVec.ofInt 32 (-1)).toInt = -1 from rfl]
  simp
  omega

private theorem pred_add_neg_one (e : Nat) (h : 0 < e) (h' : e < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 e - 1 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (e - 1) - 1 : BitVec 32), m) := by
  have e1 : BitVec.ofNat 32 e - 1 = BitVec.ofNat 32 (e - 1) := by
    conv_lhs => rw [show e = e - 1 + 1 by omega]
    rw [pred_of_succ]
  have t := toInt_pred (e - 1) (by omega)
  rw [e1, run_add_nsw]
  · rw [show BitVec.ofInt 32 (-1) = -1 from rfl, ← BitVec.sub_eq_add_neg]
  · rw [BitVec.saddOverflow, bsW.toInt_ofNat32 (e - 1) (by omega),
      show (BitVec.ofInt 32 (-1)).toInt = -1 from rfl]
    simp
    omega

section
variable (E : Env) (c : Call) (st : Nat)

/-- **`compress.c:272-277`**: `AssertH` 3001 holds and `nGroups` is `numTables nMTF`. -/
private theorem n_groups (m : Mem) (h : AtCut E c st m) :
    Run E 6 (.bb88 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
        (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha)) m (lbl117 c st) m := by
  have H := h.hyps
  have hpos := H.nMTF_pos
  have hle := H.nMTF_le
  have g : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
    gepN H.s_obj _ 668 _ rfl (by omega)
  have l : (load 32 (.mem c.sb (c.so + 668 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF), m) := by
    have := H.s_align
    exact load_32 H.s_obj _ _ _ (by omega) (by omega) H.nMTF_word
  have lt : ∀ k : Nat, k < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 c.nMTF) (BitVec.ofNat 32 k) =
      decide (c.nMTF < k) := fun k hk => slt_ofNat32 _ _ (by omega) hk
  have b88 : Run E 1 (.bb88 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
        (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha)) m (lbl93 c st) m := by
    refine Run.one ?_
    have z : BitVec.slt (0 : BitVec 32) (BitVec.ofNat 32 c.nMTF) = true := by
      rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        slt_ofNat32 0 _ (by omega) (by omega)]
      rw [decide_eq_true (show 0 < c.nMTF by omega)]
    simp only [step, bb88, lbl93, run_bind, run_pure, bits_simp, g, l, z, Bits.run_branch,
      ↓reduceIte]
  have k200 := lt 200 (by omega)
  have k600 := lt 600 (by omega)
  have k1200 := lt 1200 (by omega)
  have k2400 := lt 2400 (by omega)
  have s200 : (200 : BitVec 32) = BitVec.ofNat 32 200 := rfl
  have s600 : (600 : BitVec 32) = BitVec.ofNat 32 600 := rfl
  have s1200 : (1200 : BitVec 32) = BitVec.ofNat 32 1200 := rfl
  have s2400 : (2400 : BitVec 32) = BitVec.ofNat 32 2400 := rfl
  have hg : c.nGroups = numTables c.nMTF := rfl
  unfold numTables at hg
  by_cases c200 : c.nMTF < 200
  · rw [if_pos c200] at hg
    have b93 : Run E 1 (lbl93 c st) m (lbl117 c st) m := by
      refine Run.one ?_
      simp only [step, lbl93, lbl117, bb93, run_bind, run_pure, bits_simp, g, l, s200, k200, c200,
        decide_true, Bits.run_branch, ↓reduceIte, hg]
      rfl
    exact (b88.trans b93).mono (by omega)
  rw [if_neg c200] at hg
  have b93 : Run E 1 (lbl93 c st) m (.bb98 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m := by
    refine Run.one ?_
    simp only [step, lbl93, bb93, run_bind, run_pure, bits_simp, g, l, s200, k200, c200,
      decide_false, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
  by_cases c600 : c.nMTF < 600
  · rw [if_pos c600] at hg
    have b98 : Run E 1 (.bb98 (.mem c.sb c.so) (.mem (st : Nat) 0)
        (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha)) m (lbl117 c st) m := by
      refine Run.one ?_
      simp only [step, lbl117, bb98, run_bind, run_pure, bits_simp, g, l, s600, k600, c600,
        decide_true, Bits.run_branch, ↓reduceIte, hg]
      rfl
    exact ((b88.trans b93).trans b98).mono (by omega)
  rw [if_neg c600] at hg
  have b98 : Run E 1 (.bb98 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m (.bb103 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m := by
    refine Run.one ?_
    simp only [step, bb98, run_bind, run_pure, bits_simp, g, l, s600, k600, c600,
      decide_false, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
  by_cases c1200 : c.nMTF < 1200
  · rw [if_pos c1200] at hg
    have b103 : Run E 1 (.bb103 (.mem c.sb c.so) (.mem (st : Nat) 0)
        (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha)) m (lbl117 c st) m := by
      refine Run.one ?_
      simp only [step, lbl117, bb103, run_bind, run_pure, bits_simp, g, l, s1200, k1200, c1200,
        decide_true, Bits.run_branch, ↓reduceIte, hg]
      rfl
    exact (((b88.trans b93).trans b98).trans b103).mono (by omega)
  rw [if_neg c1200] at hg
  have b103 : Run E 1 (.bb103 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m (.bb108 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m := by
    refine Run.one ?_
    simp only [step, bb103, run_bind, run_pure, bits_simp, g, l, s1200, k1200, c1200,
      decide_false, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
  have b108 : Run E 1 (.bb108 (.mem c.sb c.so) (.mem (st : Nat) 0)
      (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
      (BitVec.ofNat 32 c.alpha)) m (lbl117 c st) m := by
    refine Run.one ?_
    have sel : (if decide (c.nMTF < 2400) = true then (5 : BitVec 32) else 6) =
        BitVec.ofNat 32 c.nGroups := by
      rw [hg]
      by_cases c2400 : c.nMTF < 2400 <;> simp [c2400]
    simp only [step, lbl117, bb108, run_bind, run_pure, bits_simp, g, l, s2400, k2400, Bits.run_select,
      sel]
  exact ((((b88.trans b93).trans b98).trans b103).trans b108).mono (by omega)

end

/-! ### The loops -/

section
variable (E : Env) (c : Call) (st : Nat)

/-- The frequencies the initial tables are cut from. -/
private def fq (v : Nat) : Nat := (symbolFreq c.mtfv c.alpha)[v]!

private theorem freq_total {m : Mem} (H : Inputs m c) : gsum (fq c) 0 c.alpha = c.nMTF :=
  symbolFreq_sum _ _ H.sym_lt

/-- The growing range (`compress.c:290-293`). -/
private theorem grow_run (m : Mem) (h : AtCut E c st m) (remF nPart gs tFreq : Nat)
    (hgs : gs ≤ c.alpha) (htF : tFreq < 2 ^ 31) :
    ∀ n e a, c.alpha - e = n → gs ≤ e → e ≤ c.alpha → a = gsum (fq c) gs (e - gs) →
      Run E (2 * n + 1) (growHead c st remF nPart gs tFreq e a) m
        (afterGrow c st remF nPart gs (grow (fq c) c.alpha tFreq e a).1
          (grow (fq c) c.alpha tFreq e a).2) m := by
  have H := h.hyps
  have ha := (alpha_bounds H.toInputs).2
  have hsum := freq_total c H.toInputs
  have le_total : ∀ e, gs ≤ e → e ≤ c.alpha → gsum (fq c) gs (e - gs) ≤ c.nMTF := by
    intro e h1 h2
    have := gsum_split (fq c) 0 gs (e - gs)
    rw [Nat.zero_add, show gs + (e - gs) = e by omega] at this
    have := gsum_mono (fq c) 0 e c.alpha h2
    omega
  have hn := H.nMTF_le
  have test : ∀ e a : Nat, e ≤ c.alpha → a ≤ c.nMTF →
      (step E (growHead c st remF nPart gs tFreq e a)).run m =
        if a < tFreq ∧ e < c.alpha then
          .ok (.jump (.bb132 (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
            (BitVec.ofNat 32 gs) (BitVec.ofNat 32 tFreq) (BitVec.ofNat 32 a)
            (BitVec.ofNat 32 e - 1 : BitVec 32)), m)
        else .ok (.jump (afterGrow c st remF nPart gs e a), m) := by
    intro e a he haa
    have c1 : BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 tFreq) = decide (a < tFreq) :=
      slt_ofNat32 _ _ (by omega) htF
    have c2 : BitVec.slt (BitVec.ofNat 32 e - 1 : BitVec 32) (BitVec.ofNat 32 c.alpha - 1) =
        decide (e < c.alpha) := by
      rw [BitVec.slt, toInt_pred e (by omega), toInt_pred _ (by omega)]
      congr 1
      apply propext
      omega
    have s := sub_one_of c.alpha (by omega) m
    have sel : (if decide (a < tFreq) = true then
        (Bits.ofBool (decide (e < c.alpha))) else Bits.ofBool false) =
        Bits.ofBool (decide (a < tFreq ∧ e < c.alpha)) := by
      by_cases x : a < tFreq <;> simp [x]
    simp only [step, growHead, afterGrow, bb125, run_bind, run_pure, bits_simp, c1, s, c2,
      Bits.run_select_bits, sel, Bits.run_branch]
    by_cases x : a < tFreq ∧ e < c.alpha
    · simp only [x, and_self, decide_true, ↓reduceIte, run_pure]
    · simp only [x, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  intro n
  induction n with
  | zero =>
    intro e a hn0 h1 h2 h3
    have haa := h3 ▸ le_total e h1 h2
    rw [grow, dif_neg (by omega)]
    refine Run.one ?_
    rw [test e a h2 haa, if_neg (by omega)]
  | succ n ih =>
    intro e a hn0 h1 h2 h3
    have haa := h3 ▸ le_total e h1 h2
    by_cases x : a < tFreq ∧ e < c.alpha
    · rw [grow, dif_pos x]
      have h3' : a + fq c e = gsum (fq c) gs (e + 1 - gs) := by
        rw [show e + 1 - gs = e - gs + 1 by omega, gsum_succ, ← h3,
          show gs + (e - gs) = e by omega]
      have hle := le_total (e + 1) (by omega) (by omega)
      have b1 : Run E 1 (growHead c st remF nPart gs tFreq e a) m (.bb132 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
          (BitVec.ofNat 32 gs) (BitVec.ofNat 32 tFreq) (BitVec.ofNat 32 a)
          (BitVec.ofNat 32 e - 1 : BitVec 32)) m :=
        Run.one (by rw [test e a h2 haa, if_pos x])
      have b2 : Run E 1 (.bb132 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
          (BitVec.ofNat 32 gs) (BitVec.ofNat 32 tFreq) (BitVec.ofNat 32 a)
          (BitVec.ofNat 32 e - 1 : BitVec 32)) m
          (growHead c st remF nPart gs tFreq (e + 1) (a + fq c e)) m := by
        refine Run.one ?_
        have i : (add true false (Bits.ofBitVec (BitVec.ofNat 32 e - 1 : BitVec 32))
            (Bits.ofBitVec (1 : BitVec 32))).run m =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 e), m) := by
          rw [run_add_nsw, pred_add_one]
          rw [BitVec.saddOverflow, toInt_pred e (by omega),
            show (1 : BitVec 32).toInt = 1 from rfl]
          simp
          omega
        have g1 : (gep (.mem c.sb c.so) [672]).run m = .ok (.mem c.sb (c.so + 672 : Nat), m) :=
          gepN H.s_obj _ 672 _ rfl (by omega)
        have g2 : (gep (.mem c.sb (c.so + 672 : Nat)) [(e : Int) * 4]).run m =
            .ok (.mem c.sb (c.so + 672 + 4 * e : Nat), m) :=
          gepN H.s_obj _ (4 * e) _ (by omega) (by omega)
        have so8 := H.s_align
        have l : (load 32 (.mem c.sb (c.so + 672 + 4 * e : Nat)) 4).run m =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (fq c e)), m) :=
          load_32 H.s_obj _ _ _ (by omega) (by omega) (H.mtfFreq_words e x.2)
        have s : (add true false (Bits.ofBitVec (BitVec.ofNat 32 a))
            (Bits.ofBitVec (BitVec.ofNat 32 (fq c e)))).run m =
            .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + fq c e)), m) :=
          addN _ _ (by omega) m
        simp only [step, growHead, bb132, run_bind, run_pure, bits_simp, i, g1,
          idx32 e (by omega), g2, l, s, pred_of_succ]
      have r := ih (e + 1) (a + fq c e) (by omega) (by omega) (by omega) h3'
      exact ((b1.trans b2).trans r).mono (by omega)
    · rw [grow, dif_neg x]
      refine (Run.one ?_).mono (show 1 ≤ 2 * (n + 1) + 1 by omega)
      rw [test e a h2 haa, if_neg x]

/-- Giving back the last symbol (`compress.c:295-300`). -/
private theorem give_run (m : Mem) (h : AtCut E c st m) (remF nPart gs e a : Nat)
    (hp : 1 ≤ nPart) (hpg : nPart ≤ c.nGroups) (hgs : gs ≤ e) (he : e ≤ c.alpha)
    (ha : a = gsum (fq c) gs (e - gs)) :
    Run E 3 (afterGrow c st remF nPart gs e a) m
      (afterGive c st remF nPart gs (giveBack (fq c) c.nGroups nPart gs (e, a)).1
        (giveBack (fq c) c.nGroups nPart gs (e, a)).2) m := by
  have H := h.hyps
  have hal := (alpha_bounds H.toInputs).2
  have hg := nGroups_bounds c
  have c1 : BitVec.slt (BitVec.ofNat 32 gs) (BitVec.ofNat 32 e - 1 : BitVec 32) = decide (gs + 1 < e) := by
    rw [BitVec.slt, toInt_pred e (by omega), bsW.toInt_ofNat32 gs (by omega)]
    congr 1
    apply propext
    omega
  have ne : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 →
      (BitVec.ofNat 32 x != BitVec.ofNat 32 y) = decide (x ≠ y) := by
    intro x y hx hy
    by_cases hxy : x = y
    · simp [hxy]
    · have : BitVec.ofNat 32 x ≠ BitVec.ofNat 32 y := by
        intro e'
        have := congrArg BitVec.toNat e'
        simp at this
        omega
      rw [decide_eq_true hxy]
      exact bne_iff_ne.mpr this
  have c2 := ne nPart c.nGroups (by omega) (by omega)
  have c3 : (BitVec.ofNat 32 nPart != (1 : BitVec 32)) = decide (nPart ≠ 1) :=
    ne nPart 1 (by omega) (by omega)
  have sel : ∀ p q : Bool, (if p = true then Bits.ofBool q else Bits.ofBool false) =
      Bits.ofBool (p && q) := by intro p q; cases p <;> rfl
  by_cases x : gs + 1 < e ∧ nPart ≠ c.nGroups ∧ nPart ≠ 1
  swap
  · have gb : giveBack (fq c) c.nGroups nPart gs (e, a) = (e, a) := by
      unfold giveBack
      rw [if_neg]
      intro y
      exact x ⟨y.1, y.2.1, y.2.2.1⟩
    rw [gb]
    refine (Run.one ?_).mono (show 1 ≤ 3 by omega)
    have d : ((decide (gs + 1 < e) && decide (nPart ≠ c.nGroups)) && decide (nPart ≠ 1)) =
        false := by
      rw [Bool.eq_false_iff]
      simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
      intro y
      exact x ⟨y.1.1, y.1.2, y.2⟩
    simp only [step, afterGrow, afterGive, bb139, run_bind, run_pure, bits_simp, c1, c2,
      c3, Bits.run_select_bits, sel, d, Bits.run_branch, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨x1, x2, x3⟩ := x
  have b139 : Run E 1 (afterGrow c st remF nPart gs e a) m (.bb145 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
      (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
      (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32))
      m := by
    refine Run.one ?_
    simp only [step, afterGrow, bb139, run_bind, run_pure, bits_simp, c1, c2, c3,
      Bits.run_select_bits, sel, x1, x2, x3, decide_true, ne_eq, not_false_eq_true,
      Bool.and_self, Bits.run_branch, ↓reduceIte]
  have d : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 c.nGroups))
      (Bits.ofBitVec (BitVec.ofNat 32 nPart))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (c.nGroups - nPart)), m) :=
    sub_ofNat _ _ hpg (by omega) m
  have r : (srem (Bits.ofBitVec (BitVec.ofNat 32 (c.nGroups - nPart)))
      (Bits.ofBitVec (2 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 ((c.nGroups - nPart) % 2)), m) := by
    have key : ∀ k < 6, (BitVec.ofNat 32 k).srem 2 = BitVec.ofNat 32 (k % 2) := by decide
    rw [run_srem (by decide) (by
      intro y
      exact absurd y.2 (by decide)), key _ (by omega)]
  have q : (BitVec.ofNat 32 ((c.nGroups - nPart) % 2) == (1 : BitVec 32)) =
      decide ((c.nGroups - nPart) % 2 = 1) := by
    rcases Nat.mod_two_eq_zero_or_one (c.nGroups - nPart) with y | y <;> rw [y] <;> rfl
  by_cases y : (c.nGroups - nPart) % 2 = 1
  swap
  · have gb : giveBack (fq c) c.nGroups nPart gs (e, a) = (e, a) := by
      unfold giveBack
      rw [if_neg]
      intro z
      exact y z.2.2.2
    rw [gb]
    have b145 : Run E 1 (.bb145 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
        (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m
        (afterGive c st remF nPart gs e a) m := by
      refine Run.one ?_
      simp only [step, afterGive, bb145, run_bind, run_pure, bits_simp, d, r, q,
        decide_eq_false y, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
    exact (b139.trans b145).mono (by omega)
  have gb : giveBack (fq c) c.nGroups nPart gs (e, a) = (e - 1, a - fq c (e - 1)) := by
    unfold giveBack
    rw [if_pos ⟨x1, x2, x3, y⟩]
  rw [gb]
  have b145 : Run E 1 (.bb145 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
      (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m (.bb149 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
      (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m := by
    refine Run.one ?_
    simp only [step, bb145, run_bind, run_pure, bits_simp, d, r, q, decide_eq_true y,
      Bits.run_branch, ↓reduceIte]
  have hsum := freq_total c H.toInputs
  have hn := H.nMTF_le
  have alen : a ≤ c.nMTF := by
    have := gsum_split (fq c) 0 gs (e - gs)
    rw [Nat.zero_add, show gs + (e - gs) = e by omega] at this
    have := gsum_mono (fq c) 0 e c.alpha he
    omega
  have last : fq c (e - 1) ≤ a := by
    rw [ha, show e - gs = (e - 1 - gs) + 1 by omega, gsum_succ,
      show gs + (e - 1 - gs) = e - 1 by omega]
    omega
  have b149 : Run E 1 (.bb149 (.mem c.sb c.so)
      (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
      (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
      (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
      (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m
      (afterGive c st remF nPart gs (e - 1) (a - fq c (e - 1))) m := by
    refine Run.one ?_
    have e1 : BitVec.ofNat 32 e - 1 = BitVec.ofNat 32 (e - 1) := by
      conv_lhs => rw [show e = e - 1 + 1 by omega]
      rw [pred_of_succ]
    have g1 : (gep (.mem c.sb c.so) [672]).run m = .ok (.mem c.sb (c.so + 672 : Nat), m) :=
      gepN H.s_obj _ 672 _ rfl (by omega)
    have g2 : (gep (.mem c.sb (c.so + 672 : Nat)) [((e - 1 : Nat) : Int) * 4]).run m =
        .ok (.mem c.sb (c.so + 672 + 4 * (e - 1) : Nat), m) :=
      gepN H.s_obj _ (4 * (e - 1)) _ (by omega) (by omega)
    have so8 := H.s_align
    have l : (load 32 (.mem c.sb (c.so + 672 + 4 * (e - 1) : Nat)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (fq c (e - 1))), m) :=
      load_32 H.s_obj _ _ _ (by omega) (by omega) (H.mtfFreq_words (e - 1) (by omega))
    have s := sub_ofNat a (fq c (e - 1)) last (by omega) m
    have d' := pred_add_neg_one e (by omega) (by omega) m
    rw [e1] at d'
    simp only [step, afterGive, bb149, run_bind, run_pure, bits_simp, e1, g1,
      idx32 (e - 1) (by omega), g2, l, s, d']
  exact ((b139.trans b145).trans b149).mono (by omega)

/-- The loop that writes the lengths of one part (`compress.c:308-311`). -/
private theorem len_fill (remF nPart gs e a : Nat) (hp : 1 ≤ nPart) (hpg : nPart ≤ c.nGroups)
    (hgs : gs ≤ c.alpha) (he : e ≤ c.alpha) :
    ∀ n v, v + n = c.alpha → ∀ m, AtCut E c st m →
      ∃ m', Run E (4 * n + 1) (lenHead c st remF nPart gs e a v) m
          (.bb195 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
            (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
            (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
            (BitVec.ofNat 32 nPart) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m' ∧
        Unchanged (InField c (37708 + 258 * (nPart - 1) + v) n) m m' ∧
        ∀ w, v ≤ w → w < c.alpha →
          (bytesOf m' c.sb)[c.so + 37708 + 258 * (nPart - 1) + w]! =
            .val (BitVec.ofNat 8 ((rangeLens c.alpha gs e)[w]!)) := by
  have hg := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro v hv m h
    have H := h.hyps
    have hal := (alpha_bounds H.toInputs).2
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, fun w h1 h2 => by omega⟩
    simp only [step, lenHead, bb172, run_bind, br_slt v c.alpha (by omega) (by omega),
      show ¬ v < c.alpha by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro v hv m h
    have H := h.hyps
    have hal := (alpha_bounds H.toInputs).2
    have vlt : v < c.alpha := by omega
    let x : BitVec 8 := if gs ≤ v ∧ v < e then 0 else 15
    have xe : x = BitVec.ofNat 8 ((rangeLens c.alpha gs e)[v]!) := by
      rw [rangeLens_get _ _ _ _ vlt]
      simp only [x]
      split <;> rfl
    have b1 : Run E 1 (lenHead c st remF nPart gs e a v) m (.bb174 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
        (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (BitVec.ofNat 32 v))
        m := by
      refine Run.one ?_
      simp only [step, lenHead, bb172, run_bind, br_slt v c.alpha (by omega) (by omega), vlt,
        decide_true, ↓reduceIte, run_pure]
    have c1 : BitVec.sle (BitVec.ofNat 32 gs) (BitVec.ofNat 32 v) = decide (gs ≤ v) :=
      bsW.sle_ofNat32 _ _ (by omega) (by omega)
    have c2 : BitVec.sle (BitVec.ofNat 32 v) (BitVec.ofNat 32 e - 1 : BitVec 32) = decide (v < e) := by
      rw [BitVec.sle, toInt_pred e (by omega), bsW.toInt_ofNat32 v (by omega)]
      congr 1
      apply propext
      omega
    have sel : ∀ p q : Bool, (if p = true then Bits.ofBool q else Bits.ofBool false) =
        Bits.ofBool (p && q) := by intro p q; cases p <;> rfl
    have off : c.so + 37708 + 258 * (nPart - 1) + v < c.so + 55768 := by omega
    obtain ⟨m1, s1, u1, f1⟩ := store_8 H.s_obj (c.so + 37708 + 258 * (nPart - 1) + v) x off
    have g1 : (gep (.mem c.sb c.so) [37708]).run m =
        .ok (.mem c.sb (c.so + 37708 : Nat), m) :=
      gepN H.s_obj _ 37708 _ rfl (by omega)
    have d : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 nPart))
        (Bits.ofBitVec (1 : BitVec 32))).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (nPart - 1)), m) :=
      sub_ofNat nPart 1 hp (by omega) m
    have g2 : (gep (.mem c.sb (c.so + 37708 : Nat)) [((nPart - 1 : Nat) : Int) * 258]).run m =
        .ok (.mem c.sb (c.so + 37708 + 258 * (nPart - 1) : Nat), m) :=
      gepN H.s_obj _ (258 * (nPart - 1)) _ (by omega) (by omega)
    have g3 : (gep (.mem c.sb (c.so + 37708 + 258 * (nPart - 1) : Nat)) [(v : Int)]).run m =
        .ok (.mem c.sb (c.so + 37708 + 258 * (nPart - 1) + v : Nat), m) :=
      gepN H.s_obj _ v _ rfl (by omega)
    have inc : (add true false (Bits.ofBitVec (BitVec.ofNat 32 v))
        (Bits.ofBitVec (1 : BitVec 32))).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (v + 1)), m1) := inc32 v (by omega) m1
    have b2 : Run E 2 (.bb174 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
        (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (BitVec.ofNat 32 v)) m
        (.bb193 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
        (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (BitVec.ofNat 32 v))
        m1 := by
      by_cases y : gs ≤ v ∧ v < e
      · have x0 : x = 0 := by simp only [x, if_pos y]
        rw [x0] at s1
        have t1 : Run E 1 (.bb174 (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
            (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)
            (BitVec.ofNat 32 v)) m
            (.bb178 (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
            (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)
            (BitVec.ofNat 32 v)) m := by
          refine Run.one ?_
          simp only [step, bb174, run_bind, run_pure, bits_simp, c1, c2, Bits.run_select_bits,
            sel, y.1, y.2, decide_true, Bool.and_self, Bits.run_branch, ↓reduceIte]
        refine t1.trans (Run.one ?_)
        simp only [step, bb178, run_bind, run_pure, bits_simp, g1, d,
          idx32 (nPart - 1) (by omega), g2, idx32 v (by omega), g3, s1]
      · have x0 : x = 15 := by simp only [x, if_neg y]
        rw [x0] at s1
        have dec : (decide (gs ≤ v) && decide (v < e)) = false := by
          rw [Bool.eq_false_iff]
          simpa only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] using y
        have t1 : Run E 1 (.bb174 (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
            (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)
            (BitVec.ofNat 32 v)) m
            (.bb185 (.mem c.sb c.so)
            (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
            (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
            (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)
            (BitVec.ofNat 32 v)) m := by
          refine Run.one ?_
          simp only [step, bb174, run_bind, run_pure, bits_simp, c1, c2, Bits.run_select_bits,
            sel, dec, Bits.run_branch, Bool.false_eq_true, ↓reduceIte]
        refine t1.trans (Run.one ?_)
        simp only [step, bb185, run_bind, run_pure, bits_simp, g1, d,
          idx32 (nPart - 1) (by omega), g2, idx32 v (by omega), g3, s1]
    have b3 : Run E 1 (.bb193 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 nPart)
        (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32) (BitVec.ofNat 32 v)) m1
        (lenHead c st remF nPart gs e a (v + 1)) m1 := by
      refine Run.one ?_
      simp only [step, lenHead, bb193, run_bind, run_pure, bits_simp, inc]
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun b i ⟨eb, ei⟩ => by
      refine Or.inr (Or.inl ⟨eb, ?_, ?_⟩) <;> omega)
    obtain ⟨m', r, u, f⟩ := ih (v + 1) (by omega) m1 h1
    refine ⟨m', (((b1.trans b2).trans b3).trans r).mono (by omega), ?_, ?_⟩
    · refine (u1.mono ?_).trans (u.mono ?_)
      · rintro b i ⟨eb, ei⟩
        exact ⟨eb, by omega, by omega⟩
      · rintro b i ⟨eb, e1, e2⟩
        exact ⟨eb, by omega, by omega⟩
    · intro w hw1 hw2
      rcases Nat.eq_or_lt_of_le hw1 with ev | hw
      · subst ev
        rw [u.byte (u1.obj8 H.s_obj).lt (by unfold InField; omega), ← xe]
        exact f1
      · exact f w hw hw2

/-- **The loop over the parts** (`compress.c:285-316`): the tables `t < nPart` become those of
`parts`, the others stay. -/
private theorem parts_run :
    ∀ nPart gs remF len, nPart ≤ c.nGroups → gs ≤ c.alpha →
      remF + gsum (fq c) 0 gs = c.nMTF → LenOK len c.nGroups c.alpha →
      ∀ m, AtCut E c st m → LenAt m c len c.nGroups →
      ∃ m', Run E (nPart * 2000 + 1) (partHead c st remF nPart gs) m
          (iterHead c st (Bits.undef (E.arb 32)) 0) m' ∧
        Unchanged (InField c 37708 1548) m m' ∧
        LenAt m' c (parts (fq c) c.alpha c.nGroups nPart gs remF len) c.nGroups := by
  have hg := nGroups_bounds c
  intro nPart
  induction nPart with
  | zero =>
    intro gs remF len _ _ _ _ m _ hl
    refine ⟨m, (Run.one ?_).mono (by omega), Unchanged.refl _ _, hl⟩
    simp only [step, partHead, iterHead, bb120, run_bind,
      show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl, br_slt 0 0 (by omega) (by omega),
      Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ p ih =>
    intro gs remF len hp hgs hrem hok m h hl
    have H := h.hyps
    have hal := (alpha_bounds H.toInputs).2
    have hn := H.nMTF_le
    have hsum := freq_total c H.toInputs
    have remle : remF ≤ c.nMTF := by omega
    have tF : remF / (p + 1) < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have gr := grow_spec (fq c) c.alpha (remF / (p + 1)) gs gs 0 le_rfl hgs
      (by simp [gsum_zero])
    have cs := cutAt_spec (fq c) c.alpha c.nGroups (p + 1) gs remF hgs
    have b120 : Run E 1 (partHead c st remF (p + 1) gs) m (.bb122 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 (p + 1))
        (BitVec.ofNat 32 gs)) m := by
      refine Run.one ?_
      simp only [step, partHead, bb120, run_bind,
        show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        br_slt 0 (p + 1) (by omega) (by omega), Nat.zero_lt_succ, decide_true, ↓reduceIte,
        run_pure]
    have dv : (sdiv (Bits.ofBitVec (BitVec.ofNat 32 remF))
        (Bits.ofBitVec (BitVec.ofNat 32 (p + 1)))).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (remF / (p + 1))), m) := by
      have nz : BitVec.ofNat 32 (p + 1) ≠ 0 := by
        intro e
        have := congrArg BitVec.toNat e
        simp at this
        omega
      have nm : BitVec.ofNat 32 (p + 1) ≠ -1 := by
        intro e
        have := congrArg BitVec.toNat e
        have m1 : (-1 : BitVec 32).toNat = 4294967295 := rfl
        rw [m1] at this
        simp at this
        omega
      rw [run_sdiv nz (fun y => nm y.2)]
      have msb : ∀ k : Nat, k < 2 ^ 31 → (BitVec.ofNat 32 k).msb = false := by
        intro k hk
        rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have : (BitVec.ofNat 32 remF).sdiv (BitVec.ofNat 32 (p + 1)) =
          BitVec.ofNat 32 (remF / (p + 1)) := by
        rw [BitVec.sdiv_eq, msb remF (by omega), msb (p + 1) (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.udiv_eq, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show remF < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show p + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
    have b122 : Run E 1 (.bb122 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 (p + 1))
        (BitVec.ofNat 32 gs)) m (growHead c st remF (p + 1) gs (remF / (p + 1)) gs 0) m := by
      refine Run.one ?_
      have s := sub_one_of gs (by omega) m
      simp only [step, growHead, bb122, run_bind, run_pure, bits_simp, dv, s]
      rfl
    have r1 := grow_run E c st m h remF (p + 1) gs (remF / (p + 1)) hgs tF (c.alpha - gs) gs 0
      rfl le_rfl hgs (by simp [gsum_zero])
    have r2 := give_run E c st m h remF (p + 1) gs _ _ (by omega) hp gr.1 gr.2.1 gr.2.2
    have cut : cutAt (fq c) c.alpha c.nGroups (p + 1) gs remF =
        giveBack (fq c) c.nGroups (p + 1) gs
          ((grow (fq c) c.alpha (remF / (p + 1)) gs 0).1,
            (grow (fq c) c.alpha (remF / (p + 1)) gs 0).2) := rfl
    rw [← cut] at r2
    obtain ⟨e, a, ecut⟩ : ∃ e a, cutAt (fq c) c.alpha c.nGroups (p + 1) gs remF = (e, a) :=
      ⟨_, _, rfl⟩
    rw [ecut] at r2 cs
    simp only at r2 cs
    obtain ⟨cs1, cs2, cs3⟩ := cs
    have v : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
      rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
      have := H.verbosity_lt
      rw [decide_eq_false_iff_not]
      omega
    have so8 := H.s_align
    have g656 : (gep (.mem c.sb c.so) [656]).run m = .ok (.mem c.sb (c.so + 656 : Nat), m) :=
      gepN H.s_obj _ 656 _ rfl (by omega)
    have l656 : (load 32 (.mem c.sb (c.so + 656 : Nat)) 8).run m =
        .ok (Bits.ofBitVec c.verbosity, m) :=
      load_32 H.s_obj _ 8 _ (by omega) (by omega) H.verbosity_word
    have b156 : Run E 2 (afterGive c st remF (p + 1) gs e a) m
        (lenHead c st remF (p + 1) gs e a 0) m := by
      have t1 : Run E 1 (afterGive c st remF (p + 1) gs e a) m (.bb171 (.mem c.sb c.so)
          (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF) (BitVec.ofNat 32 (p + 1))
          (BitVec.ofNat 32 gs) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m := by
        refine Run.one ?_
        simp only [step, afterGive, bb156, run_bind, run_pure, bits_simp, g656, l656, v,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte]
      refine t1.trans (Run.one ?_)
      simp only [step, lenHead, bb171, run_pure]
      rfl
    obtain ⟨m1, r3, u1, f1⟩ := len_fill E c st remF (p + 1) gs e a (by omega) hp hgs cs2
      c.alpha 0 (by omega) m h
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun b i ⟨eb, e1, e2⟩ => by
      refine Or.inr (Or.inl ⟨eb, ?_, ?_⟩) <;> omega)
    have amle : a ≤ remF := by
      have := gsum_split (fq c) 0 gs (e - gs)
      rw [Nat.zero_add, show gs + (e - gs) = e by omega] at this
      have := gsum_mono (fq c) 0 e c.alpha cs2
      omega
    have d : (add true false (Bits.ofBitVec (BitVec.ofNat 32 (p + 1)))
        (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m1) :=
      add_neg_one (p + 1) (by omega) (by omega) m1
    have i : (add true false (Bits.ofBitVec (BitVec.ofNat 32 e - 1 : BitVec 32))
        (Bits.ofBitVec (1 : BitVec 32))).run m1 = .ok (Bits.ofBitVec (BitVec.ofNat 32 e), m1) := by
      rw [run_add_nsw, pred_add_one]
      rw [BitVec.saddOverflow, toInt_pred e (by omega), show (1 : BitVec 32).toInt = 1 from rfl]
      simp
      omega
    have s := sub_ofNat remF a amle (by omega) m1
    have b195 : Run E 1 (.bb195 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 remF)
          (BitVec.ofNat 32 (p + 1)) (BitVec.ofNat 32 a) (BitVec.ofNat 32 e - 1 : BitVec 32)) m1
        (partHead c st (remF - a) p e) m1 := by
      refine Run.one ?_
      simp only [step, partHead, bb195, run_bind, run_pure, bits_simp, d, i, s]
    have ok' : LenOK (len.set! p (rangeLens c.alpha gs e)) c.nGroups c.alpha := by
      have := parts_ok (fq c) c.alpha c.nGroups 1
      refine ⟨by simp [hok.size], fun t ht => ?_, fun t ht w hw => ?_⟩
      · rw [getElem!_set!]
        split
        · exact rangeLens_size _ _ _
        · exact hok.row t ht
      · rw [getElem!_set!]
        split
        · rw [rangeLens_get _ _ _ _ hw]
          split <;> omega
        · exact hok.le t ht w hw
    have hl' : LenAt m1 c (len.set! p (rangeLens c.alpha gs e)) c.nGroups := by
      intro t ht w hw
      rw [getElem!_set!]
      by_cases hpt : p = t
      · subst hpt
        rw [if_pos ⟨rfl, by rw [hok.size]; exact ht⟩]
        exact f1 w (by omega) hw
      · rw [if_neg (fun y => hpt y.1),
          u1.byte H.s_obj.lt (by unfold InField; omega)]
        exact hl t ht w hw
    have rem' : remF - a + gsum (fq c) 0 e = c.nMTF := by
      have := gsum_split (fq c) 0 gs (e - gs)
      rw [Nat.zero_add, show gs + (e - gs) = e by omega] at this
      omega
    obtain ⟨m', r4, u4, f4⟩ := ih e (remF - a) _ (by omega) cs2 rem' ok' m1 h1 hl'
    refine ⟨m', ?_, (u1.mono ?_).trans u4, ?_⟩
    · exact ((((((b120.trans b122).trans r1).trans r2).trans b156).trans r3).trans
        (b195.trans r4)).mono (by omega)
    · rintro b i ⟨eb, e1, e2⟩
      exact ⟨eb, by omega, by omega⟩
    · have : parts (fq c) c.alpha c.nGroups (p + 1) gs remF len =
          parts (fq c) c.alpha c.nGroups p e (remF - a) (len.set! p (rangeLens c.alpha gs e)) := by
        simp only [parts, ecut]
      rw [this]
      exact f4

/-- The initial tables of the block (`compress.c:283-316`). -/
def initTables : Array (Array Nat) :=
  parts (fun v => (symbolFreq c.mtfv c.alpha)[v]!) c.alpha c.nGroups c.nGroups 0 c.nMTF
    (Array.replicate c.nGroups (Array.replicate c.alpha 15))

theorem initTables_ok : LenOK (initTables c) c.nGroups c.alpha :=
  parts_ok _ _ _ _ _ _ _ (replicate_ok _ _)

/-- **The number of tables and the initial lengths** (`compress.c:272-316`): from `bb88`, with the
`15`s of `compress.c:267-269` in `len`, the run reaches the test of the four iterations with
`len[t]` the Oracle's initial table `t` for `t < nGroups`, and nothing but `len` changed. -/
theorem init_tables (m : Mem) (h : AtCut E c st m)
    (h15 : ∀ t < 6, ∀ v < c.alpha, (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! = .val 15) :
    ∃ m', Run E 20000 (.bb88 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha)) m (iterHead c st (Bits.undef (E.arb 32)) 0) m' ∧
      Unchanged (InField c 37708 1548) m m' ∧ LenAt m' c (initTables c) c.nGroups := by
  have H := h.hyps
  have hg := nGroups_bounds c
  have so8 := H.s_align
  have r0 := n_groups E c st m h
  have g : (gep (.mem c.sb c.so) [668]).run m = .ok (.mem c.sb (c.so + 668 : Nat), m) :=
    gepN H.s_obj _ 668 _ rfl (by omega)
  have l : (load 32 (.mem c.sb (c.so + 668 : Nat)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nMTF), m) :=
    load_32 H.s_obj _ _ _ (by omega) (by omega) H.nMTF_word
  have r1 : Run E 1 (lbl117 c st) m (partHead c st c.nMTF c.nGroups 0) m := by
    refine Run.one ?_
    simp only [step, lbl117, partHead, bb117, run_bind, run_pure, bits_simp, g, l]
    rfl
  have l15 : LenAt m c (Array.replicate c.nGroups (Array.replicate c.alpha 15)) c.nGroups := by
    intro t ht v hv
    rw [getElem!_replicate, if_pos ht, getElem!_replicate, if_pos hv]
    exact h15 t (by omega) v hv
  obtain ⟨m', r2, u, f⟩ := parts_run E c st c.nGroups 0 c.nMTF _ le_rfl (Nat.zero_le _)
    (by simp [gsum_zero]) (replicate_ok _ _) m h l15
  exact ⟨m', ((r0.trans r1).trans r2).mono (by omega), u, f⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
