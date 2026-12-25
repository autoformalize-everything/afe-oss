import fn.BZ2_decompress.SymbolsMem

/-!
# The blocks at the top of the symbol loop, of a run digit and of the head of `GET_MTF_VAL`

`bb2871` is the top of `while (True)` (`decompress.c:383-385`), `bb2879` to `bb2893` a RUNA or
RUNB (`decompress.c:392-400`), and `bb2893` to `bb2922` and `bb3366` to `bb3395` the head of
`GET_MTF_VAL` (`decompress.c:76-88`) before `mtf3` and `mtf5`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

namespace Sym

variable {E : Env} {L : Layout} {x : Locals} {m : Mem}

/-! ## The top of the loop -/

theorem top_finish {sym : Nat} (h : x.nextSym = n32 sym) (he : x.EOB = n32 sym) :
    Steps E 1 (b2871 L x) m (finishLabel L x) m := by
  refine Steps.one ?_
  unfold b2871; dsimp only [step, step1]; unfold bb2871
  have c : Bits.eq x.nextSym x.EOB = Bits.ofBool true := by
    rw [h, he]; unfold n32; rw [Bits.eq_ofBitVec, BEq.rfl]
  simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem switch01 (sym : Nat) (hs : sym < 4294967296) :
    (BitVec.ofNat 32 sym == 0) = decide (sym = 0) ∧
      (BitVec.ofNat 32 sym == 1) = decide (sym = 1) := by
  constructor
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      show (0 : BitVec 32).toNat = 0 from rfl]
    omega
  · rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl]
    omega

theorem top_eq {sym eob : Nat} (h : x.nextSym = n32 sym) (he : x.EOB = n32 eob)
    (hs : sym < 4294967296) (hee : eob < 4294967296) (ne : sym ≠ eob) :
    Steps E 1 (b2871 L x) m (b2874 L x) m := by
  refine Steps.one ?_
  unfold b2871; dsimp only [step, step1]; unfold bb2871
  have c : Bits.eq x.nextSym x.EOB = Bits.ofBool false := by
    rw [h, he, eq_n32 _ _ hs hee, decide_eq_false ne]
  simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
  rfl

/-- RUNA or RUNB at the top of the loop: `es = -1; N = 1`. -/
theorem top_run {sym eob : Nat} (h : x.nextSym = n32 sym) (he : x.EOB = n32 eob)
    (hee : eob < 4294967296) (ne : sym ≠ eob) (small : sym < 2) :
    Steps E 3 (b2871 L x) m (b2879 L { x with N := n32 1, es := i32 (-1) }) m := by
  have hs : sym < 4294967296 := by omega
  have s2 : Steps E 1 (b2874 L x) m (b2878 L x) m := by
    refine Steps.one ?_
    unfold b2874; dsimp only [step, step1]; unfold bb2874
    obtain ⟨e0, e1⟩ := switch01 sym hs
    rw [h]
    simp only [run_bind, Bits.run_switch, ok_bind]
    rcases (by omega : sym = 0 ∨ sym = 1) with rfl | rfl
    all_goals
      rw [← h]
      rfl
  have s3 : Steps E 1 (b2878 L x) m (b2879 L { x with N := n32 1, es := i32 (-1) }) m := by
    refine Steps.one ?_
    unfold b2878; dsimp only [step, step1]; unfold bb2878
    rfl
  exact ((top_eq h he hs hee ne).trans s2).trans s3

/-- Any other symbol but the end of block: `bb3152`. -/
theorem top_byte {sym eob : Nat} (h : x.nextSym = n32 sym) (he : x.EOB = n32 eob)
    (hs : sym < 4294967296) (hee : eob < 4294967296) (ne : sym ≠ eob) (big : 2 ≤ sym) :
    Steps E 2 (b2871 L x) m (b3152 L x) m := by
  have s2 : Steps E 1 (b2874 L x) m (b3152 L x) m := by
    refine Steps.one ?_
    unfold b2874; dsimp only [step, step1]; unfold bb2874
    obtain ⟨e0, e1⟩ := switch01 sym hs
    rw [h]
    simp only [run_bind, Bits.run_switch, ok_bind, e0, e1,
      decide_eq_false (show sym ≠ 0 by omega), decide_eq_false (show sym ≠ 1 by omega),
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [← h]
    rfl
  exact (top_eq h he hs hee ne).trans s2

/-! ## A run digit -/

theorem run_err {N : Nat} (h : x.N = n32 N) (big : 2097152 ≤ N) (hN : N < 2147483648) :
    Steps E 1 (b2879 L x) m (exitBlock L x (retCode .dataError)) m := by
  refine Steps.one ?_
  unfold b2879; dsimp only [step, step1]; unfold bb2879
  have c : Bits.sle (Bits.ofBitVec (2097152 : BitVec 32)) x.N = Bits.ofBool true := by
    rw [h, show (Bits.ofBitVec (2097152 : BitVec 32)) = n32 2097152 from rfl,
      sle_n32 _ _ (by omega) hN, decide_eq_true big]
  simp only [run_bind, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem run_digit {N sym : Nat} {es : Int} (h : x.N = n32 N) (he : x.es = i32 es)
    (hs : x.nextSym = n32 sym) (hsym : sym < 2) (hN : N < 2097152)
    (hes : -1 ≤ es ∧ es ≤ 4194304) :
    Steps E 3 (b2879 L x) m (b2893 L { x with es := i32 (es + ((sym + 1) * N : Nat)) }) m := by
  have s1 : Steps E 1 (b2879 L x) m (b2882 L x) m := by
    refine Steps.one ?_
    unfold b2879; dsimp only [step, step1]; unfold bb2879
    have c : Bits.sle (Bits.ofBitVec (2097152 : BitVec 32)) x.N = Bits.ofBool false := by
      rw [h, show (Bits.ofBitVec (2097152 : BitVec 32)) = n32 2097152 from rfl,
        sle_n32 _ _ (by omega) (by omega), decide_eq_false (by omega)]
    simp only [run_bind, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have mulN : ∀ d : Nat, d ≤ 2 → ∀ m' : Mem,
      (mul true false (n32 d) x.N).run m' = .ok (n32 (d * N), m') := by
    intro d hd m'
    rw [h]
    have : d * N ≤ 2 * 2097152 := Nat.mul_le_mul hd (by omega)
    exact mul_n32 d N m' (by omega) (by omega) (by omega)
  have addEs : ∀ d : Nat, d ≤ 2 → ∀ m' : Mem,
      (add true false x.es (n32 (d * N))).run m' = .ok (i32 (es + (d * N : Nat)), m') := by
    intro d hd m'
    have : d * N ≤ 2 * 2097152 := Nat.mul_le_mul hd (by omega)
    rw [he, ← i32_natCast]
    exact add_i32 _ _ m' (by omega) (by omega) (by omega) true
  obtain ⟨e0, e1⟩ := switch01 sym (by omega)
  rcases (by omega : sym = 0 ∨ sym = 1) with h0 | h1
  · have s2 : Steps E 1 (b2882 L x) m (b2884 L x) m := by
      refine Steps.one ?_
      unfold b2882; dsimp only [step, step1]; unfold bb2882
      rw [hs, h0]
      simp only [run_bind, Bits.run_switch, ok_bind]
      rw [← h0, ← hs]
      subst h0
      rfl
    have s3 : Steps E 1 (b2884 L x) m
        (b2893 L { x with es := i32 (es + ((sym + 1) * N : Nat)) }) m := by
      refine Steps.one ?_
      unfold b2884; dsimp only [step, step1]; unfold bb2884
      rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl]
      subst h0
      simp only [run_bind, mulN 1 (by omega), addEs 1 (by omega), run_pure, ok_bind]
      rfl
    exact (s1.trans s2).trans s3
  · have s2 : Steps E 1 (b2882 L x) m (b2889 L x) m := by
      refine Steps.one ?_
      unfold b2882; dsimp only [step, step1]; unfold bb2882
      rw [hs, h1]
      simp only [run_bind, Bits.run_switch, ok_bind]
      rw [← h1, ← hs]
      subst h1
      rfl
    have s3 : Steps E 1 (b2889 L x) m
        (b2893 L { x with es := i32 (es + ((sym + 1) * N : Nat)) }) m := by
      refine Steps.one ?_
      unfold b2889; dsimp only [step, step1]; unfold bb2889
      rw [show (Bits.ofBitVec (2 : BitVec 32)) = n32 2 from rfl]
      subst h1
      simp only [run_bind, mulN 2 (by omega), addEs 2 (by omega), run_pure, ok_bind]
      rfl
    exact (s1.trans s2).trans s3

/-! ## The head of `GET_MTF_VAL` -/

/-- The locals after a new selector is taken (`decompress.c:80-85`). -/
def nextGroup (L : Layout) (x : Locals) (gn g ml : Nat) : Locals :=
  { x with
    groupNo := n32 (gn + 1), groupPos := n32 50, gSel := n32 g, gMinlen := n32 ml,
    gLimit := .mem L.db (L.d + 45436 + 1032 * g : Nat),
    gBase := .mem L.db (L.d + 51628 + 1032 * g : Nat),
    gPerm := .mem L.db (L.d + 57820 + 1032 * g : Nat) }

/-- The locals after `groupPos--; zn = gMinlen;` (`decompress.c:87-88`). -/
def headLocals (x : Locals) (gp : Nat) : Locals :=
  { x with zn := x.gMinlen, groupPos := n32 (gp - 1) }

/-- What the selector's load reads, for the group of number `gn + 1`. -/
structure Sel (L : Layout) (m : Mem) (gn g ml : Nat) : Prop where
  D : Reg m L.db L.d 64144
  dal : L.d % 8 = 0
  hgn : gn + 1 < 18002
  hg : g < 6
  selector : At m L.db (L.d + 7884 + (gn + 1)) [.val (BitVec.ofNat 8 g)]
  minLen : At m L.db (L.d + 64012 + 4 * g) (encode 32 (BitVec.ofNat 32 ml))

theorem head3_same {gp : Nat} (h : x.groupPos = n32 gp) (h0 : 0 < gp) (h50 : gp ≤ 50) :
    Steps E 1 (b2922 L x) m (labelBlock L (headLocals x gp) .mtf3) m := by
  refine Steps.one ?_
  unfold b2922; dsimp only [step, step1]; unfold bb2922
  rw [h]
  simp only [run_bind, add_neg_one gp _ h0 (by omega), run_pure, ok_bind]
  rfl

theorem head5_same {gp : Nat} (h : x.groupPos = n32 gp) (h0 : 0 < gp) (h50 : gp ≤ 50) :
    Steps E 1 (b3395 L x) m (labelBlock L (headLocals x gp) .mtf5) m := by
  refine Steps.one ?_
  unfold b3395; dsimp only [step, step1]; unfold bb3395
  rw [h]
  simp only [run_bind, add_neg_one gp _ h0 (by omega), run_pure, ok_bind]
  rfl

theorem eq_zero {gp : Nat} (h : x.groupPos = n32 gp) (hgp : gp < 4294967296) :
    Bits.eq x.groupPos (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (decide (gp = 0)) := by
  rw [h, show (Bits.ofBitVec (0 : BitVec 32)) = n32 0 from rfl, eq_n32 _ _ hgp (by omega)]

/-- `bb2893`: `N *= 2`, and the test of `groupPos`. -/
theorem mid3 {N gp : Nat} (h : x.N = n32 N) (hp : x.groupPos = n32 gp) (hN : N < 2097152)
    (hgp : gp < 4294967296) :
    Steps E 1 (b2893 L x) m
      (if gp = 0 then b2896 L { x with N := n32 (N * 2) }
        else b2922 L { x with N := n32 (N * 2) }) m := by
  refine Steps.one ?_
  unfold b2893; dsimp only [step, step1]; unfold bb2893
  have mu : (mul true false x.N (Bits.ofBitVec (2 : BitVec 32))).run m = .ok (n32 (N * 2), m) := by
    rw [h, show (Bits.ofBitVec (2 : BitVec 32)) = n32 2 from rfl]
    exact mul_n32 N 2 m (by omega) (by omega) (by omega)
  simp only [run_bind, mu, eq_zero hp hgp, Bits.run_branch, run_pure, ok_bind]
  by_cases c : gp = 0
  · rw [decide_eq_true c, if_pos c]; rfl
  · rw [decide_eq_false c, if_neg c]; rfl

theorem head3_more {gp : Nat} (h : x.groupPos = n32 gp) (h0 : 0 < gp) (h50 : gp ≤ 50)
    {N : Nat} (hN : x.N = n32 N) (hN' : N < 2097152) :
    Steps E 2 (b2893 L x) m
      (labelBlock L (headLocals { x with N := n32 (N * 2) } gp) .mtf3) m := by
  have s1 := mid3 (E := E) (L := L) (m := m) hN h hN' (by omega)
  rw [if_neg (by omega)] at s1
  exact s1.trans (head3_same (x := { x with N := n32 (N * 2) }) h h0 h50)

/-- No selector is left (`decompress.c:78-79`), before `mtf3`. -/
theorem head3_err {N gn nS : Nat} (hN : x.N = n32 N) (hp : x.groupPos = n32 0)
    (hN' : N < 2097152) (hgn : x.groupNo = n32 gn) (hnS : x.nSelectors = n32 nS)
    (h : nS ≤ gn + 1) (hb : gn + 1 < 2147483648) (hb' : nS < 2147483648) :
    ∃ x', Steps E 2 (b2893 L x) m (exitBlock L x' (retCode .dataError)) m := by
  have s1 := mid3 (E := E) (L := L) (m := m) hN hp hN' (by omega)
  rw [if_pos rfl] at s1
  refine ⟨_, s1.trans (Steps.one (l' := exitBlock L
    { x with N := n32 (N * 2), groupNo := n32 (gn + 1) } (retCode .dataError)) ?_)⟩
  unfold b2896; dsimp only [step, step1]; unfold bb2896
  have ad : (add true false x.groupNo (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (n32 (gn + 1), m) := by
    rw [hgn]
    exact add_n32 gn 1 m hb true
  have c : Bits.sle x.nSelectors (n32 (gn + 1)) = Bits.ofBool true := by
    rw [hnS, sle_n32 _ _ hb' hb, decide_eq_true h]
  simp only [run_bind, ad, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem head3_next {N gn nS g ml : Nat} (hN : x.N = n32 N) (hp : x.groupPos = n32 0)
    (hN' : N < 2097152) (hgn : x.groupNo = n32 gn) (hnS : x.nSelectors = n32 nS)
    (h : gn + 1 < nS) (hb' : nS < 2147483648) (sel : Sel L m gn g ml) :
    Steps E 4 (b2893 L x) m
      (labelBlock L (headLocals (nextGroup L { x with N := n32 (N * 2) } gn g ml) 50) .mtf3) m := by
  have s1 := mid3 (E := E) (L := L) (m := m) hN hp hN' (by omega)
  rw [if_pos rfl] at s1
  have s2 : Steps E 1 (b2896 L { x with N := n32 (N * 2) }) m
      (b2900 L { x with N := n32 (N * 2), groupNo := n32 (gn + 1) }) m := by
    refine Steps.one ?_
    unfold b2896; dsimp only [step, step1]; unfold bb2896
    have ad : (add true false x.groupNo (Bits.ofBitVec (1 : BitVec 32))).run m =
        .ok (n32 (gn + 1), m) := by
      rw [hgn]
      exact add_n32 gn 1 m (by omega) true
    have c : Bits.sle x.nSelectors (n32 (gn + 1)) = Bits.ofBool false := by
      rw [hnS, sle_n32 _ _ hb' (by omega), decide_eq_false (by omega)]
    simp only [run_bind, ad, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s3 : Steps E 1 (b2900 L { x with N := n32 (N * 2), groupNo := n32 (gn + 1) }) m
      (b2922 L (nextGroup L { x with N := n32 (N * 2) } gn g ml)) m := by
    refine Steps.one ?_
    have hD := sel.D
    have hg := sel.hg
    have hgn' := sel.hgn
    have dal := sel.dal
    unfold b2900; dsimp only [step, step1]; unfold bb2900
    have g1 : (gep L.dp [7884]).run m = .ok (.mem L.db (L.d + 7884 : Nat), m) :=
      gepN hD 7884 (by omega) (by omega) (by omega)
    have g2 : (gep (.mem L.db (L.d + 7884 : Nat)) [((gn + 1 : Nat) : Int)]).run m =
        .ok (.mem L.db (L.d + 7884 + (gn + 1) : Nat), m) :=
      gepN hD _ (by omega) (by omega) (by omega)
    have l1 := ld8 hD sel.selector
    have z : (Bits.ofBitVec (BitVec.ofNat 8 g)).setWidth 32 = n32 g := by
      rw [zext_byte32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g3 : (gep L.dp [64012]).run m = .ok (.mem L.db (L.d + 64012 : Nat), m) :=
      gepN hD 64012 (by omega) (by omega) (by omega)
    have g4 : (gep (.mem L.db (L.d + 64012 : Nat)) [(g : Int) * 4]).run m =
        .ok (.mem L.db (L.d + 64012 + 4 * g : Nat), m) :=
      gepN hD _ (by omega) (by omega) (by omega)
    have l2 : (load 32 (.mem L.db (L.d + 64012 + 4 * g : Nat)) 4).run m = .ok (n32 ml, m) :=
      ld32 hD sel.minLen (by omega)
    have tab : ∀ base : Nat, base + 1032 * g ≤ 64144 →
        (gep L.dp [(base : Int)]).run m = .ok (.mem L.db (L.d + base : Nat), m) ∧
        (gep (.mem L.db (L.d + base : Nat)) [(g : Int) * 1032]).run m =
          .ok (.mem L.db (L.d + base + 1032 * g : Nat), m) ∧
        (gep (.mem L.db (L.d + base + 1032 * g : Nat)) []).run m =
          .ok (.mem L.db (L.d + base + 1032 * g : Nat), m) := fun base hb =>
      ⟨gepN hD _ (by omega) (by omega) (by omega),
        gepN hD _ (by omega) (by omega) (by omega), gepNil hD (by omega)⟩
    obtain ⟨a1, a2, a3⟩ := tab 45436 (by omega)
    obtain ⟨c1, c2, c3⟩ := tab 57820 (by omega)
    obtain ⟨d1, d2, d3⟩ := tab 51628 (by omega)
    simp only [show ((45436 : Nat) : Int) = 45436 from rfl,
      show ((57820 : Nat) : Int) = 57820 from rfl,
      show ((51628 : Nat) : Int) = 51628 from rfl] at a1 c1 d1
    simp only [run_bind, g1, index_n32 (gn + 1) (by omega), g2, l1, z, g3,
      index_n32 g (by omega), g4, l2, a1, a2, a3, c1, c2, c3, d1, d2, d3, run_pure, ok_bind]
    rfl
  have s4 := head3_same (E := E) (L := L) (m := m) (gp := 50)
    (x := nextGroup L { x with N := n32 (N * 2) } gn g ml) rfl (by omega) (by omega)
  exact ((s1.trans s2).trans s3).trans s4

/-! ### Before `mtf5` -/

/-- `bb3366`: `nblock++`, and the test of `groupPos`. -/
theorem mid5 {nb gp : Nat} (h : x.nblock = n32 nb) (hp : x.groupPos = n32 gp)
    (hb : nb < 1000000) (hgp : gp < 4294967296) :
    Steps E 1 (b3366 L x) m
      (if gp = 0 then b3369 L { x with nblock := n32 (nb + 1) }
        else b3395 L { x with nblock := n32 (nb + 1) }) m := by
  refine Steps.one ?_
  unfold b3366; dsimp only [step, step1]; unfold bb3366
  have ad : (add true false x.nblock (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (n32 (nb + 1), m) := by
    rw [h]
    exact add_n32 nb 1 m (by omega) true
  simp only [run_bind, ad, eq_zero hp hgp, Bits.run_branch, run_pure, ok_bind]
  by_cases c : gp = 0
  · rw [decide_eq_true c, if_pos c]; rfl
  · rw [decide_eq_false c, if_neg c]; rfl

theorem head5_more {nb gp : Nat} (h : x.nblock = n32 nb) (hp : x.groupPos = n32 gp)
    (hb : nb < 1000000) (h0 : 0 < gp) (h50 : gp ≤ 50) :
    Steps E 2 (b3366 L x) m
      (labelBlock L (headLocals { x with nblock := n32 (nb + 1) } gp) .mtf5) m := by
  have s1 := mid5 (E := E) (L := L) (m := m) h hp hb (by omega)
  rw [if_neg (by omega)] at s1
  exact s1.trans (head5_same (x := { x with nblock := n32 (nb + 1) }) hp h0 h50)

/-- No selector is left (`decompress.c:78-79`), before `mtf5`. -/
theorem head5_err {nb gn nS : Nat} (h : x.nblock = n32 nb) (hp : x.groupPos = n32 0)
    (hb : nb < 1000000) (hgn : x.groupNo = n32 gn) (hnS : x.nSelectors = n32 nS)
    (hh : nS ≤ gn + 1) (hb1 : gn + 1 < 2147483648) (hb' : nS < 2147483648) :
    ∃ x', Steps E 2 (b3366 L x) m (exitBlock L x' (retCode .dataError)) m := by
  have s1 := mid5 (E := E) (L := L) (m := m) h hp hb (by omega)
  rw [if_pos rfl] at s1
  refine ⟨_, s1.trans (Steps.one (l' := exitBlock L
    { x with nblock := n32 (nb + 1), groupNo := n32 (gn + 1) } (retCode .dataError)) ?_)⟩
  unfold b3369; dsimp only [step, step1]; unfold bb3369
  have ad : (add true false x.groupNo (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (n32 (gn + 1), m) := by
    rw [hgn]
    exact add_n32 gn 1 m hb1 true
  have c : Bits.sle x.nSelectors (n32 (gn + 1)) = Bits.ofBool true := by
    rw [hnS, sle_n32 _ _ hb' hb1, decide_eq_true hh]
  simp only [run_bind, ad, c, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem head5_next {nb gn nS g ml : Nat} (h : x.nblock = n32 nb) (hp : x.groupPos = n32 0)
    (hb : nb < 1000000) (hgn : x.groupNo = n32 gn) (hnS : x.nSelectors = n32 nS)
    (hh : gn + 1 < nS) (hb' : nS < 2147483648) (sel : Sel L m gn g ml) :
    Steps E 4 (b3366 L x) m
      (labelBlock L
        (headLocals (nextGroup L { x with nblock := n32 (nb + 1) } gn g ml) 50) .mtf5) m := by
  have s1 := mid5 (E := E) (L := L) (m := m) h hp hb (by omega)
  rw [if_pos rfl] at s1
  have s2 : Steps E 1 (b3369 L { x with nblock := n32 (nb + 1) }) m
      (b3373 L { x with nblock := n32 (nb + 1), groupNo := n32 (gn + 1) }) m := by
    refine Steps.one ?_
    unfold b3369; dsimp only [step, step1]; unfold bb3369
    have ad : (add true false x.groupNo (Bits.ofBitVec (1 : BitVec 32))).run m =
        .ok (n32 (gn + 1), m) := by
      rw [hgn]
      exact add_n32 gn 1 m (by omega) true
    have c : Bits.sle x.nSelectors (n32 (gn + 1)) = Bits.ofBool false := by
      rw [hnS, sle_n32 _ _ hb' (by omega), decide_eq_false (by omega)]
    simp only [run_bind, ad, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s3 : Steps E 1 (b3373 L { x with nblock := n32 (nb + 1), groupNo := n32 (gn + 1) }) m
      (b3395 L (nextGroup L { x with nblock := n32 (nb + 1) } gn g ml)) m := by
    refine Steps.one ?_
    have hD := sel.D
    have hg := sel.hg
    have hgn' := sel.hgn
    have dal := sel.dal
    unfold b3373; dsimp only [step, step1]; unfold bb3373
    have g1 : (gep L.dp [7884]).run m = .ok (.mem L.db (L.d + 7884 : Nat), m) :=
      gepN hD 7884 (by omega) (by omega) (by omega)
    have g2 : (gep (.mem L.db (L.d + 7884 : Nat)) [((gn + 1 : Nat) : Int)]).run m =
        .ok (.mem L.db (L.d + 7884 + (gn + 1) : Nat), m) :=
      gepN hD _ (by omega) (by omega) (by omega)
    have l1 := ld8 hD sel.selector
    have z : (Bits.ofBitVec (BitVec.ofNat 8 g)).setWidth 32 = n32 g := by
      rw [zext_byte32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g3 : (gep L.dp [64012]).run m = .ok (.mem L.db (L.d + 64012 : Nat), m) :=
      gepN hD 64012 (by omega) (by omega) (by omega)
    have g4 : (gep (.mem L.db (L.d + 64012 : Nat)) [(g : Int) * 4]).run m =
        .ok (.mem L.db (L.d + 64012 + 4 * g : Nat), m) :=
      gepN hD _ (by omega) (by omega) (by omega)
    have l2 : (load 32 (.mem L.db (L.d + 64012 + 4 * g : Nat)) 4).run m = .ok (n32 ml, m) :=
      ld32 hD sel.minLen (by omega)
    have tab : ∀ base : Nat, base + 1032 * g ≤ 64144 →
        (gep L.dp [(base : Int)]).run m = .ok (.mem L.db (L.d + base : Nat), m) ∧
        (gep (.mem L.db (L.d + base : Nat)) [(g : Int) * 1032]).run m =
          .ok (.mem L.db (L.d + base + 1032 * g : Nat), m) ∧
        (gep (.mem L.db (L.d + base + 1032 * g : Nat)) []).run m =
          .ok (.mem L.db (L.d + base + 1032 * g : Nat), m) := fun base hb =>
      ⟨gepN hD _ (by omega) (by omega) (by omega),
        gepN hD _ (by omega) (by omega) (by omega), gepNil hD (by omega)⟩
    obtain ⟨a1, a2, a3⟩ := tab 45436 (by omega)
    obtain ⟨c1, c2, c3⟩ := tab 57820 (by omega)
    obtain ⟨d1, d2, d3⟩ := tab 51628 (by omega)
    simp only [show ((45436 : Nat) : Int) = 45436 from rfl,
      show ((57820 : Nat) : Int) = 57820 from rfl,
      show ((51628 : Nat) : Int) = 51628 from rfl] at a1 c1 d1
    simp only [run_bind, g1, index_n32 (gn + 1) (by omega), g2, l1, z, g3,
      index_n32 g (by omega), g4, l2, a1, a2, a3, c1, c2, c3, d1, d2, d3, run_pure, ok_bind]
    rfl
  have s4 := head5_same (E := E) (L := L) (m := m) (gp := 50)
    (x := nextGroup L { x with nblock := n32 (nb + 1) } gn g ml) rfl (by omega) (by omega)
  exact ((s1.trans s2).trans s3).trans s4

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
