import fn.BZ2_decompress.SymbolsMem

/-!
# The blocks of `GET_MTF_VAL`'s lookup (`decompress.c:90-101`)

The loop's head is `bb2770` (after `mtf1` and `mtf2`), `bb2993` (after `mtf3` and `mtf4`) or
`bb3466` (after `mtf5` and `mtf6`). Each ends in one of three ways: the code is too long
(`err`), one more bit is read (`more`), or the symbol is found (`found`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)

namespace Sym

/-- The loads of the lookup at code length `zn`, in the tables of group `G`. -/
structure Tab (L : Layout) (x : Locals) (m : Mem) (G zn v : Nat) (lim bas : Int) : Prop where
  D : Reg m L.db L.d 64144
  dal : L.d % 8 = 0
  hG : G < 6
  hzn : zn ≤ 20
  hv : v < 2097152
  zn_ : x.zn = n32 zn
  zvec : x.zvec = n32 v
  gLimit : x.gLimit = .mem L.db (L.d + 45436 + 1032 * G : Nat)
  gBase : x.gBase = .mem L.db (L.d + 51628 + 1032 * G : Nat)
  gPerm : x.gPerm = .mem L.db (L.d + 57820 + 1032 * G : Nat)
  limit : At m L.db (L.d + 45436 + 1032 * G + 4 * zn) (encode 32 (BitVec.ofInt 32 lim))
  base : At m L.db (L.d + 51628 + 1032 * G + 4 * zn) (encode 32 (BitVec.ofInt 32 bas))
  lim_range : -1073741824 ≤ lim ∧ lim < 1073741824
  bas_range : -1073741824 ≤ bas ∧ bas < 1073741824

section
variable {E : Env} {L : Layout} {x : Locals} {m : Mem} {G zn v : Nat} {lim bas : Int}

/-- `limit[zn]`: the two instructions of the three blocks that compare with it. -/
theorem Tab.gLim (t : Tab L x m G zn v lim bas) :
    (gep x.gLimit [(zn : Int) * 4]).run m =
      .ok (.mem L.db (L.d + 45436 + 1032 * G + 4 * zn : Nat), m) := by
  have := t.hG
  have := t.hzn
  rw [t.gLimit]
  exact gepN t.D _ (by omega) (by omega) (by omega)

theorem Tab.ldLim (t : Tab L x m G zn v lim bas) :
    (load 32 (.mem L.db (L.d + 45436 + 1032 * G + 4 * zn : Nat)) 4).run m = .ok (i32 lim, m) := by
  have := t.dal
  exact ld32 t.D t.limit (by omega)

theorem Tab.gBas (t : Tab L x m G zn v lim bas) :
    (gep x.gBase [(zn : Int) * 4]).run m =
      .ok (.mem L.db (L.d + 51628 + 1032 * G + 4 * zn : Nat), m) := by
  have := t.hG
  have := t.hzn
  rw [t.gBase]
  exact gepN t.D _ (by omega) (by omega) (by omega)

theorem Tab.ldBas (t : Tab L x m G zn v lim bas) :
    (load 32 (.mem L.db (L.d + 51628 + 1032 * G + 4 * zn : Nat)) 4).run m = .ok (i32 bas, m) := by
  have := t.dal
  exact ld32 t.D t.base (by omega)

theorem Tab.cmpLim (t : Tab L x m G zn v lim bas) :
    Bits.sle x.zvec (i32 lim) = Bits.ofBool (decide ((v : Int) ≤ lim)) := by
  have := t.hv
  have := t.lim_range
  rw [t.zvec, ← i32_natCast, sle_i32 _ _ (by omega) (by omega)]

theorem Tab.subBas (t : Tab L x m G zn v lim bas) (m' : Mem) :
    (sub true false x.zvec (i32 bas)).run m' = .ok (i32 ((v : Int) - bas), m') := by
  have := t.hv
  have := t.bas_range
  rw [t.zvec, ← i32_natCast, sub_i32 _ _ _ (by omega) (by omega) (by omega)]

theorem Tab.index (t : Tab L x m G zn v lim bas) :
    (x.zn.signExtend 64).index.run m = .ok ((zn : Int), m) := by
  have := t.hzn
  rw [t.zn_]
  exact index_n32 zn (by omega) m

theorem Tab.tooLong (t : Tab L x m G zn v lim bas) :
    Bits.slt (Bits.ofBitVec (20 : BitVec 32)) x.zn = Bits.ofBool false := by
  have := t.hzn
  rw [t.zn_, show (Bits.ofBitVec (20 : BitVec 32)) = n32 20 from rfl,
    slt_n32 20 zn (by omega) (by omega), decide_eq_false (by omega)]

theorem Tab.succ (t : Tab L x m G zn v lim bas) (m' : Mem) :
    (add true false x.zn (Bits.ofBitVec (1 : BitVec 32))).run m' = .ok (n32 (zn + 1), m') := by
  have := t.hzn
  rw [t.zn_]
  exact add_n32 zn 1 m' (by omega) true

/-- The two range checks of `decompress.c:98-100`, and `perm`'s entry. -/
structure Found (L : Layout) (m : Mem) (G v : Nat) (bas : Int) (sym : Nat) : Prop where
  lo : 0 ≤ (v : Int) - bas
  hi : (v : Int) - bas < 258
  perm : At m L.db (L.d + 57820 + 1032 * G + 4 * ((v : Int) - bas).toNat)
    (encode 32 (BitVec.ofNat 32 sym))

theorem Found.neg {sym} (f : Found L m G v bas sym) :
    Bits.slt (i32 ((v : Int) - bas)) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool false := by
  have := f.lo
  have := f.hi
  rw [show (Bits.ofBitVec (0 : BitVec 32)) = i32 0 from rfl,
    slt_i32 _ _ (by omega) (by omega), decide_eq_false (by omega)]

theorem Found.big {sym} (f : Found L m G v bas sym) :
    Bits.sle (Bits.ofBitVec (258 : BitVec 32)) (i32 ((v : Int) - bas)) = Bits.ofBool false := by
  have := f.lo
  have := f.hi
  rw [show (Bits.ofBitVec (258 : BitVec 32)) = i32 258 from rfl,
    sle_i32 _ _ (by omega) (by omega), decide_eq_false (by omega)]

theorem Found.index {sym} (f : Found L m G v bas sym) :
    ((i32 ((v : Int) - bas)).signExtend 64).index.run m = .ok ((v : Int) - bas, m) := by
  have := f.lo
  have := f.hi
  exact index_i32 _ (by omega) (by omega) m

theorem Found.gPerm {sym zn lim} (f : Found L m G v bas sym) (t : Tab L x m G zn v lim bas) :
    (gep x.gPerm [((v : Int) - bas) * 4]).run m =
      .ok (.mem L.db (L.d + 57820 + 1032 * G + 4 * ((v : Int) - bas).toNat : Nat), m) := by
  have := t.hG
  have := f.lo
  have := f.hi
  rw [t.gPerm]
  exact gepN t.D _ (by omega) (by omega) (by omega)

theorem Found.load {sym zn lim} (f : Found L m G v bas sym) (t : Tab L x m G zn v lim bas) :
    (load 32 (.mem L.db (L.d + 57820 + 1032 * G + 4 * ((v : Int) - bas).toNat : Nat)) 4).run m =
      .ok (n32 sym, m) := by
  have := t.dal
  exact ld32 t.D f.perm (by omega)

end

/-! ## The blocks -/

section
variable {E : Env} {L : Layout} {x : Locals} {m : Mem} {G zn v sym : Nat} {lim bas : Int}

theorem tooLong_true (h : x.zn = n32 zn) (hz : 20 < zn) (hzb : zn < 2147483648) :
    Bits.slt (Bits.ofBitVec (20 : BitVec 32)) x.zn = Bits.ofBool true := by
  rw [h, show (Bits.ofBitVec (20 : BitVec 32)) = n32 20 from rfl,
    slt_n32 20 zn (by omega) hzb, decide_eq_true hz]

theorem look1_err (h : x.zn = n32 zn) (hz : 20 < zn) (hzb : zn < 2147483648) :
    Steps E 1 (b2770 L x) m (exitBlock L x (retCode .dataError)) m := by
  refine Steps.one ?_
  unfold b2770; dsimp only [step, step1]; unfold bb2770
  simp only [run_bind, tooLong_true h hz hzb, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem look3_err (h : x.zn = n32 zn) (hz : 20 < zn) (hzb : zn < 2147483648) :
    Steps E 1 (b2993 L x) m (exitBlock L x (retCode .dataError)) m := by
  refine Steps.one ?_
  unfold b2993; dsimp only [step, step1]; unfold bb2993
  simp only [run_bind, tooLong_true h hz hzb, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem look5_err (h : x.zn = n32 zn) (hz : 20 < zn) (hzb : zn < 2147483648) :
    Steps E 1 (b3466 L x) m (exitBlock L x (retCode .dataError)) m := by
  refine Steps.one ?_
  unfold b3466; dsimp only [step, step1]; unfold bb3466
  simp only [run_bind, tooLong_true h hz hzb, Bits.run_branch, ↓reduceIte, run_pure, ok_bind]
  rfl

theorem look1_more (t : Tab L x m G zn v lim bas) (h : lim < (v : Int)) :
    Steps E 3 (b2770 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf2) m := by
  have c : decide ((v : Int) ≤ lim) = false := decide_eq_false (by omega)
  have s1 : Steps E 1 (b2770 L x) m (b2773 L x) m := by
    refine Steps.one ?_
    unfold b2770; dsimp only [step, step1]; unfold bb2770
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b2773 L x) m (b2779 L x) m := by
    refine Steps.one ?_
    unfold b2773; dsimp only [step, step1]; unfold bb2773
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b2779 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf2) m := by
    refine Steps.one ?_
    unfold b2779; dsimp only [step, step1]; unfold bb2779
    simp only [run_bind, t.succ, run_pure, ok_bind]
    rfl
  exact (s1.trans s2).trans s3

theorem look3_more (t : Tab L x m G zn v lim bas) (h : lim < (v : Int)) :
    Steps E 3 (b2993 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf4) m := by
  have c : decide ((v : Int) ≤ lim) = false := decide_eq_false (by omega)
  have s1 : Steps E 1 (b2993 L x) m (b2996 L x) m := by
    refine Steps.one ?_
    unfold b2993; dsimp only [step, step1]; unfold bb2993
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b2996 L x) m (b3002 L x) m := by
    refine Steps.one ?_
    unfold b2996; dsimp only [step, step1]; unfold bb2996
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b3002 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf4) m := by
    refine Steps.one ?_
    unfold b3002; dsimp only [step, step1]; unfold bb3002
    simp only [run_bind, t.succ, run_pure, ok_bind]
    rfl
  exact (s1.trans s2).trans s3

theorem look5_more (t : Tab L x m G zn v lim bas) (h : lim < (v : Int)) :
    Steps E 3 (b3466 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf6) m := by
  have c : decide ((v : Int) ≤ lim) = false := decide_eq_false (by omega)
  have s1 : Steps E 1 (b3466 L x) m (b3469 L x) m := by
    refine Steps.one ?_
    unfold b3466; dsimp only [step, step1]; unfold bb3466
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b3469 L x) m (b3475 L x) m := by
    refine Steps.one ?_
    unfold b3469; dsimp only [step, step1]; unfold bb3469
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b3475 L x) m (labelBlock L { x with zn := n32 (zn + 1) } .mtf6) m := by
    refine Steps.one ?_
    unfold b3475; dsimp only [step, step1]; unfold bb3475
    simp only [run_bind, t.succ, run_pure, ok_bind]
    rfl
  exact (s1.trans s2).trans s3

theorem look1_found (t : Tab L x m G zn v lim bas) (f : Found L m G v bas sym)
    (h : (v : Int) ≤ lim) :
    Steps E 5 (b2770 L x) m (b2871 L { x with nextSym := n32 sym }) m := by
  have c : decide ((v : Int) ≤ lim) = true := decide_eq_true h
  have s1 : Steps E 1 (b2770 L x) m (b2773 L x) m := by
    refine Steps.one ?_
    unfold b2770; dsimp only [step, step1]; unfold bb2770
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b2773 L x) m (b2850 L x) m := by
    refine Steps.one ?_
    unfold b2773; dsimp only [step, step1]; unfold bb2773
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b2850 L x) m (b2856 L x) m := by
    refine Steps.one ?_
    unfold b2850; dsimp only [step, step1]; unfold bb2850
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.neg, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s4 : Steps E 1 (b2856 L x) m (b2863 L x) m := by
    refine Steps.one ?_
    unfold b2856; dsimp only [step, step1]; unfold bb2856
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.big, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s5 : Steps E 1 (b2863 L x) m (b2871 L { x with nextSym := n32 sym }) m := by
    refine Steps.one ?_
    unfold b2863; dsimp only [step, step1]; unfold bb2863
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.index, f.gPerm t, f.load t,
      run_pure, ok_bind]
    rfl
  exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem look5_found (t : Tab L x m G zn v lim bas) (f : Found L m G v bas sym)
    (h : (v : Int) ≤ lim) :
    Steps E 5 (b3466 L x) m (b2871 L { x with nextSym := n32 sym }) m := by
  have c : decide ((v : Int) ≤ lim) = true := decide_eq_true h
  have s1 : Steps E 1 (b3466 L x) m (b3469 L x) m := by
    refine Steps.one ?_
    unfold b3466; dsimp only [step, step1]; unfold bb3466
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b3469 L x) m (b3546 L x) m := by
    refine Steps.one ?_
    unfold b3469; dsimp only [step, step1]; unfold bb3469
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b3546 L x) m (b3552 L x) m := by
    refine Steps.one ?_
    unfold b3546; dsimp only [step, step1]; unfold bb3546
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.neg, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s4 : Steps E 1 (b3552 L x) m (b3559 L x) m := by
    refine Steps.one ?_
    unfold b3552; dsimp only [step, step1]; unfold bb3552
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.big, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s5 : Steps E 1 (b3559 L x) m (b2871 L { x with nextSym := n32 sym }) m := by
    refine Steps.one ?_
    unfold b3559; dsimp only [step, step1]; unfold bb3559
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.index, f.gPerm t, f.load t,
      run_pure, ok_bind]
    rfl
  exact (((s1.trans s2).trans s3).trans s4).trans s5

/-- After a RUNA or RUNB (`mtf4`): another one goes on with the run (`bb2879`), another symbol
ends it (`bb3100`). -/
theorem look3_found (t : Tab L x m G zn v lim bas) (f : Found L m G v bas sym)
    (h : (v : Int) ≤ lim) (hsym : sym < 4294967296) :
    Steps E 5 (b2993 L x) m
      (if sym < 2 then b2879 L { x with nextSym := n32 sym }
        else b3100 L { x with nextSym := n32 sym }) m := by
  have c : decide ((v : Int) ≤ lim) = true := decide_eq_true h
  have s1 : Steps E 1 (b2993 L x) m (b2996 L x) m := by
    refine Steps.one ?_
    unfold b2993; dsimp only [step, step1]; unfold bb2993
    simp only [run_bind, t.tooLong, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure,
      ok_bind]
    rfl
  have s2 : Steps E 1 (b2996 L x) m (b3073 L x) m := by
    refine Steps.one ?_
    unfold b2996; dsimp only [step, step1]; unfold bb2996
    simp only [run_bind, t.index, t.gLim, t.ldLim, t.cmpLim, c, Bits.run_branch,
      ↓reduceIte, run_pure, ok_bind]
    rfl
  have s3 : Steps E 1 (b3073 L x) m (b3079 L x) m := by
    refine Steps.one ?_
    unfold b3073; dsimp only [step, step1]; unfold bb3073
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.neg, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s4 : Steps E 1 (b3079 L x) m (b3086 L x) m := by
    refine Steps.one ?_
    unfold b3079; dsimp only [step, step1]; unfold bb3079
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.big, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, ok_bind]
    rfl
  have s5 : Steps E 1 (b3086 L x) m
      (if sym < 2 then b2879 L { x with nextSym := n32 sym }
        else b3100 L { x with nextSym := n32 sym }) m := by
    refine Steps.one ?_
    unfold b3086; dsimp only [step, step1]; unfold bb3086
    simp only [run_bind, t.index, t.gBas, t.ldBas, t.subBas, f.index, f.gPerm t, f.load t,
      Bits.run_switch, run_pure, ok_bind]
    have e1 : (BitVec.ofNat 32 sym == 1) = decide (sym = 1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        show (1 : BitVec 32).toNat = 1 from rfl]
      omega
    have e0 : (BitVec.ofNat 32 sym == 0) = decide (sym = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        show (0 : BitVec 32).toNat = 0 from rfl]
      omega
    rw [e1, e0]
    by_cases h1 : sym = 1
    · subst h1
      rfl
    by_cases h0 : sym = 0
    · subst h0
      rfl
    rw [decide_eq_false h1, decide_eq_false h0, if_neg (show ¬ sym < 2 by omega)]
    rfl
  exact (((s1.trans s2).trans s3).trans s4).trans s5

end

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
