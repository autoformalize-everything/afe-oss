import fn.sendMTFValues.StateFrame

/-!
# `sendMTFValues`, choosing the tables: runs, operations and the arrays of the section

* `Run`: a `Reach` of at most `B` blocks, so that bounds add up without counting exactly;
* the address and store lemmas the section uses;
* what the arrays of the section hold, as predicates on memory (`LenAt`, `RfAt`, `SelAt`,
  `PackAt`, `FaveAt`, `CostAt`), and that a run which writes other bytes keeps them.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-! ## Runs of bounded length -/

/-- From `l` in `m` the run goes on to `l'` in `m'` in at most `B` blocks. -/
def Run (E : Env) (B : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ B, Reach E k l m l' m'

theorem Run.refl (E : Env) (B : Nat) (l : Label) (m : Mem) : Run E B l m l m :=
  ⟨0, Nat.zero_le _, Reach.refl _ _ _⟩

theorem Run.one {E : Env} {l l' : Label} {m m' : Mem}
    (h : (step E l).run m = .ok (.jump l', m')) : Run E 1 l m l' m' :=
  ⟨1, le_rfl, Reach.block h⟩

theorem Run.trans {E : Env} {B1 B2 : Nat} {l l1 l2 : Label} {m m1 m2 : Mem}
    (h1 : Run E B1 l m l1 m1) (h2 : Run E B2 l1 m1 l2 m2) : Run E (B1 + B2) l m l2 m2 := by
  obtain ⟨k1, b1, r1⟩ := h1
  obtain ⟨k2, b2, r2⟩ := h2
  exact ⟨k1 + k2, by omega, r1.trans r2⟩

theorem Run.mono {E : Env} {B B' : Nat} {l l' : Label} {m m' : Mem} (h : Run E B l m l' m')
    (hb : B ≤ B') : Run E B' l m l' m' := by
  obtain ⟨k, hk, r⟩ := h
  exact ⟨k, le_trans hk hb, r⟩

/-! ## Operations -/

/-- A `getelementptr` with one constant offset that stays in the object. -/
theorem gepN {m : Mem} {b n : Nat} (h : Obj8 m b n) (o k : Nat) (d : Int) (hd : d = k)
    (hn : o + k ≤ n) : (gep (.mem b o) [d]).run m = .ok (.mem b (o + k : Nat), m) := by
  subst hd
  rw [gep1 h _ _ (by omega) (by omega) (by omega) (by omega)]
  congr 3

/-- `add nsw` of two small numbers. -/
theorem addN (a b : Nat) (h : a + b < 2 ^ 31) (m : Mem) :
    (add true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), m) := by
  rw [run_add_nsw (by rw [bsW.saddOverflow_ofNat32 a b h]; simp), bsW.ofNat_add32]

theorem store32 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o align : Nat) (v : BitVec 32)
    (hn : o + 4 ≤ n) (ha : o % align = 0) :
    ∃ m', (store (Bits.ofBitVec v) (.mem b o) align).run m = .ok ((), m') ∧
      Unchanged (fun b' i => b' = b ∧ o ≤ i ∧ i < o + 4) m m' ∧
      readBytes (bytesOf m' b) o 4 = encode 32 v :=
  store_enc h 32 o align v hn ha

theorem store16 {m : Mem} {b n : Nat} (h : Obj8 m b n) (o align : Nat) (v : BitVec 16)
    (hn : o + 2 ≤ n) (ha : o % align = 0) :
    ∃ m', (store (Bits.ofBitVec v) (.mem b o) align).run m = .ok ((), m') ∧
      Unchanged (fun b' i => b' = b ∧ o ≤ i ∧ i < o + 2) m m' ∧
      readBytes (bytesOf m' b) o 2 = encode 16 v :=
  store_enc h 16 o align v hn ha

/-! ## The arrays -/

/-- `s->len[t][v]` holds `len[t][v]` for the tables `t < n`. -/
def LenAt (m : Mem) (c : Call) (len : Array (Array Nat)) (n : Nat) : Prop :=
  ∀ t < n, ∀ v < c.alpha,
    (bytesOf m c.sb)[c.so + 37708 + 258 * t + v]! = .val (BitVec.ofNat 8 ((len[t]!)[v]!))

/-- `s->rfreq[t][v]` holds `rf[t][v]` for the `nGroups` tables. -/
def RfAt (m : Mem) (c : Call) (rf : Array (Array Nat)) : Prop :=
  ∀ t < c.nGroups, ∀ v < c.alpha,
    readBytes (bytesOf m c.sb) (c.so + 45448 + 1032 * t + 4 * v) 4 =
      encode 32 (BitVec.ofNat 32 ((rf[t]!)[v]!))

/-- `s->selector` holds the selectors `sel`. -/
def SelAt (m : Mem) (c : Call) (sel : Array Nat) : Prop :=
  ∀ i < sel.size, (bytesOf m c.sb)[c.so + 1704 + i]! = .val (BitVec.ofNat 8 (sel[i]!))

/-- `s->len_pack[v][j]` holds `len[2j+1][v] << 16 | len[2j][v]` (`compress.c:336-338`). -/
def PackAt (m : Mem) (c : Call) (len : Array (Array Nat)) : Prop :=
  ∀ v < c.alpha, ∀ j < 3,
    readBytes (bytesOf m c.sb) (c.so + 51640 + 16 * v + 4 * j) 4 =
      encode 32 (BitVec.ofNat 32 ((len[2 * j]!)[v]! + 65536 * (len[2 * j + 1]!)[v]!))

/-- `fave[t]`, the second stack object, holds `F t`. -/
def FaveAt (m : Mem) (st : Nat) (F : Nat → Nat) : Prop :=
  ∀ t < 6, readBytes (bytesOf m (st + 1)) (4 * t) 4 = encode 32 (BitVec.ofNat 32 (F t))

/-- `cost[t]`, the first stack object, holds `C t` for `t < n`. -/
def CostAt (m : Mem) (st n : Nat) (C : Nat → Nat) : Prop :=
  ∀ t < n, readBytes (bytesOf m st) (2 * t) 2 = encode 16 (BitVec.ofNat 16 (C t))

section
variable {W : Nat → Nat → Prop} {m m' : Mem} {c : Call}

theorem LenAt.frame {len : Array (Array Nat)} {n : Nat} (h : LenAt m c len n)
    (u : Unchanged W m m') (hb : c.sb < m.size) (ha : c.alpha ≤ 258) (hn : n ≤ 6)
    (hw : ∀ i, c.so + 37708 ≤ i → i < c.so + 39256 → ¬ W c.sb i) : LenAt m' c len n := by
  intro t ht v hv
  rw [u.byte hb (hw _ (by omega) (by omega))]
  exact h t ht v hv

theorem RfAt.frame {rf : Array (Array Nat)} (h : RfAt m c rf) (u : Unchanged W m m')
    (hb : c.sb < m.size) (ha : c.alpha ≤ 258)
    (hw : ∀ i, c.so + 45448 ≤ i → i < c.so + 51640 → ¬ W c.sb i) : RfAt m' c rf := by
  intro t ht v hv
  have := (nGroups_bounds c).2
  rw [u.read hb fun i h1 h2 => hw i (by omega) (by omega)]
  exact h t ht v hv

theorem SelAt.frame {sel : Array Nat} (h : SelAt m c sel) (u : Unchanged W m m')
    (hb : c.sb < m.size) (hn : sel.size ≤ 18002)
    (hw : ∀ i, c.so + 1704 ≤ i → i < c.so + 19706 → ¬ W c.sb i) : SelAt m' c sel := by
  intro i hi
  rw [u.byte hb (hw _ (by omega) (by omega))]
  exact h i hi

theorem PackAt.frame {len : Array (Array Nat)} (h : PackAt m c len) (u : Unchanged W m m')
    (hb : c.sb < m.size) (ha : c.alpha ≤ 258)
    (hw : ∀ i, c.so + 51640 ≤ i → i < c.so + 55768 → ¬ W c.sb i) : PackAt m' c len := by
  intro v hv j hj
  rw [u.read hb fun i h1 h2 => hw i (by omega) (by omega)]
  exact h v hv j hj

theorem FaveAt.frame {st : Nat} {F : Nat → Nat} (h : FaveAt m st F) (u : Unchanged W m m')
    (hb : st + 1 < m.size) (hw : ∀ i, i < 24 → ¬ W (st + 1) i) : FaveAt m' st F := by
  intro t ht
  rw [u.read hb fun i _ _ => hw i (by omega)]
  exact h t ht

theorem CostAt.frame {st n : Nat} {C : Nat → Nat} (h : CostAt m st n C) (u : Unchanged W m m')
    (hb : st < m.size) (hn : n ≤ 6) (hw : ∀ i, i < 12 → ¬ W st i) : CostAt m' st n C := by
  intro t ht
  rw [u.read hb fun i _ _ => hw i (by omega)]
  exact h t ht

end

/-! ## The stack objects of a cut -/

theorem AtCut.cost_obj {E : Env} {c : Call} {st : Nat} {m : Mem} (h : AtCut E c st m) :
    Obj8 m st 12 := by
  obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.cost
  exact ⟨o, ho, hl, hw, by omega⟩

theorem AtCut.fave_obj {E : Env} {c : Call} {st : Nat} {m : Mem} (h : AtCut E c st m) :
    Obj8 m (st + 1) 24 := by
  obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.fave
  exact ⟨o, ho, hl, hw, by omega⟩

theorem alpha_bounds {m : Mem} {c : Call} (h : Inputs m c) : 2 ≤ c.alpha ∧ c.alpha ≤ 258 := by
  have := h.nInUse_le
  unfold Call.alpha
  omega

end Bzip2.Bridge.Fn.sendMTFValues
