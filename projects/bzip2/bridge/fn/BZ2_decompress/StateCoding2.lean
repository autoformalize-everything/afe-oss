import fn.BZ2_decompress.StateTables
import fn.BZ2_decompress.StateArm

/-!
# The arm `coding2`: the code lengths, the tables and the start of the symbols

`decompress.c:326-333`: one bit of a code length (`bb2411` to `bb2556`). With a `1` the label is
`coding3`. With a `0` the length is stored; then `coding2` again for the next symbol, `coding1`
for the next group, or, after the last group, `decompress.c:338-376` and the head of the first
`GET_MTF_VAL`, up to `mtf1`: the decoding tables of every group (`tables_run`, which calls
`BZ2_hbCreateDecodeTables`), the clearing of `unzftab` (`unz_run`), the move-to-front list
(`mtf_run`) and the first selector.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Decompress.Huffman (Tables createDecodeTables)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size enc32s
  enc32s_length enc32s_append tablesMem nPerm)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Coding2

/-! ## The blocks -/

def tabHead (L : Layout) (x : Locals) (k : Bits 32) : Label :=
  Label.g1 (.bb2569 k L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j)

def mmHead (L : Layout) (x : Locals) (k i mx mn : Bits 32) : Label :=
  Label.g1 (.bb2572 i mx mn L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k)

def mmLoad (L : Layout) (x : Locals) (k i mx mn : Bits 32) : Label :=
  Label.g1 (.bb2574 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k i mx mn)

def mmSetMax (L : Layout) (x : Locals) (k i mn : Bits 32) : Label :=
  Label.g1 (.bb2583 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k i mn)

def mmMin (L : Layout) (x : Locals) (k i mx mn : Bits 32) : Label :=
  Label.g1 (.bb2591 mx L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k i mn)

def mmSetMin (L : Layout) (x : Locals) (k i mx : Bits 32) : Label :=
  Label.g1 (.bb2600 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k i mx)

def mmNext (L : Layout) (x : Locals) (k i mx mn : Bits 32) : Label :=
  Label.g1 (.bb2609 mn L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k i mx)

def tabCall (L : Layout) (x : Locals) (k mx mn : Bits 32) : Label :=
  Label.g1 (.bb2611 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k mx mn)

def tabDone (L : Layout) (x : Locals) (k : Bits 32) : Label :=
  Label.g1 (.bb2633 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k)

def unzHead (L : Layout) (x : Locals) (k u eob nbm : Bits 32) : Label :=
  Label.g1 (.bb2640 u L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm)

def unzBody (L : Layout) (x : Locals) (k u eob nbm : Bits 32) : Label :=
  Label.g1 (.bb2642 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u)

def mtfHead (L : Layout) (x : Locals) (k u eob nbm ii kk : Bits 32) : Label :=
  Label.g1 (.bb2649 ii kk L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u)

def segHead (L : Layout) (x : Locals) (k u eob nbm ii jj kk : Bits 32) : Label :=
  Label.g1 (.bb2652 jj kk L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
    x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u ii)

def segBody (L : Layout) (x : Locals) (k u eob nbm ii jj kk : Bits 32) : Label :=
  Label.g1 (.bb2654 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u ii jj kk)

def segDone (L : Layout) (x : Locals) (k u eob nbm ii kk : Bits 32) : Label :=
  Label.g1 (.bb2664 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u ii kk)

def mtfDone (L : Layout) (x : Locals) (k u eob nbm : Bits 32) : Label :=
  Label.g1 (.bb2671 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u)

def selCheck (L : Layout) (x : Locals) (k u eob nbm : Bits 32) : Label :=
  Label.g1 (.bb2673 L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u)

def selLoad (L : Layout) (x : Locals) (k u eob nbm gno : Bits 32) : Label :=
  Label.g1 (.bb2677 L.dp x.nextSym x.es x.N x.zt x.zvec x.zj x.curr x.nSelectors x.nGroups
    x.alphaSize x.j k eob nbm u gno)

def symStart (L : Layout) (x : Locals) (k u eob nbm : Bits 32) (gPerm gBase gLimit : Ptr) (gMinlen gSel gpos gno : Bits 32) : Label :=
  Label.g1 (.bb2699 gPerm gBase gLimit gMinlen gSel gpos gno L.dp x.nextSym x.es x.N x.zt x.zvec
    x.zj x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u)

/-! ## Runs of blocks -/

/-- From `l` on `m` the run is at `l'` on `m'` after `c` blocks. -/
def Runs (E : Env) (c : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∀ fuel, (Step.run (step E) (fuel + c) l).run m = (Step.run (step E) fuel l').run m'

theorem Runs.one {E l m l' m'} (h : (step E l).run m = .ok (.jump l', m')) :
    Runs E 1 l m l' m' := fun fuel => by
  rw [run_step_succ, h]

theorem Runs.refl (E l m) : Runs E 0 l m l m := fun _ => rfl

theorem Runs.trans {E a b l m l' m' l'' m''} (h1 : Runs E a l m l' m') (h2 : Runs E b l' m' l'' m'') :
    Runs E (a + b) l m l'' m'' := fun fuel => by
  rw [show fuel + (a + b) = fuel + b + a by omega, h1, h2]

/-- A count or an index as the locals hold it. -/
abbrev n32 (n : Nat) : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 n)

/-- `n - 1`, the variable of a loop that counts down. -/
abbrev i32 (n : Nat) : Bits 32 := Bits.ofBitVec (BitVec.ofInt 32 ((n : Int) - 1))

theorem i32_succ (n : Nat) : i32 (n + 1) = n32 n := by
  unfold i32 n32
  rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega, BitVec.ofInt_natCast]

theorem sext_index (k : Nat) (h : k < 2 ^ 31) (m : Mem) :
    ((n32 k).signExtend 64).index.run m = .ok ((k : Int), m) := by
  rw [Bits.signExtend_ofBitVec, Bits.run_index,
    Fn.BZ2_hbCreateDecodeTables.toInt_signExtend_ofNat32 k h]

theorem add_one (k : Nat) (h : k < 2 ^ 30) (m : Mem) :
    (add true false (n32 k) (Bits.ofBitVec (1 : BitVec 32))).run m = .ok (n32 (k + 1), m) := by
  rw [run_add_nsw (by
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
    exact sadd_small k 1 h (by omega))]
  unfold n32
  rw [BitVec.ofNat_add]
  rfl

theorem add_neg_one (k : Nat) (h0 : 0 < k) (h : k < 2 ^ 30) (m : Mem) :
    (add true false (n32 k) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m =
      .ok (n32 (k - 1), m) := by
  have e : BitVec.ofNat 32 k + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, BitVec.ofNat_add,
      show BitVec.ofInt 32 (-1) = -(BitVec.ofNat 32 1) by decide, BitVec.add_neg_eq_sub,
      BitVec.add_sub_cancel]
  rw [run_add_nsw (by
    intro c
    have h1 : (BitVec.ofNat 32 k).toInt = k :=
      Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 k (by omega)
    have h2 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
    simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_true, decide_eq_true_eq] at c
    omega), e]

theorem slt_n32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (n32 a).slt (n32 b) = Bits.ofBool (decide (a < b)) := by
  rw [Bits.slt_ofBitVec, Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 a b ha hb]

theorem setWidth_byte (v : UInt8) :
    (Bits.ofBitVec v.toBitVec).setWidth 32 = n32 v.toNat := by
  rw [Bits.setWidth_ofBitVec]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := v.toNat_lt
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]

/-- The bytes of `len[k]`. -/
def LenAt (L : Layout) (m : Mem) (k : Nat) (row : Array UInt8) : Prop :=
  ∀ j < row.size, At m L.db (L.d + 43888 + 258 * k + j) [.val row[j]!.toBitVec]

/-- The load of `s->len[k][i]`. -/
structure LenLoad (L : Layout) (m : Mem) (k i : Nat) (v : UInt8) : Prop where
  g0 : (gep L.dp [43888]).run m = .ok (.mem L.db ((L.d : Int) + 43888), m)
  g1 : (gep (.mem L.db ((L.d : Int) + 43888)) [(k : Int) * 258]).run m =
    .ok (.mem L.db ((L.d : Int) + 43888 + (k : Int) * 258), m)
  g2 : (gep (.mem L.db ((L.d : Int) + 43888 + (k : Int) * 258)) [(i : Int)]).run m =
    .ok (.mem L.db ((L.d : Int) + 43888 + (k : Int) * 258 + i), m)
  l : (load 8 (.mem L.db ((L.d : Int) + 43888 + (k : Int) * 258 + i)) 1).run m =
    .ok (Bits.ofBitVec v.toBitVec, m)

theorem lenLoad {L : Layout} {m : Mem} {k i : Nat} {row : Array UInt8}
    (hD : Reg m L.db L.d 64144) (hk : k < 6) (hi : i < row.size) (hr : row.size ≤ 258)
    (h : LenAt L m k row) : LenLoad L m k i row[i]! :=
  { g0 := run_gep1 hD 43888 (by omega) (by omega) (by omega) (by omega)
    g1 := run_gep1 hD ((k : Int) * 258) (by omega) (by omega) (by omega) (by omega)
    g2 := run_gep1 hD (i : Int) (by omega) (by omega) (by omega) (by omega)
    l := run_load8 (k := L.d + 43888 + 258 * k + i) hD (by omega) (h i hi) }

/-! ## The least and the greatest length of a group -/

theorem minmax_step (E : Env) (L : Layout) (x : Locals) (m : Mem) (hD : Reg m L.db L.d 64144)
    (k alpha i mx mn : Nat) (row : Array UInt8) (hk : k < 6) (ha : alpha ≤ 258)
    (hsz : row.size = alpha) (hrow : LenAt L m k row) (hx : x.alphaSize = n32 alpha)
    (hi : i < alpha) (hmx : mx < 256) (hmn : mn < 256) :
    ∃ c ≤ 6, Runs E c (mmHead L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m
      (mmHead L x (n32 k) (n32 (i + 1)) (n32 (max mx row[i]!.toNat))
        (n32 (min mn row[i]!.toNat))) m := by
  have q := lenLoad (i := i) hD hk (by omega) (by omega) hrow
  obtain ⟨v, hv⟩ : ∃ v, v = row[i]! := ⟨_, rfl⟩
  rw [← hv] at q ⊢
  have hvn : v.toNat < 256 := v.toNat_lt
  have s1 : Runs E 1 (mmHead L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m
      (mmLoad L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m := by
    refine Runs.one ?_
    show (bb2572 E (n32 i) (n32 mx) (n32 mn) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k)).run m = _
    unfold bb2572
    rw [hx]
    simp only [run_bind, slt_n32 i alpha (by omega) (by omega), decide_eq_true hi,
      Bits.run_branch, ↓reduceIte, run_pure]
    (unfold mmLoad; rw [hx])
  have s2 : Runs E 1 (mmLoad L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m
      (if mx < v.toNat then mmSetMax L x (n32 k) (n32 i) (n32 mn)
        else mmMin L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m := by
    refine Runs.one ?_
    show (bb2574 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 i) (n32 mx) (n32 mn)).run m = _
    unfold bb2574
    simp only [run_bind, q.g0, sext_index k (by omega), q.g1, sext_index i (by omega), q.g2, q.l,
      setWidth_byte, slt_n32 mx v.toNat (by omega) (by omega), Bits.run_branch]
    by_cases c : mx < v.toNat
    · simp only [c, decide_true, ↓reduceIte, run_pure]; rfl
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]; rfl
  have s3 : ∃ c ≤ 2, Runs E c (mmLoad L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m
      (mmMin L x (n32 k) (n32 i) (n32 (max mx v.toNat)) (n32 mn)) m := by
    by_cases c : mx < v.toNat
    · rw [ite_eq_left c] at s2
      have t : Runs E 1 (mmSetMax L x (n32 k) (n32 i) (n32 mn)) m
          (mmMin L x (n32 k) (n32 i) (n32 v.toNat) (n32 mn)) m := by
        refine Runs.one ?_
        show (bb2583 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 i) (n32 mn)).run m = _
        unfold bb2583
        simp only [run_bind, q.g0, sext_index k (by omega), q.g1, sext_index i (by omega), q.g2,
          q.l, setWidth_byte, run_pure]
        rfl
      rw [show max mx v.toNat = v.toNat by omega]
      exact ⟨2, by omega, s2.trans t⟩
    · rw [ite_eq_right c] at s2
      rw [show max mx v.toNat = mx by omega]
      exact ⟨1, by omega, s2⟩
  have s4 : Runs E 1 (mmMin L x (n32 k) (n32 i) (n32 (max mx v.toNat)) (n32 mn)) m
      (if v.toNat < mn then mmSetMin L x (n32 k) (n32 i) (n32 (max mx v.toNat))
        else mmNext L x (n32 k) (n32 i) (n32 (max mx v.toNat)) (n32 mn)) m := by
    refine Runs.one ?_
    obtain ⟨M, hM⟩ : ∃ M, M = max mx v.toNat := ⟨_, rfl⟩
    rw [← hM]
    show (bb2591 E (n32 M) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
            x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 i) (n32 mn)).run m = _
    unfold bb2591
    simp only [run_bind, q.g0, sext_index k (by omega), q.g1, sext_index i (by omega), q.g2, q.l,
      setWidth_byte, slt_n32 v.toNat mn (by omega) (by omega), Bits.run_branch]
    by_cases c : v.toNat < mn
    · simp only [c, decide_true, ↓reduceIte, run_pure]; rfl
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]; rfl
  have s5 : ∃ c ≤ 2, Runs E c (mmMin L x (n32 k) (n32 i) (n32 (max mx v.toNat)) (n32 mn)) m
      (mmNext L x (n32 k) (n32 i) (n32 (max mx v.toNat)) (n32 (min mn v.toNat))) m := by
    obtain ⟨M, hM⟩ : ∃ M, M = max mx v.toNat := ⟨_, rfl⟩
    rw [← hM] at s4 ⊢
    by_cases c : v.toNat < mn
    · rw [ite_eq_left c] at s4
      have t : Runs E 1 (mmSetMin L x (n32 k) (n32 i) (n32 M)) m
          (mmNext L x (n32 k) (n32 i) (n32 M) (n32 v.toNat)) m := by
        refine Runs.one ?_
        show (bb2600 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 i) (n32 M)).run m = _
        unfold bb2600
        simp only [run_bind, q.g0, sext_index k (by omega), q.g1, sext_index i (by omega), q.g2,
          q.l, setWidth_byte, run_pure]
        rfl
      rw [show min mn v.toNat = v.toNat by omega]
      exact ⟨2, by omega, s4.trans t⟩
    · rw [ite_eq_right c] at s4
      rw [show min mn v.toNat = mn by omega]
      exact ⟨1, by omega, s4⟩
  have s6 : ∀ a b, Runs E 1 (mmNext L x (n32 k) (n32 i) (n32 a) (n32 b)) m
      (mmHead L x (n32 k) (n32 (i + 1)) (n32 a) (n32 b)) m := by
    intro a b
    refine Runs.one ?_
    show (bb2609 E (n32 b) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
            x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 i) (n32 a)).run m = _
    unfold bb2609
    simp only [run_bind, add_one i (by omega), run_pure]
    rfl
  obtain ⟨c1, h1, r1⟩ := s3
  obtain ⟨c2, h2, r2⟩ := s5
  exact ⟨1 + c1 + c2 + 1, by omega, ((s1.trans r1).trans r2).trans (s6 _ _)⟩

theorem minmax_run (E : Env) (L : Layout) (x : Locals) (m : Mem) (hD : Reg m L.db L.d 64144)
    (k alpha : Nat) (row : Array UInt8) (hk : k < 6) (ha : alpha ≤ 258)
    (hsz : row.size = alpha) (hrow : LenAt L m k row) (hx : x.alphaSize = n32 alpha) :
    ∀ (n i mx mn : Nat), i + n = alpha → mx < 256 → mn < 256 → ∃ c ≤ 6 * n,
      Runs E c (mmHead L x (n32 k) (n32 i) (n32 mx) (n32 mn)) m
        (mmHead L x (n32 k) (n32 alpha)
          (n32 ((row.toList.drop i).foldl (fun a l => max a l.toNat) mx))
          (n32 ((row.toList.drop i).foldl (fun a l => min a l.toNat) mn))) m := by
  intro n
  induction n with
  | zero =>
    intro i mx mn hi _ _
    have e : row.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
    obtain rfl : i = alpha := by omega
    rw [e]
    exact ⟨0, by omega, Runs.refl _ _ _⟩
  | succ n ih =>
    intro i mx mn hi hmx hmn
    have hlt : i < row.size := by omega
    have e : row.toList.drop i = row[i]! :: row.toList.drop (i + 1) := by
      rw [getElem!_pos row i hlt, ← Array.getElem_toList (h := hlt)]
      exact List.drop_eq_getElem_cons _
    have hv : row[i]!.toNat < 256 := row[i]!.toNat_lt
    obtain ⟨c1, h1, r1⟩ := minmax_step E L x m hD k alpha i mx mn row hk ha hsz hrow hx
      (by omega) hmx hmn
    obtain ⟨c2, h2, r2⟩ := ih (i + 1) (max mx row[i]!.toNat) (min mn row[i]!.toNat) (by omega)
      (by omega) (by omega)
    refine ⟨c1 + c2, by omega, ?_⟩
    rw [e]
    exact r1.trans r2

/-! ## The tables of all groups -/

/-- The bytes of the tables of the groups from `k` on. -/
def TabW (L : Layout) (k : Nat) : Nat → Nat → Prop := fun b j =>
  Bytes L.db (L.d + 45436 + 1032 * k) (6192 - 1032 * k) b j ∨
    Bytes L.db (L.d + 51628 + 1032 * k) (6192 - 1032 * k) b j ∨
    Bytes L.db (L.d + 57820 + 1032 * k) (6192 - 1032 * k) b j ∨
    Bytes L.db (L.d + 64012 + 4 * k) (24 - 4 * k) b j

theorem at_mid {m : Mem} {b o : Nat} {a c d : List Byte} (h : At m b o (a ++ c ++ d)) :
    At m b (o + a.length) c := by
  obtain ⟨obj, hb, hs, he⟩ := h
  simp only [List.length_append] at hs he
  refine ⟨obj, hb, by omega, fun k hk => ?_⟩
  rw [Nat.add_assoc, he (a.length + k) (by omega), List.getElem?_append_left
    (by simp only [List.length_append]; omega), List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

/-- One entry of an array of `Int32`s. -/
theorem at_enc32s {m : Mem} {b o : Nat} {vs : List (BitVec 32)} (h : At m b o (enc32s vs))
    (z : Nat) (hz : z < vs.length) : At m b (o + 4 * z) (encode 32 vs[z]) := by
  have e : vs = vs.take z ++ [vs[z]] ++ vs.drop (z + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have e1 : ∀ v : BitVec 32, enc32s [v] = encode 32 v := fun v => by
    simp [Fn.BZ2_hbCreateDecodeTables.enc32s]
  rw [e, enc32s_append, enc32s_append] at h
  have := at_mid h
  rw [enc32s_length, e1, List.length_take, Nat.min_eq_left (by omega)] at this
  exact this

/-- The tables `BZ2_hbCreateDecodeTables` makes of a group's lengths. -/
def tableOf (row : Array UInt8) : Tables := createDecodeTables row (minLenOf row) (maxLenOf row)

theorem tableMem_frame {L : Layout} {m m' : Mem} {t alpha : Nat} {tb : Tables} {W}
    (h : TableMem L m t tb alpha) (F : Frame W m m') (ht : t < 6) (ha : alpha ≤ 258)
    (hW : ∀ j, W L.db j → ¬ (L.d + 45436 + 1032 * t ≤ j ∧ j < L.d + 45436 + 1032 * t + 92) ∧
      ¬ (L.d + 51628 + 1032 * t ≤ j ∧ j < L.d + 51628 + 1032 * t + 92) ∧
      ¬ (L.d + 57820 + 1032 * t ≤ j ∧ j < L.d + 57820 + 1032 * t + 1032) ∧
      ¬ (L.d + 64012 + 4 * t ≤ j ∧ j < L.d + 64012 + 4 * t + 4)) :
    TableMem L m' t tb alpha := by
  refine ⟨fun z hz => F.at_ (h.limit z hz) fun j j1 j2 c => ?_,
    fun z hz => F.at_ (h.base z hz) fun j j1 j2 c => ?_,
    fun k hk => F.at_ (h.perm k hk) fun j j1 j2 c => ?_,
    F.at_ h.minLen fun j j1 j2 c => ?_⟩ <;>
  · rw [enc32_length] at j2
    have := hW j c
    omega

theorem tables_step (E : Env) (callees : Callees E) (L : Layout) (x : Locals) (m : Mem)
    (hD : Reg m L.db L.d 64144) (hal : L.d % 8 = 0) (hroom : StackRoom E m 0)
    (k G alpha : Nat) (row : Array UInt8) (hk : k < G) (hG : G ≤ 6) (h0 : 1 ≤ alpha)
    (ha : alpha ≤ 258) (hsz : row.size = alpha)
    (hl : ∀ j < row.size, 1 ≤ row[j]!.toNat ∧ row[j]!.toNat ≤ 20)
    (hrow : LenAt L m k row) (hx : x.alphaSize = n32 alpha) (hg : x.nGroups = n32 G) :
    ∃ c ≤ 6 * alpha + 4, ∃ m', Frame (TabW L k) m m' ∧
      (∀ t, t = k → TableMem L m' t (tableOf row) alpha) ∧
      (∀ t < k, ∀ tb, TableMem L m t tb alpha → TableMem L m' t tb alpha) ∧
      Runs E c (tabHead L x (n32 k)) m (tabHead L x (n32 (k + 1))) m' := by
  have R := lenRange row (by omega) hl
  have r1 := R.min_pos
  have r2 := R.min_le_max
  have r3 := R.max_le
  have emin : (row.toList.drop 0).foldl (fun a l => min a l.toNat) 32 = minLenOf row := by
    rw [List.drop_zero, minLenOf, Array.foldl_toList]
  have emax : (row.toList.drop 0).foldl (fun a l => max a l.toNat) 0 = maxLenOf row := by
    rw [List.drop_zero, maxLenOf, Array.foldl_toList]
  have s1 : Runs E 1 (tabHead L x (n32 k)) m (mmHead L x (n32 k) (n32 0) (n32 0) (n32 32)) m := by
    refine Runs.one ?_
    show (bb2569 E (n32 k) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
            x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j).run m = _
    unfold bb2569
    rw [hg]
    simp only [run_bind, slt_n32 k G (by omega) (by omega), decide_eq_true hk, Bits.run_branch,
      ↓reduceIte, run_pure]
    (unfold mmHead; rw [hg]; rfl)
  obtain ⟨c, hc, r⟩ := minmax_run E L x m hD k alpha row (by omega) ha hsz hrow hx alpha 0 0 32
    (by omega) (by omega) (by omega)
  rw [emin, emax] at r
  obtain ⟨mn, hmn⟩ : ∃ z, z = minLenOf row := ⟨_, rfl⟩
  obtain ⟨mx, hmx⟩ : ∃ z, z = maxLenOf row := ⟨_, rfl⟩
  rw [← hmn, ← hmx] at r
  rw [← hmn] at r1 r2
  rw [← hmx] at r2 r3
  have s2 : Runs E 1 (mmHead L x (n32 k) (n32 alpha) (n32 mx) (n32 mn)) m
      (tabCall L x (n32 k) (n32 mx) (n32 mn)) m := by
    refine Runs.one ?_
    show (bb2572 E (n32 alpha) (n32 mx) (n32 mn) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k)).run m = _
    unfold bb2572
    rw [hx]
    simp only [run_bind, slt_n32 alpha alpha (by omega) (by omega),
      decide_eq_false (Nat.lt_irrefl alpha), Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    (unfold tabCall; rw [hx])
  -- the call
  have hperm : nPerm row mn mx = alpha := by
    rw [nPerm, ← hsz]
    refine (List.countP_eq_length.mpr fun j hj => ?_).trans List.length_range
    have hj' := List.mem_range.mp hj
    have lo := R.lo j hj'
    have hi := R.hi j hj'
    rw [← hmn] at lo
    rw [← hmx] at hi
    exact decide_eq_true ⟨lo, hi⟩
  have hD' := hD
  obtain ⟨obj, hobj, hlive, hw, hosz⟩ := hD'
  have pre : Fn.BZ2_hbCreateDecodeTables.Pre m row mn mx L.db (L.d + 45436 + 1032 * k)
      L.db (L.d + 51628 + 1032 * k) L.db (L.d + 57820 + 1032 * k) L.db (L.d + 43888 + 258 * k) := by
    refine
      { regions :=
          { limit := ⟨obj, hobj, hlive, hw, by omega, by omega⟩,
            base := ⟨obj, hobj, hlive, hw, by omega, by omega⟩,
            perm := ⟨obj, hobj, hlive, hw, by omega, by rw [hperm]; omega⟩,
            length := ⟨obj, hobj, hlive, fun j hj => ?_⟩,
            limit_base := Or.inr (Or.inl (by omega)),
            length_limit := Or.inr (Or.inl (by omega)),
            length_base := Or.inr (Or.inl (by omega)),
            length_perm := Or.inr (Or.inl (by omega)) },
        alphaSize := by omega, maxLen := by omega, minLen := by omega,
        lengths := fun j hj => by have := (hl j hj).2; omega }
    obtain ⟨o', ho', _, he⟩ := hrow j hj
    rw [hobj, Option.some.injEq] at ho'
    subst ho'
    exact he 0 (by simp)
  obtain ⟨rv, m1, call, hpost⟩ := callees.hbCreate
    (Fn.BZ2_hbCreateDecodeTables.callArgs L.db (L.d + 45436 + 1032 * k) L.db
      (L.d + 51628 + 1032 * k) L.db (L.d + 57820 + 1032 * k) L.db (L.d + 43888 + 258 * k)
      mn mx row.size) m hroom
    ⟨row, mn, mx, _, _, _, _, _, _, _, _, rfl, pre⟩
  obtain ⟨rfl, hm1⟩ := hpost
  have hm1' := hm1 row mn mx _ _ _ _ _ _ _ _ rfl pre
  clear hm1
  rw [hperm] at hm1'
  have htb : createDecodeTables row mn mx = tableOf row := by rw [tableOf, ← hmn, ← hmx]
  rw [htb] at hm1'
  have tok := tableOk_create row (by omega) (by omega) hl
  change TableOk (tableOf row) row.size at tok
  obtain ⟨T, hT⟩ : ∃ T, T = tableOf row := ⟨_, rfl⟩
  rw [← hT] at hm1' tok ⊢
  have htmin : T.minLen = mn := by rw [hT, hmn]; rfl
  unfold tablesMem at hm1'
  obtain ⟨P, hP⟩ : ∃ P, P = (T.perm.toList.take alpha).map (BitVec.ofNat 32) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = T.base.toList.map (BitVec.ofInt 32) := ⟨_, rfl⟩
  obtain ⟨Lm, hL⟩ : ∃ Lm, Lm = T.limit.toList.map (BitVec.ofInt 32) := ⟨_, rfl⟩
  rw [← hP, ← hB, ← hL] at hm1'
  have lP : P.length = alpha := by
    rw [hP, List.length_map, List.length_take, Array.length_toList, tok.perm_size]; omega
  have lB : B.length = 23 := by rw [hB, List.length_map, Array.length_toList, tok.base_size]
  have lL : Lm.length = 23 := by rw [hL, List.length_map, Array.length_toList, tok.limit_size]
  set m2 := putBytes m1 L.db (L.d + 64012 + 4 * k) (encode 32 (BitVec.ofNat 32 mn)) with hm2
  have hD1 : Reg m1 L.db L.d 64144 := by rw [hm1']; exact ((hD.put).put).put
  have s3 : Runs E 1 (tabCall L x (n32 k) (n32 mx) (n32 mn)) m (tabHead L x (n32 (k + 1))) m2 := by
    refine Runs.one ?_
    have g0 : (gep L.dp [45436]).run m = .ok (.mem L.db ((L.d : Int) + 45436), m) :=
      run_gep1 hD 45436 (by omega) (by omega) (by omega) (by omega)
    have g1 : (gep (.mem L.db ((L.d : Int) + 45436)) [(k : Int) * 1032]).run m =
        .ok (.mem L.db ((L.d + 45436 + 1032 * k : Nat) : Int), m) := by
      rw [show ((L.d + 45436 + 1032 * k : Nat) : Int) = (L.d : Int) + 45436 + (k : Int) * 1032 by
        omega]
      exact run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
    have g2 : (gep L.dp [51628]).run m = .ok (.mem L.db ((L.d : Int) + 51628), m) :=
      run_gep1 hD 51628 (by omega) (by omega) (by omega) (by omega)
    have g3 : (gep (.mem L.db ((L.d : Int) + 51628)) [(k : Int) * 1032]).run m =
        .ok (.mem L.db ((L.d + 51628 + 1032 * k : Nat) : Int), m) := by
      rw [show ((L.d + 51628 + 1032 * k : Nat) : Int) = (L.d : Int) + 51628 + (k : Int) * 1032 by
        omega]
      exact run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
    have g4 : (gep L.dp [57820]).run m = .ok (.mem L.db ((L.d : Int) + 57820), m) :=
      run_gep1 hD 57820 (by omega) (by omega) (by omega) (by omega)
    have g5 : (gep (.mem L.db ((L.d : Int) + 57820)) [(k : Int) * 1032]).run m =
        .ok (.mem L.db ((L.d + 57820 + 1032 * k : Nat) : Int), m) := by
      rw [show ((L.d + 57820 + 1032 * k : Nat) : Int) = (L.d : Int) + 57820 + (k : Int) * 1032 by
        omega]
      exact run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
    have g6 : (gep L.dp [43888]).run m = .ok (.mem L.db ((L.d : Int) + 43888), m) :=
      run_gep1 hD 43888 (by omega) (by omega) (by omega) (by omega)
    have g7 : (gep (.mem L.db ((L.d : Int) + 43888)) [(k : Int) * 258]).run m =
        .ok (.mem L.db ((L.d + 43888 + 258 * k : Nat) : Int), m) := by
      rw [show ((L.d + 43888 + 258 * k : Nat) : Int) = (L.d : Int) + 43888 + (k : Int) * 258 by
        omega]
      exact run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
    have z : ∀ o : Nat, o ≤ 64144 → ∀ mm, Reg mm L.db L.d 64144 →
        (gep (.mem L.db ((L.d + o : Nat) : Int)) []).run mm =
          .ok (.mem L.db ((L.d + o : Nat) : Int), mm) := fun o ho mm h =>
      run_gep0 h (by omega) (by omega)
    have z1 := z (45436 + 1032 * k) (by omega) m hD
    have z2 := z (51628 + 1032 * k) (by omega) m hD
    have z3 := z (57820 + 1032 * k) (by omega) m hD
    have z4 := z (43888 + 258 * k) (by omega) m hD
    simp only [← Nat.add_assoc] at z1 z2 z3 z4
    have call' : (E.call "BZ2_hbCreateDecodeTables"
        [.ptr (.mem L.db ((L.d + 45436 + 1032 * k : Nat) : Int)),
          .ptr (.mem L.db ((L.d + 51628 + 1032 * k : Nat) : Int)),
          .ptr (.mem L.db ((L.d + 57820 + 1032 * k : Nat) : Int)),
          .ptr (.mem L.db ((L.d + 43888 + 258 * k : Nat) : Int)),
          .int 32 (n32 mn), .int 32 (n32 mx), .int 32 (n32 alpha)]).run m = .ok (.void, m1) := by
      rw [← hsz]
      exact call
    have g8 : (gep L.dp [64012]).run m1 = .ok (.mem L.db ((L.d : Int) + 64012), m1) :=
      run_gep1 hD1 64012 (by omega) (by omega) (by omega) (by omega)
    have g9 : (gep (.mem L.db ((L.d : Int) + 64012)) [(k : Int) * 4]).run m1 =
        .ok (.mem L.db ((L.d : Int) + 64012 + (k : Int) * 4), m1) :=
      run_gep1 hD1 _ (by omega) (by omega) (by omega) (by omega)
    have st : (store (n32 mn) (.mem L.db ((L.d : Int) + 64012 + (k : Int) * 4)) 4).run m1 =
        .ok ((), m2) :=
      run_store32 (z := (L.d : Int) + 64012 + (k : Int) * 4) (k := L.d + 64012 + 4 * k) (a := 4)
        hD1 (by omega) (by omega) (by omega) (by omega)
    show (bb2611 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j (n32 k) (n32 mx) (n32 mn)).run m = _
    unfold bb2611
    rw [hx]
    simp only [run_bind, g0, sext_index k (by omega), g1, z1, g2, g3, z2, g4, g5, z3, g6, g7, z4,
      call', g8, g9, st, add_one k (by omega), run_pure]
    (unfold tabHead; rw [hx]; rfl)
  have F : Frame (TabW L k) m m2 := by
    rw [hm2, hm1']
    refine ((((Frame.refl _ _).put ?_).put ?_).put ?_).put ?_
    · intro j j1 j2
      rw [enc32s_length, lP] at j2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    · intro j j1 j2
      rw [enc32s_length, lB] at j2
      exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    · intro j j1 j2
      rw [enc32s_length, lL] at j2
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · intro j j1 j2
      rw [enc32_length] at j2
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
  refine ⟨1 + c + 1 + 1, by omega, m2, F, ?_, ?_, ((s1.trans r).trans s2).trans s3⟩
  · intro t ht
    subst ht
    have aP : At m2 L.db (L.d + 57820 + 1032 * t) (enc32s P) := by
      rw [hm2, hm1']
      refine (((at_put (hD.sub (o' := L.d + 57820 + 1032 * t) (n' := 4 * alpha) (by omega)
        (by omega)) (by rw [enc32s_length, lP])).put ?_).put ?_).put ?_
      all_goals
        simp only [Disj, enc32s_length, enc32_length, lP, lB, lL]
        omega
    have aB : At m2 L.db (L.d + 51628 + 1032 * t) (enc32s B) := by
      rw [hm2, hm1']
      refine ((at_put ((hD.put).sub (o' := L.d + 51628 + 1032 * t) (n' := 92) (by omega)
        (by omega)) (by rw [enc32s_length, lB])).put ?_).put ?_
      all_goals
        simp only [Disj, enc32s_length, enc32_length, lB, lL]
        omega
    have aL : At m2 L.db (L.d + 45436 + 1032 * t) (enc32s Lm) := by
      rw [hm2, hm1']
      refine (at_put (((hD.put).put).sub (o' := L.d + 45436 + 1032 * t) (n' := 92) (by omega)
        (by omega)) (by rw [enc32s_length, lL])).put ?_
      simp only [Disj, enc32s_length, enc32_length, lL]
      omega
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun j hj => ?_, ?_⟩
    · have := at_enc32s aL z (by omega)
      have e : Lm[z]'(by omega) = BitVec.ofInt 32 T.limit[z]! := by
        rw [getElem!_pos T.limit z (by rw [tok.limit_size]; exact hz)]
        simp only [hL, List.getElem_map, Array.getElem_toList]
      rw [e] at this
      exact this
    · have := at_enc32s aB z (by omega)
      have e : B[z]'(by omega) = BitVec.ofInt 32 T.base[z]! := by
        rw [getElem!_pos T.base z (by rw [tok.base_size]; exact hz)]
        simp only [hB, List.getElem_map, Array.getElem_toList]
      rw [e] at this
      exact this
    · have := at_enc32s aP j (by omega)
      have e : P[j]'(by omega) = BitVec.ofNat 32 T.perm[j]! := by
        rw [getElem!_pos T.perm j (by rw [tok.perm_size]; omega)]
        simp only [hP, List.getElem_map, List.getElem_take, Array.getElem_toList]
      rw [e] at this
      exact this
    · rw [htmin]
      exact at_put (hD1.sub (o' := L.d + 64012 + 4 * t) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length])
  · intro t ht tb h
    refine tableMem_frame h F (by omega) ha fun j hj => ?_
    unfold TabW Bytes at hj
    omega

/-- **The loop that makes the tables** (`decompress.c:338-353`), from group `k`. -/
theorem tables_run (E : Env) (callees : Callees E) (L : Layout) (x : Locals)
    (G alpha : Nat) (rows : Nat → Array UInt8) (hG : G ≤ 6) (h0 : 1 ≤ alpha) (ha : alpha ≤ 258)
    (hsz : ∀ t < G, (rows t).size = alpha)
    (hl : ∀ t < G, ∀ j < (rows t).size, 1 ≤ (rows t)[j]!.toNat ∧ (rows t)[j]!.toNat ≤ 20)
    (hx : x.alphaSize = n32 alpha) (hg : x.nGroups = n32 G) (hal : L.d % 8 = 0) :
    ∀ (n k : Nat) (m : Mem), k + n = G → Reg m L.db L.d 64144 → StackRoom E m 0 →
      (∀ t < G, LenAt L m t (rows t)) →
      ∃ c ≤ n * (6 * alpha + 4), ∃ m', Frame (TabW L k) m m' ∧
        (∀ t, k ≤ t → t < G → TableMem L m' t (tableOf (rows t)) alpha) ∧
        (∀ t < k, ∀ tb, TableMem L m t tb alpha → TableMem L m' t tb alpha) ∧
        Runs E c (tabHead L x (n32 k)) m (tabHead L x (n32 G)) m' := by
  intro n
  induction n with
  | zero =>
    intro k m hk _ _ _
    obtain rfl : k = G := by omega
    exact ⟨0, by omega, m, Frame.refl _ _, fun t t1 t2 => by omega, fun _ _ _ h => h,
      Runs.refl _ _ _⟩
  | succ n ih =>
    intro k m hk hD hroom hrows
    obtain ⟨c1, h1, m1, F1, tk, tother, r1⟩ := tables_step E callees L x m hD hal hroom k G alpha
      (rows k) (by omega) hG h0 ha (hsz k (by omega)) (hl k (by omega)) (hrows k (by omega)) hx hg
    have hrows1 : ∀ t < G, LenAt L m1 t (rows t) := by
      intro t ht j hj
      refine F1.at_ (hrows t ht j hj) fun i i1 i2 c => ?_
      have := hsz t ht
      simp only [List.length_singleton] at i2
      unfold TabW Bytes at c
      omega
    obtain ⟨c2, h2, m2, F2, tk2, tother2, r2⟩ := ih (k + 1) m1 (by omega) (F1.reg hD)
      (F1.stackRoom hroom) hrows1
    have F12 : Frame (TabW L k) m m2 := F1.trans (F2.mono fun b j c => by
      unfold TabW Bytes at c ⊢
      omega)
    refine ⟨c1 + c2, ?_, m2, F12, fun t t1 t2 => ?_, fun t t1 tb h => ?_, r1.trans r2⟩
    · rw [Nat.succ_mul]; omega
    · by_cases e : t = k
      · subst e
        exact tother2 t (by omega) _ (tk t rfl)
      · exact tk2 t (by omega) t2
    · exact tother2 t (by omega) _ (tother t t1 tb h)

/-! ## `unzftab` -/

/-- **The loop that clears `unzftab`** (`decompress.c:362`), from `u`. -/
theorem unz_run (E : Env) (L : Layout) (x : Locals) (k eob nbm : Bits 32) (hal : L.d % 8 = 0) :
    ∀ (n u : Nat) (m : Mem), u + n = 256 → Reg m L.db L.d 64144 →
    ∃ m', Frame (Bytes L.db (L.d + 68 + 4 * u) (4 * n)) m m' ∧
      (∀ j, u ≤ j → j < 256 → At m' L.db (L.d + 68 + 4 * j) (encode 32 0)) ∧
      Runs E (2 * n + 1) (unzHead L x k (n32 u) eob nbm) m
        (mtfHead L x k (n32 256) eob nbm (i32 16) (n32 4095)) m' := by
  intro n
  induction n with
  | zero =>
    intro u m hu _
    obtain rfl : u = 256 := by omega
    refine ⟨m, Frame.refl _ _, fun j h1 h2 => by omega, Runs.one ?_⟩
    rfl
  | succ n ih =>
    intro u m hu hD
    have s1 : Runs E 1 (unzHead L x k (n32 u) eob nbm) m (unzBody L x k (n32 u) eob nbm) m := by
      refine Runs.one ?_
      have c : BitVec.sle (BitVec.ofNat 32 u) 255 = true := by
        rw [show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
          Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 u 255 (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb2640 E (n32 u) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
            x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm).run m = _
      unfold bb2640
      simp only [run_bind, Bits.sle_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure]
      rfl
    set m1 := putBytes m L.db (L.d + 68 + 4 * u) (encode 32 (0 : BitVec 32)) with hm1
    have s2 : Runs E 1 (unzBody L x k (n32 u) eob nbm) m (unzHead L x k (n32 (u + 1)) eob nbm)
        m1 := by
      refine Runs.one ?_
      have g0 : (gep L.dp [68]).run m = .ok (.mem L.db ((L.d : Int) + 68), m) :=
        run_gep1 hD 68 (by omega) (by omega) (by omega) (by omega)
      have g1 : (gep (.mem L.db ((L.d : Int) + 68)) [(u : Int) * 4]).run m =
          .ok (.mem L.db ((L.d : Int) + 68 + (u : Int) * 4), m) :=
        run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
      have st : (store (Bits.ofBitVec (0 : BitVec 32))
          (.mem L.db ((L.d : Int) + 68 + (u : Int) * 4)) 4).run m = .ok ((), m1) :=
        run_store32 (z := (L.d : Int) + 68 + (u : Int) * 4) (k := L.d + 68 + 4 * u) (a := 4)
          hD (by omega) (by omega) (by omega) (by omega)
      show (bb2642 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm (n32 u)).run m = _
      unfold bb2642
      simp only [run_bind, g0, sext_index u (by omega), g1, st, add_one u (by omega), run_pure]
      rfl
    obtain ⟨m', F, hz, r⟩ := ih (u + 1) m1 (by omega) (hm1 ▸ hD.put)
    have F1 : Frame (Bytes L.db (L.d + 68 + 4 * u) (4 * (n + 1))) m m1 :=
      (Frame.refl _ _).put fun j j1 j2 => by
        rw [enc32_length] at j2
        exact ⟨rfl, by omega, by omega⟩
    refine ⟨m', F1.trans (F.mono fun b j ⟨c1, c2, c3⟩ => ⟨c1, by omega, by omega⟩),
      fun j j1 j2 => ?_, ?_⟩
    · by_cases e : j = u
      · subst e
        have a : At m1 L.db (L.d + 68 + 4 * j) (encode 32 0) :=
          at_put (hD.sub (o' := L.d + 68 + 4 * j) (n' := 4) (by omega) (by omega))
            (by rw [enc32_length])
        refine F.at_ a fun i i1 i2 c => ?_
        obtain ⟨_, c2, _⟩ := c
        rw [enc32_length] at i2
        omega
      · exact hz j (by omega) j2
    · rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
      exact (s1.trans s2).trans r

/-! ## The move-to-front list -/

/-- One segment of `mtfa`, from the top: `jj = n - 1`, with its first entry at `B`. -/
theorem seg_run (E : Env) (L : Layout) (x : Locals) (k u eob nbm : Bits 32) (ii B : Nat)
    (hii : ii < 16) (hB : B = 3840 + 16 * ii) :
    ∀ (n : Nat) (m : Mem), n ≤ 16 → Reg m L.db L.d 64144 →
    ∃ m', Frame (Bytes L.db (L.d + 3724 + B) n) m m' ∧
      (∀ j < n, At m' L.db (L.d + 3724 + B + j) [.val (BitVec.ofNat 8 (16 * ii + j))]) ∧
      Runs E (2 * n + 1) (segHead L x k u eob nbm (n32 ii) (i32 n) (n32 (B + n - 1))) m
        (segDone L x k u eob nbm (n32 ii) (n32 (B - 1))) m' := by
  intro n
  induction n with
  | zero =>
    intro m _ _
    refine ⟨m, Frame.refl _ _, fun j h => by omega, Runs.one ?_⟩
    rfl
  | succ n ih =>
    intro m hn hD
    rw [i32_succ, show B + (n + 1) - 1 = B + n by omega]
    have s1 : Runs E 1 (segHead L x k u eob nbm (n32 ii) (n32 n) (n32 (B + n))) m
        (segBody L x k u eob nbm (n32 ii) (n32 n) (n32 (B + n))) m := by
      refine Runs.one ?_
      have c : BitVec.sle 0 (BitVec.ofNat 32 n) = true := by
        rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
          Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 0 n (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb2652 E (n32 n) (n32 (B + n)) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob
            nbm u (n32 ii)).run m = _
      unfold bb2652
      simp only [run_bind, Bits.sle_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure]
      rfl
    set m1 := putBytes m L.db (L.d + 3724 + B + n) [.val (BitVec.ofNat 8 (16 * ii + n))] with hm1
    have s2 : Runs E 1 (segBody L x k u eob nbm (n32 ii) (n32 n) (n32 (B + n))) m
        (segHead L x k u eob nbm (n32 ii) (i32 n) (n32 (B + n - 1))) m1 := by
      refine Runs.one ?_
      have mu : (mul true false (n32 ii) (Bits.ofBitVec (16 : BitVec 32))).run m =
          .ok (n32 (ii * 16), m) := by
        rw [run_mul (by
          intro _ c
          have h1 : (BitVec.ofNat 32 ii).toInt = ii :=
            Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 ii (by omega)
          have h2 : (16 : BitVec 32).toInt = 16 := by decide
          simp only [BitVec.smulOverflow, h1, h2, Bool.or_eq_true, decide_eq_true_eq] at c
          omega) (by simp), show (16 : BitVec 32) = BitVec.ofNat 32 16 from rfl, ← BitVec.ofNat_mul]
      have ad : (add true false (n32 (ii * 16)) (n32 n)).run m = .ok (n32 (ii * 16 + n), m) := by
        rw [run_add_nsw (sadd_small (ii * 16) n (by omega) (by omega))]
        unfold n32
        rw [BitVec.ofNat_add (ii * 16)]
      have tr : (n32 (ii * 16 + n)).setWidth 8 =
          Bits.ofBitVec (BitVec.ofNat 8 (16 * ii + n)) := by
        rw [Bits.setWidth_ofBitVec, Nat.mul_comm ii]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      have g0 : (gep L.dp [3724]).run m = .ok (.mem L.db ((L.d : Int) + 3724), m) :=
        run_gep1 hD 3724 (by omega) (by omega) (by omega) (by omega)
      have g1 : (gep (.mem L.db ((L.d : Int) + 3724)) [((B + n : Nat) : Int)]).run m =
          .ok (.mem L.db ((L.d : Int) + 3724 + ((B + n : Nat) : Int)), m) :=
        run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
      have st : (store (Bits.ofBitVec (BitVec.ofNat 8 (16 * ii + n)))
          (.mem L.db ((L.d : Int) + 3724 + ((B + n : Nat) : Int))) 1).run m = .ok ((), m1) :=
        run_store8 (k := L.d + 3724 + B + n) hD (by omega) (by omega) (by omega)
      have d1 : (add true false (n32 (B + n)) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m1 =
          .ok (n32 (B + n - 1), m1) := add_neg_one _ (by omega) (by omega) _
      have d2 : (add true false (n32 n) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m1 =
          .ok (i32 n, m1) := by
        rw [run_add_nsw (by
          intro c
          have h1 : (BitVec.ofNat 32 n).toInt = n :=
            Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 n (by omega)
          have h2 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
          simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_true, decide_eq_true_eq] at c
          omega)]
        unfold i32
        rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast]
      show (bb2654 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u (n32 ii) (n32 n) (n32
            (B + n))).run m = _
      unfold bb2654
      simp only [run_bind, mu, ad, tr, g0, sext_index (B + n) (by omega), g1, st, d1, d2, run_pure]
      rfl
    obtain ⟨m', F, hz, r⟩ := ih m1 (by omega) (hm1 ▸ hD.put)
    have F1 : Frame (Bytes L.db (L.d + 3724 + B) (n + 1)) m m1 :=
      (Frame.refl _ _).put fun j j1 j2 => by
        simp only [List.length_singleton] at j2
        exact ⟨rfl, by omega, by omega⟩
    refine ⟨m', F1.trans (F.mono fun b j ⟨c1, c2, c3⟩ => ⟨c1, by omega, by omega⟩),
      fun j hj => ?_, ?_⟩
    · by_cases e : j = n
      · subst e
        have a : At m1 L.db (L.d + 3724 + B + j) [.val (BitVec.ofNat 8 (16 * ii + j))] :=
          at_put (hD.sub (o' := L.d + 3724 + B + j) (n' := 1) (by omega) (by omega)) (le_refl _)
        refine F.at_ a fun i i1 i2 c => ?_
        obtain ⟨_, c2, c3⟩ := c
        simp only [List.length_singleton] at i2
        omega
      · exact hz j (by omega)
    · rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
      exact (s1.trans s2).trans r

/-- The bytes of `mtfa`'s top 256 entries and of `mtfbase`, up to segment `n`. -/
def MtfW (L : Layout) (n : Nat) : Nat → Nat → Prop := fun b j =>
  Bytes L.db (L.d + 3724 + 3840) (16 * n) b j ∨ Bytes L.db (L.d + 7820) (4 * n) b j

/-- **The move-to-front list** (`decompress.c:365-376`): segments `n - 1` down to `0`. -/
theorem mtf_run (E : Env) (L : Layout) (x : Locals) (k u eob nbm : Bits 32) (hal : L.d % 8 = 0) :
    ∀ (n : Nat) (m : Mem), n ≤ 16 → Reg m L.db L.d 64144 →
    ∃ c ≤ 36 * n + 1, ∃ m', Frame (MtfW L n) m m' ∧
      (∀ i < n, At m' L.db (L.d + 7820 + 4 * i) (encode 32 (BitVec.ofNat 32 (3840 + 16 * i))) ∧
        ∀ j < 16, At m' L.db (L.d + 3724 + (3840 + 16 * i) + j)
          [.val (BitVec.ofNat 8 (16 * i + j))]) ∧
      Runs E c (mtfHead L x k u eob nbm (i32 n) (n32 (3839 + 16 * n))) m
        (mtfDone L x k u eob nbm) m' := by
  intro n
  induction n with
  | zero =>
    intro m _ _
    refine ⟨1, by omega, m, Frame.refl _ _, fun j h => by omega, Runs.one ?_⟩
    rfl
  | succ n ih =>
    intro m hn hD
    obtain ⟨B, hB⟩ : ∃ B, B = 3840 + 16 * n := ⟨_, rfl⟩
    rw [i32_succ, show 3839 + 16 * (n + 1) = B + 16 - 1 by omega]
    have s1 : Runs E 1 (mtfHead L x k u eob nbm (n32 n) (n32 (B + 16 - 1))) m
        (segHead L x k u eob nbm (n32 n) (i32 16) (n32 (B + 16 - 1))) m := by
      refine Runs.one ?_
      have c : BitVec.sle 0 (BitVec.ofNat 32 n) = true := by
        rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
          Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 0 n (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb2649 E (n32 n) (n32 (B + 16 - 1)) L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob
            nbm u).run m = _
      unfold bb2649
      simp only [run_bind, Bits.sle_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure]
      rfl
    obtain ⟨m1, F1, h1, r1⟩ := seg_run E L x k u eob nbm n B (by omega) hB 16 m (le_refl _) hD
    have hD1 := F1.reg hD
    set m2 := putBytes m1 L.db (L.d + 7820 + 4 * n) (encode 32 (BitVec.ofNat 32 B)) with hm2
    have s2 : Runs E 1 (segDone L x k u eob nbm (n32 n) (n32 (B - 1))) m1
        (mtfHead L x k u eob nbm (i32 n) (n32 (B - 1))) m2 := by
      refine Runs.one ?_
      have a1 : (add true false (n32 (B - 1)) (Bits.ofBitVec (1 : BitVec 32))).run m1 =
          .ok (n32 B, m1) := by
        rw [add_one _ (by omega), show B - 1 + 1 = B by omega]
      have g0 : (gep L.dp [7820]).run m1 = .ok (.mem L.db ((L.d : Int) + 7820), m1) :=
        run_gep1 hD1 7820 (by omega) (by omega) (by omega) (by omega)
      have g1 : (gep (.mem L.db ((L.d : Int) + 7820)) [(n : Int) * 4]).run m1 =
          .ok (.mem L.db ((L.d : Int) + 7820 + (n : Int) * 4), m1) :=
        run_gep1 hD1 _ (by omega) (by omega) (by omega) (by omega)
      have st : (store (n32 B) (.mem L.db ((L.d : Int) + 7820 + (n : Int) * 4)) 4).run m1 =
          .ok ((), m2) :=
        run_store32 (z := (L.d : Int) + 7820 + (n : Int) * 4) (k := L.d + 7820 + 4 * n) (a := 4)
          hD1 (by omega) (by omega) (by omega) (by omega)
      have d2 : (add true false (n32 n) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m2 =
          .ok (i32 n, m2) := by
        rw [run_add_nsw (by
          intro c
          have h1 : (BitVec.ofNat 32 n).toInt = n :=
            Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 n (by omega)
          have h2 : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
          simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_true, decide_eq_true_eq] at c
          omega)]
        unfold i32
        rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_natCast]
      show (bb2664 E L.dp x.nextSym x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
            x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize x.j k eob nbm u (n32 n) (n32 (B - 1))).run m1 = _
      unfold bb2664
      simp only [run_bind, a1, g0, sext_index n (by omega), g1, st, d2, run_pure]
      rfl
    have hD2 : Reg m2 L.db L.d 64144 := hm2 ▸ hD1.put
    obtain ⟨c, hc, m3, F3, h3, r3⟩ := ih m2 (by omega) hD2
    rw [show 3839 + 16 * n = B - 1 by omega] at r3
    have F12 : Frame (MtfW L (n + 1)) m m2 := by
      refine (F1.mono fun b j ⟨c1, c2, c3⟩ => Or.inl ⟨c1, by omega, by omega⟩).trans
        ((Frame.refl _ _).put fun j j1 j2 => Or.inr ⟨rfl, ?_, ?_⟩)
      · omega
      · rw [enc32_length] at j2; omega
    refine ⟨1 + (2 * 16 + 1) + 1 + c, by omega, m3, F12.trans (F3.mono fun b j h => by
      unfold MtfW Bytes at h ⊢; omega), fun i hi => ?_, ((s1.trans r1).trans s2).trans r3⟩
    by_cases e : i = n
    · subst e
      have keep : ∀ o bs, At m2 L.db o bs →
          (L.d + 3724 + 3840 + 16 * i ≤ o ∧ o + bs.length ≤ L.d + 7820) ∨
            (o = L.d + 7820 + 4 * i ∧ bs.length = 4) → At m3 L.db o bs := by
        intro o bs ha ho
        refine F3.at_ ha fun j j1 j2 c => ?_
        unfold MtfW Bytes at c
        omega
      refine ⟨keep _ _ (at_put (hD1.sub (o' := L.d + 7820 + 4 * i) (n' := 4) (by omega)
        (by omega)) (by rw [enc32_length]) |> fun a => by rw [hm2, ← hB]; exact a)
        (Or.inr ⟨rfl, enc32_length _⟩), fun j hj => ?_⟩
      rw [← hB]
      refine keep _ _ ?_ (Or.inl ⟨by omega, by simp only [List.length_singleton]; omega⟩)
      refine (h1 j hj).put (Or.inr (Or.inl ?_))
      simp only [List.length_singleton]
      omega
    · exact h3 i (by omega)

/-! ## The blocks after the bit -/

/-- The locals after the last block of the arm. -/
def symLocals (L : Layout) (x : Locals) (G used bs z ml : Nat) : Locals :=
  { x with
    t := n32 G, i := n32 256, EOB := n32 (used + 1), nblockMAX := n32 (100000 * bs),
    nblock := n32 0, groupNo := n32 0, groupPos := n32 49, gSel := n32 z, gMinlen := n32 ml,
    zn := n32 ml, gLimit := .mem L.db ((L.d + 45436 + 1032 * z : Nat) : Int),
    gBase := .mem L.db ((L.d + 51628 + 1032 * z : Nat) : Int),
    gPerm := .mem L.db ((L.d + 57820 + 1032 * z : Nat) : Int) }

/-- The length is stored (`decompress.c:333`). -/
theorem store_len (E : Env) (L : Layout) (x : Locals) (m : Mem) (hD : Reg m L.db L.d 64144)
    (t i curr : Nat) (ht : t < 6) (hi : i < 258) (hx : x.t = n32 t) (hxi : x.i = n32 i)
    (hc : x.curr = n32 curr) :
    Runs E 1 (Label.g1 (.bb2556 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)) m
      (Label.g1 (.bb2400 x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm))
      (putBytes m L.db (L.d + 43888 + 258 * t + i) [.val (BitVec.ofNat 8 curr)]) := by
  refine Runs.one ?_
  have g0 : (gep L.dp [43888]).run m = .ok (.mem L.db ((L.d : Int) + 43888), m) :=
    run_gep1 hD 43888 (by omega) (by omega) (by omega) (by omega)
  have g1 : (gep (.mem L.db ((L.d : Int) + 43888)) [(t : Int) * 258]).run m =
      .ok (.mem L.db ((L.d : Int) + 43888 + (t : Int) * 258), m) :=
    run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
  have g2 : (gep (.mem L.db ((L.d : Int) + 43888 + (t : Int) * 258)) [(i : Int)]).run m =
      .ok (.mem L.db ((L.d : Int) + 43888 + (t : Int) * 258 + i), m) :=
    run_gep1 hD _ (by omega) (by omega) (by omega) (by omega)
  have tr : (n32 curr).setWidth 8 = Bits.ofBitVec (BitVec.ofNat 8 curr) := by
    rw [Bits.setWidth_ofBitVec]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have st : (store (Bits.ofBitVec (BitVec.ofNat 8 curr))
      (.mem L.db ((L.d : Int) + 43888 + (t : Int) * 258 + i)) 1).run m =
      .ok ((), putBytes m L.db (L.d + 43888 + 258 * t + i) [.val (BitVec.ofNat 8 curr)]) :=
    run_store8 (k := L.d + 43888 + 258 * t + i) hD (by omega) (by omega) (by omega)
  show (bb2556 E L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
            x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
            x.alphaSize x.t x.j x.i).run m = _
  unfold bb2556
  rw [hx, hxi, hc]
  simp only [run_bind, tr, g0, sext_index t (by omega), g1, sext_index i (by omega), g2, st,
    add_one i (by omega), run_pure]
  rfl

/-! ## The Oracle's side -/

theorem run_codingCheck (a : PState) (h1 : 1 ≤ a.curr) (h2 : a.curr ≤ 20) :
    (Next.label <$> codingCheck : OM Next).run.run a = (.ok (.label .coding2), a) := by
  have c : (decide (a.curr < 1) || decide (a.curr > Bzip2.Oracle.Decompress.Huffman.longestCode))
      = false := by
    have : Bzip2.Oracle.Decompress.Huffman.longestCode = 20 := rfl
    rw [this, decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl
  have e : (Next.label <$> codingCheck : OM Next).run.run a =
      (Next.label <$> (if (decide (a.curr < 1) ||
          decide (a.curr > Bzip2.Oracle.Decompress.Huffman.longestCode)) then
        Machine.stop .dataError else pure Pc.coding2) : OM Next).run.run a := rfl
  rw [e, c]
  rfl

/-- The state after the last group's tables and the head of the first `GET_MTF_VAL`. -/
def started (b : PState) : PState :=
  { b with
    nblockMAX := 100000 * b.blockSize100k, groupsUsed := 1, groupPos := 49,
    unzftab := Array.replicate 256 0, mtf := ByteArray.mk ((Array.range 256).map Nat.toUInt8),
    tt := Array.emptyWithCapacity (100000 * b.blockSize100k), gSel := b.selector[0]!,
    zn := b.tables[b.selector[0]!]!.minLen }

theorem run_startSymbols (b : PState) (h : 1 ≤ b.nSelectors) :
    (Next.label <$> startSymbols : OM Next).run.run b = (.ok (.label .mtf1), started b) := by
  obtain ⟨n, hn⟩ : ∃ n, b.nSelectors = n + 1 := ⟨b.nSelectors - 1, by omega⟩
  have e : b = { b with nSelectors := n + 1 } := by rw [← hn]
  rw [e]
  rfl

/-- The state after a `0` bit, when the group's lengths are all read. -/
def grouped (u : PState) : PState :=
  { u with
    row := #[], i := u.i + 1, t := u.t + 1,
    tables := u.tables.push (tableOf (u.row.push u.curr.toUInt8)) }

/-- What `Parser.arm` does after the bit of `coding2`. -/
theorem after_bit (u : PState) (uc : UInt32) (h1 : 1 ≤ u.curr) (h2 : u.curr ≤ 20)
    (hn : 1 ≤ u.nSelectors) :
    (Next.label <$> (do
        if uc == 0 then
          modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
          if (← Machine.test fun m => m.i < m.usedBytes.size + 2) then codingCheck else groupDone
        else pure .coding3) : OM Next).run.run u =
      if uc == 0 then
        if u.i + 1 < u.usedBytes.size + 2 then
          (.ok (.label .coding2), { u with row := u.row.push u.curr.toUInt8, i := u.i + 1 })
        else if u.t + 1 < u.nGroups then (.ok (.label .coding1), grouped u)
        else (.ok (.label .mtf1), started (grouped u))
      else (.ok (.label .coding3), u) := by
  cases huc : uc == 0
  · rfl
  simp only [↓reduceIte]
  obtain ⟨a, ea⟩ : ∃ a : PState,
      a = { u with row := u.row.push u.curr.toUInt8, i := u.i + 1 } := ⟨_, rfl⟩
  rw [← ea]
  have step1 : (Next.label <$> (do
        modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
        if (← Machine.test fun m => m.i < m.usedBytes.size + 2) then codingCheck
        else groupDone) : OM Next).run.run u =
      (Next.label <$> (if decide (a.i < a.usedBytes.size + 2) then codingCheck
        else groupDone) : OM Next).run.run a := by
    rw [ea]
    rfl
  rw [step1, show u.i + 1 = a.i by rw [ea], show u.usedBytes = a.usedBytes by rw [ea]]
  by_cases c : a.i < a.usedBytes.size + 2
  · rw [ite_eq_left c, decide_eq_true c]
    exact run_codingCheck a (by rw [ea]; exact h1) (by rw [ea]; exact h2)
  rw [ite_eq_right c, decide_eq_false c]
  have eb : grouped u = { a with
      tables := a.tables.push (tableOf a.row), row := #[], t := a.t + 1 } := by
    rw [ea]
    rfl
  have step2 : (Next.label <$> (if false = true then codingCheck else groupDone) :
        OM Next).run.run a =
      (Next.label <$> (if decide ((grouped u).t < (grouped u).nGroups) then pure Pc.coding1
        else startSymbols) : OM Next).run.run (grouped u) := by
    rw [eb]
    rfl
  rw [step2, show u.t + 1 = (grouped u).t from rfl, show u.nGroups = (grouped u).nGroups from rfl]
  by_cases d : (grouped u).t < (grouped u).nGroups
  · rw [ite_eq_left d, decide_eq_true d]
    rfl
  · rw [ite_eq_right d, decide_eq_false d]
    exact run_startSymbols (grouped u) hn

/-! ## What the arm writes -/

/-- `unzftab`; `mtfa` and `mtfbase`; `len`, the tables and `minLens`. -/
def ArmW (L : Layout) : Nat → Nat → Prop := fun b j =>
  Bytes L.db (L.d + 68) 1024 b j ∨ Bytes L.db (L.d + 3724) 4160 b j ∨
    Bytes L.db (L.d + 43888) 20148 b j

theorem keep_arm {L : Layout} {m m' : Mem} (F : Frame (ArmW L) m m') {o : Nat} {bs : List Byte}
    (h : At m L.db o bs)
    (ho : o + bs.length ≤ L.d + 68 ∨ (L.d + 1092 ≤ o ∧ o + bs.length ≤ L.d + 3724) ∨
      (L.d + 7884 ≤ o ∧ o + bs.length ≤ L.d + 43888)) : At m' L.db o bs := by
  refine F.at_ h fun j j1 j2 c => ?_
  unfold ArmW Bytes at c
  omega

theorem core_frame_arm {L g s m m'} (h : Core L g s m) (F : Frame (ArmW L) m m') :
    Core L g s m' := by
  have keepE : ∀ o p, At m L.db (L.d + o) (encodePtr p) → 1092 ≤ o → o + 8 ≤ 3724 →
      At m' L.db (L.d + o) (encodePtr p) := fun o p h h1 h2 =>
    keep_arm F h (by rw [encodePtr_length]; omega)
  have keepI : ∀ o (v : BitVec 32), At m L.db (L.d + o) (encode 32 v) → o + 4 ≤ 68 →
      At m' L.db (L.d + o) (encode 32 v) := fun o v h h1 =>
    keep_arm F h (by rw [enc32_length]; omega)
  exact ⟨F.reg h.dreg, F.reg h.sreg, F.reg h.preg, h.dalign, h.salign, h.talign, h.ds, h.pd, h.ps,
    fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩, fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
    fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩,
    h.frame_ll4 F (by
      intro b k hw
      left
      unfold ArmW Bytes at hw
      unfold Bytes
      omega),
    keep_arm F h.strm (Or.inl (by rw [encodePtr_length]; omega)), keepI _ _ h.currBlockNo (by omega),
    keepI _ _ h.verbosity (by omega),
    keep_arm F h.combinedCRC (Or.inr (Or.inl (by rw [enc32_length]; omega))),
    keep_arm F h.small (Or.inl (by simp only [List.length_singleton]; omega)),
    keepE _ _ h.tt (by omega) (by omega), keepE _ _ h.ll16 (by omega) (by omega),
    keepE _ _ h.ll4 (by omega) (by omega)⟩

theorem reader_frame_arm {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (ArmW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepD : ∀ o bs, At m L.db o bs → o + bs.length ≤ L.d + 68 → At m' L.db o bs :=
    fun o bs ha h1 => keep_arm F ha (Or.inl h1)
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    unfold ArmW Bytes at c
    omega
  refine
    { buff := keepD _ _ h.buff (by rw [enc32_length]; omega),
      live := keepD _ _ h.live (by rw [enc32_length]; omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  have := hi.d
  unfold ArmW Bytes at c
  simp only [Disj, List.length_singleton] at this j2
  omega

/-! ## The labels of the code lengths -/

theorem reader_coding {L g u m} (h : Reader L g u m) (row : Array UInt8) (i t : Nat)
    (tables : Array Tables) : Reader L g { u with row := row, i := i, t := t, tables := tables } m :=
  ⟨h.buff, h.live, h.availIn, h.totalLo, h.totalHi, h.cursor, fun l =>
    let j := h.input l
    ⟨j.obj, j.bytes, j.d, j.s_, j.work⟩⟩

/-- `Inv` at `coding1`, `coding2` or `coding3`, for a state that differs from one at `coding2`
in the code lengths read. -/
theorem inv_coding {u : PState} (h : Inv .coding2 u) (q : Pc) (hq : 23 ≤ idx q) (hq' : idx q ≤ 25)
    (row : Array UInt8) (i t : Nat) (tables : Array Tables)
    (hc : t < u.nGroups ∧ tables.size = t ∧ ∀ z < t, TableOk tables[z]! (u.usedBytes.size + 2))
    (hr : 24 ≤ idx q → i < u.usedBytes.size + 2 ∧ row.size = i ∧
      (∀ k < i, 1 ≤ row[k]!.toNat ∧ row[k]!.toNat ≤ 20) ∧ 1 ≤ u.curr ∧ u.curr ≤ 20) :
    Inv q { u with row := row, i := i, t := t, tables := tables } :=
  { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
    inUse16_size := h.inUse16_size,
    level := fun _ => h.level (by decide),
    noArrays := fun a => absurd a (by omega),
    arrays := fun _ => h.arrays (by decide),
    origPtrRead := fun _ b => absurd b (by omega),
    origPtr := fun _ _ => h.origPtr (by decide) (by decide),
    map1 := fun a => absurd a (by omega),
    map2 := fun a => absurd a (by omega),
    used := fun _ _ => h.used (by decide) (by decide),
    nGroups := fun _ _ => h.nGroups (by decide) (by decide),
    nSelectorsRead := fun a => absurd a (by omega),
    nSelectors := fun _ _ => h.nSelectors (by decide) (by decide),
    selectorMtf := fun a => absurd a (by omega),
    selector := fun _ _ => h.selector (by decide) (by decide),
    coding := fun _ _ => hc,
    row := fun a _ => hr a,
    symbols := fun a => absurd a (by omega),
    run := fun a => absurd a (by omega),
    first := fun a => absurd a (by omega),
    finish := fun h => (by cases h), further := fun a => absurd a (by omega) }

/-- `Body` at the same labels. -/
theorem body_coding {L : Layout} {g : Ghost} {x x' : Locals} {u : PState} {m m' : Mem}
    (h : Body L g .coding2 x u m) (F : Frame (ArmW L) m m') (hu : u.usedBytes.size ≤ 256)
    (hsel : u.selector.size ≤ 18002) (q : Pc)
    (hq : 23 ≤ idx q) (hq' : idx q ≤ 25) (row : Array UInt8) (i t : Nat) (tables : Array Tables)
    (ha : x'.alphaSize = x.alphaSize) (hg : x'.nGroups = x.nGroups)
    (hs : x'.nSelectors = x.nSelectors) (ht : x'.t = BitVec.ofNat 32 t)
    (hrows : ∃ rows, Rows L m' { u with row := row, i := i, t := t, tables := tables } rows)
    (hr : 24 ≤ idx q → x'.i = BitVec.ofNat 32 i ∧ x'.curr = BitVec.ofNat 32 u.curr ∧
      ∀ k < i, At m' L.db (L.d + 43888 + 258 * t + k) [.val row[k]!.toBitVec]) :
    Body L g q x' { u with row := row, i := i, t := t, tables := tables } m' := by
  have n := h.nInUse (by decide) (by decide)
  refine
    { allocator := fun a => absurd a (by omega),
      level := fun _ => keep_arm F (h.level (by decide))
        (Or.inl (by rw [enc32_length]; omega)),
      blockCrc := fun _ _ => keep_arm F (h.blockCrc (by decide) (by decide))
        (Or.inr (Or.inl (by rw [enc32_length]; omega))),
      randomised := fun _ _ => keep_arm F (h.randomised (by decide) (by decide))
        (Or.inl (by simp only [List.length_singleton]; omega)),
      origPtr := fun _ _ => keep_arm F (h.origPtr (by decide) (by decide))
        (Or.inl (by rw [enc32_length]; omega)),
      combinedCrc := fun a => absurd a (by omega),
      map1 := fun a => absurd a (by omega),
      map2 := fun a => absurd a (by omega),
      seqToUnseq := fun _ _ k hk => keep_arm F (h.seqToUnseq (by decide) (by decide) k hk)
        (Or.inr (Or.inl (by
          have : k < u.usedBytes.size := hk
          simp only [List.length_singleton]; omega))),
      nInUse := fun _ _ => ⟨keep_arm F n.1 (Or.inr (Or.inl (by rw [enc32_length]; omega))),
        ha.trans n.2⟩,
      nGroups := fun _ _ => hg.trans (h.nGroups (by decide) (by decide)),
      nSelectors := fun _ _ => hs.trans (h.nSelectors (by decide) (by decide)),
      selectorMtf := fun a => absurd a (by omega),
      selector := fun _ _ k hk => keep_arm F (h.selector (by decide) (by decide) k hk)
        (Or.inr (Or.inr (by
          have : k < u.selector.size := hk
          simp only [List.length_singleton]; omega))),
      coding := fun _ _ => ⟨ht, hrows⟩,
      row := fun a _ => hr a,
      symbols := fun a => absurd a (by omega),
      run := fun a => absurd a (by omega),
      zvec := fun a => absurd a (by omega) }

/-! ## The arm -/

theorem bit_zero (v : UInt32) (h : v.toNat < 2) :
    ((v.toBitVec.setWidth 8).setWidth 32 == (0 : BitVec 32)) = (v == 0) := by
  rcases (by omega : v.toNat = 0 ∨ v.toNat = 1) with e | e
  · obtain rfl : v = 0 := UInt32.toNat_inj.mp e
    rfl
  · obtain rfl : v = 1 := UInt32.toNat_inj.mp e
    rfl

theorem push_get (a : Array UInt8) (c : UInt8) (k : Nat) (hk : k < a.size + 1) :
    (a.push c)[k]! = if k < a.size then a[k]! else c := by
  rw [getElem!_pos (a.push c) k (by simpa using hk), Array.getElem_push]
  split
  · rw [getElem!_pos a k (by assumption)]
  · rfl

end Coding2

open Coding2 in
/-- **`ArmSpec` for `coding2`**, within 11000 blocks. -/
theorem armSpec_coding2 (E : Env) : ArmSpec E .coding2 11000 := by
  intro callees L g x s m hroom hinv hrep _ _
  have hloop : GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (Label.g1 (.bb2411 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (Label.g1 (.bb2415 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (Label.g1 (.bb2427 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (Label.g1 (.bb2434 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (Label.g1 (.bb2469 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (Label.g1 (.bb2475 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))
      (exitBlock L x 0) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hstep : step E (labelBlock L x .coding2) =
      gbSet L.dp (pcCode .coding2)
        (Label.g1 (.bb2411 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep hloop hinv hrep (by omega)
  obtain ⟨f, hfdef⟩ : ∃ f, f = fill { s with pc := .coding2 } 1 := ⟨_, rfl⟩
  rw [← hfdef] at hf run
  have harm : (armF .coding2).run.run s =
      if 1 ≤ f.bsLive then
        (Next.label <$> (do
          if gbValue f 1 == 0 then
            modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
            if (← Machine.test fun m => m.i < m.usedBytes.size + 2) then codingCheck
            else groupDone
          else pure .coding3) : OM Next).run.run (gbDrop f 1)
      else (.error .needInput, f) := by
    have e : armF .coding2 = getBits .coding2 1 >>= fun uc =>
        Next.label <$> (do
          if uc == 0 then
            modify fun m => { m with row := m.row.push m.curr.toUInt8, i := m.i + 1 }
            if (← Machine.test fun m => m.i < m.usedBytes.size + 2) then codingCheck
            else groupDone
          else pure .coding3) := by
      simp only [armF, arm, map_bind]
    rw [e, run_getBits_bind, ← hfdef]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 1 ≤ f.bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : f.bsLive < 32 := hf.inv.bsLive
  obtain ⟨m2, F2, hc2, hr2, htake⟩ := gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
    (fun v => do
      let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
      if (← c.branch) then
        pure (.jump (Label.g1 (.bb2556 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)))
      else pure (.jump (labelBlock L x .coding3)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F2 hc2 hr2
  have hblock : (step E (Label.g1 (.bb2415 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 1) 1 (fun v => do
        let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
        if (← c.branch) then
          pure (.jump (Label.g1 (.bb2556 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)))
        else pure (.jump (labelBlock L x .coding3)))).run m' := rfl
  have hlt := gbValue_lt f 1 (by omega) (by omega)
  have hbit := bit_zero _ hlt
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, Bits.run_branch] at hblock
  rw [hbit] at hblock
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 1 := ⟨_, rfl⟩
  rw [← hv] at hblock
  rw [← hu] at hf'
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .coding2)).run m =
      (Step.run (step E) fuel
        (if v == 0 then Label.g1 (.bb2556 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
      x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups x.alphaSize
      x.t x.j x.i)
          else labelBlock L x .coding3)).run m2 := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases v == 0 <;> rfl
  have hI : Inv .coding2 u := hf'.inv
  have hB : Body L g .coding2 x u m2 := hf'.body
  have hcur := hI.row (by decide) (by decide)
  obtain ⟨hil, hrs, hrr, hc1, hc20⟩ := hcur
  have hcod := hI.coding (by decide) (by decide)
  obtain ⟨htl, hts, htok⟩ := hcod
  have hG := hI.nGroups (by decide) (by decide)
  have hsel := hI.nSelectors (by decide) (by decide)
  have hused := hI.used (by decide) (by decide)
  have hsels := hI.selector (by decide) (by decide)
  have hlev := hI.level (by decide)
  rw [harm, ite_eq_left h, ← hv, ← hu, after_bit u v hc1 hc20 hsel.1]
  cases hz : v == 0
  · rw [hz] at go
    refine ⟨k + 1, by omega, _, m2, go, own hf'.frame, ?_⟩
    exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      inv_coding hI .coding3 (by decide) (by decide) u.row u.i u.t u.tables ⟨htl, hts, htok⟩
        (fun _ => ⟨hil, hrs, hrr, hc1, hc20⟩), hf'.core, hf'.reader,
      body_coding (x' := x) hB (Frame.refl _ _) hused.2.1 (by omega) .coding3 (by decide)
        (by decide) u.row u.i u.t u.tables rfl rfl rfl (hB.coding (by decide) (by decide)).1
        (hB.coding (by decide) (by decide)).2 (fun _ => hB.row (by decide) (by decide))⟩
  -- a `0`: the length is stored
  rw [hz] at go
  simp only [↓reduceIte] at go ⊢
  obtain ⟨xt, rows, R⟩ := hB.coding (by decide) (by decide)
  obtain ⟨xi, xc, xrow⟩ := hB.row (by decide) (by decide)
  have hD := hf'.core.dreg
  have hal := hf'.core.dalign
  obtain ⟨t, ht⟩ : ∃ t, t = u.t := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = u.i := ⟨_, rfl⟩
  obtain ⟨used, hus⟩ : ∃ n, n = u.usedBytes.size := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ n, n = u.nGroups := ⟨_, rfl⟩
  rw [← hus] at hused hil
  rw [← hi] at hil hrs hrr
  rw [← ht, ← hGd] at htl
  rw [← hGd] at hG
  have s1 := store_len E L x m2 hD t i u.curr (by omega) (by omega) (ht ▸ xt) (hi ▸ xi) xc
  obtain ⟨m3, hm3⟩ : ∃ z, z = putBytes m2 L.db (L.d + 43888 + 258 * t + i)
    [.val (BitVec.ofNat 8 u.curr)] := ⟨_, rfl⟩
  rw [← hm3] at s1
  have F3 : Frame (ArmW L) m2 m3 := hm3 ▸ (Frame.refl _ _).put fun j j1 j2 => by
    simp only [List.length_singleton] at j2
    exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
  obtain ⟨row, hrow⟩ : ∃ r, r = u.row.push u.curr.toUInt8 := ⟨_, rfl⟩
  have hrsz : row.size = i + 1 := by rw [hrow, Array.size_push, hrs]
  have hrget : ∀ j < i + 1, row[j]! = if j < i then u.row[j]! else u.curr.toUInt8 := by
    intro j hj
    rw [hrow, push_get _ _ _ (by omega), hrs]
  have hcb : u.curr.toUInt8.toNat = u.curr := by
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  have hrange : ∀ j < i + 1, 1 ≤ row[j]!.toNat ∧ row[j]!.toNat ≤ 20 := by
    intro j hj
    rw [hrget j hj]
    split
    · exact hrr j (by assumption)
    · rw [hcb]; exact ⟨hc1, hc20⟩
  have hbytes : ∀ j < i + 1, At m3 L.db (L.d + 43888 + 258 * t + j) [.val row[j]!.toBitVec] := by
    intro j hj
    rw [hrget j hj, hm3]
    split
    case isTrue c =>
      refine (ht ▸ xrow j (by omega)).put (Or.inr (Or.inl ?_))
      simp only [List.length_singleton]; omega
    case isFalse c =>
      obtain rfl : j = i := by omega
      exact at_put (hD.sub (o' := L.d + 43888 + 258 * t + j) (n' := 1) (by omega) (by omega))
        (le_refl _)
  have hold : ∀ z < t, ∀ j < used + 2,
      At m3 L.db (L.d + 43888 + 258 * z + j) [.val (rows z)[j]!.toBitVec] := by
    intro z hz j hj
    rw [hm3]
    refine (R.bytes z (ht ▸ hz) j (hus ▸ hj)).put (Or.inr (Or.inl ?_))
    simp only [List.length_singleton]; omega
  have hxa : x.alphaSize = n32 (used + 2) := hus ▸ (hB.nInUse (by decide) (by decide)).2
  have hxg : x.nGroups = n32 G := hGd ▸ hB.nGroups (by decide) (by decide)
  have s2 : Runs E 1 (Label.g1 (.bb2400 x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm)) m3
      (if i + 1 < used + 2 then Label.g1 (.bb2403 x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm) else Label.g1 (.bb2566 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
            x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
            x.alphaSize x.t x.j (n32 (i + 1)))) m3 := by
    refine Runs.one ?_
    show (bb2400 E x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm).run m3 = _
    unfold bb2400
    rw [hxa]
    simp only [run_bind, slt_n32 (i + 1) (used + 2) (by omega) (by omega), Bits.run_branch]
    by_cases c : i + 1 < used + 2
    · simp only [c, decide_true, ↓reduceIte, run_pure]
      (rw [← hxa]; rfl)
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  have ownA : ∀ {a}, Frame (ArmW L) m2 a → Frame (Own L s) m a := by
    intro a F
    refine (own hf'.frame).trans (F.mono fun b j c => Or.inl ?_)
    unfold ArmW Bytes at c
    unfold Bytes
    omega
  have hcore := hf'.core
  have hread := hf'.reader
  have e1 : (u.i + 1 < u.usedBytes.size + 2) = (i + 1 < used + 2) := by rw [hi, hus]
  have e2 : (u.t + 1 < u.nGroups) = (t + 1 < G) := by rw [ht, hGd]
  simp only [e1, e2]
  rw [show u.i + 1 = i + 1 by rw [hi], ← hrow]
  by_cases c1 : i + 1 < used + 2
  · rw [ite_eq_left c1] at s2 ⊢
    have s3 : Runs E 1 (Label.g1 (.bb2403 x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm)) m3
        (labelBlock L { x with i := n32 (i + 1) } .coding2) m3 := by
      refine Runs.one ?_
      have a1 : (n32 u.curr).slt (Bits.ofBitVec (1 : BitVec 32)) = Bits.ofBool false := by
        rw [show (Bits.ofBitVec (1 : BitVec 32)) = n32 1 from rfl,
          slt_n32 _ _ (by omega) (by omega), decide_eq_false (by omega)]
      have a2 : (Bits.ofBitVec (20 : BitVec 32)).slt (n32 u.curr) = Bits.ofBool false := by
        rw [show (Bits.ofBitVec (20 : BitVec 32)) = n32 20 from rfl,
          slt_n32 _ _ (by omega) (by omega), decide_eq_false (by omega)]
      have o : (Bits.ofBool false ||| Bits.ofBool false : Bits 1) = Bits.ofBool false := rfl
      show (bb2403 E x.curr x.nSelectors x.nGroups x.alphaSize x.t x.j (n32 (i + 1)) L.dp x.EOB
            x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel
            x.gMinlen x.gLimit x.gBase x.gPerm).run m3 = _
      unfold bb2403
      rw [show x.curr = n32 u.curr from xc]
      simp only [run_bind, a1, a2, o, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      (rw [show n32 u.curr = x.curr from xc.symm]; rfl)
    have run3 := (s1.trans s2).trans s3
    refine ⟨k + 1 + (1 + 1 + 1), by omega, labelBlock L { x with i := n32 (i + 1) } .coding2, m3,
      fun fuel => ?_, ownA F3, ?_⟩
    · rw [show fuel + (k + 1 + (1 + 1 + 1)) = fuel + (1 + 1 + 1) + (k + 1) by omega, go]
      exact run3 fuel
    have c1' : i + 1 < u.usedBytes.size + 2 := hus ▸ c1
    refine ⟨g, { x with i := n32 (i + 1) }, rfl, rfl, rfl, rfl, rfl,
      inv_coding hI .coding2 (by decide) (by decide) row (i + 1) u.t u.tables
        ⟨by rw [← ht, ← hGd]; exact htl, hts, htok⟩ (fun _ => ⟨c1', hrsz, hrange, hc1, hc20⟩),
      (core_frame_arm hcore F3).congr rfl rfl rfl rfl rfl,
      reader_coding (reader_frame_arm hread hcore F3) _ _ _ _,
      body_coding (x' := { x with i := n32 (i + 1) }) hB F3 (hus ▸ hused.2.1) (by omega) .coding2
        (by decide) (by decide) row (i + 1) u.t u.tables rfl rfl rfl xt ⟨rows, ?_⟩
        (fun _ => ⟨rfl, xc, ht ▸ hbytes⟩)⟩
    exact ⟨R.size, R.range, R.table, fun z hz j hj => hold z (ht ▸ hz) j (hus ▸ hj)⟩
  rw [ite_eq_right c1] at s2 ⊢
  have hi2 : i + 1 = used + 2 := by omega
  -- the group is complete
  obtain ⟨rows', hr'⟩ : ∃ r : Nat → Array UInt8, r = fun z => if z = t then row else rows z :=
    ⟨_, rfl⟩
  have hr't : rows' t = row := by rw [hr']; exact ite_eq_left rfl
  have hr'o : ∀ z < t, rows' z = rows z := fun z hz => by rw [hr']; exact ite_eq_right (by omega)
  have Rsz : ∀ z < t + 1, (rows' z).size = used + 2 := by
    intro z hz
    by_cases e : z = t
    · rw [e, hr't, hrsz, hi2]
    · rw [hr'o z (by omega), hus]; exact R.size z (by omega)
  have Rrg : ∀ z < t + 1, ∀ j < used + 2,
      1 ≤ (rows' z)[j]!.toNat ∧ (rows' z)[j]!.toNat ≤ 20 := by
    intro z hz j hj
    by_cases e : z = t
    · rw [e, hr't]; exact hrange j (by omega)
    · rw [hr'o z (by omega)]; exact R.range z (by omega) j (hus ▸ hj)
  have Rby : ∀ z < t + 1, ∀ j < used + 2,
      At m3 L.db (L.d + 43888 + 258 * z + j) [.val (rows' z)[j]!.toBitVec] := by
    intro z hz j hj
    by_cases e : z = t
    · rw [e, hr't]; exact hbytes j (by omega)
    · rw [hr'o z (by omega)]; exact hold z (by omega) j hj
  obtain ⟨T, hT⟩ : ∃ T, T = u.tables.push (tableOf row) := ⟨_, rfl⟩
  have Tsz : T.size = t + 1 := by rw [hT, Array.size_push, hts, ht]
  have Tget : ∀ z < t + 1, T[z]! = tableOf (rows' z) := by
    intro z hz
    rw [getElem!_pos T z (by omega)]
    simp only [hT, Array.getElem_push]
    split
    case isTrue c =>
      have c' : z < t := by omega
      rw [hr'o z c', ← getElem!_pos u.tables z c]
      exact R.table z (ht ▸ c')
    case isFalse c =>
      obtain rfl : z = t := by omega
      rw [hr't]
  have Tok : ∀ z < t + 1, TableOk T[z]! (used + 2) := by
    intro z hz
    rw [Tget z hz, ← Rsz z hz]
    have := Rsz z hz
    exact tableOk_create (rows' z) (by omega) (by omega)
      (fun j hj => Rrg z hz j (by omega))
  have s3 : Runs E 1 (Label.g1 (.bb2566 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
            x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
            x.alphaSize x.t x.j (n32 (i + 1)))) m3 (Label.g1 (.bb2330 x.curr x.nSelectors x.nGroups x.alphaSize (n32 (t + 1)) x.j (n32 (i + 1)) L.dp
            x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj
            x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) m3 := by
    refine Runs.one ?_
    show (bb2566 E L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn
            x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
            x.alphaSize x.t x.j (n32 (i + 1))).run m3 = _
    unfold bb2566
    rw [show x.t = n32 t from ht ▸ xt]
    simp only [run_bind, add_one t (by omega), run_pure]
    rfl
  obtain ⟨x1, hx1⟩ : ∃ x1 : Locals, x1 = { x with t := n32 (t + 1), i := n32 (i + 1) } := ⟨_, rfl⟩
  have s4 : Runs E 1 (Label.g1 (.bb2330 x.curr x.nSelectors x.nGroups x.alphaSize (n32 (t + 1)) x.j (n32 (i + 1)) L.dp
            x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj
            x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) m3
      (if t + 1 < G then labelBlock L x1 .coding1 else tabHead L x1 (n32 0)) m3 := by
    refine Runs.one ?_
    show (bb2330 E x.curr x.nSelectors x.nGroups x.alphaSize (n32 (t + 1)) x.j (n32 (i + 1)) L.dp
            x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj
            x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m3 = _
    unfold bb2330
    rw [hxg]
    simp only [run_bind, slt_n32 (t + 1) G (by omega) (by omega), Bits.run_branch]
    by_cases c : t + 1 < G
    · simp only [c, decide_true, ↓reduceIte, run_pure]
      (rw [← hxg, hx1]; rfl)
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
      (rw [← hxg, hx1]; rfl)
  have run4 := ((s1.trans s2).trans s3).trans s4
  by_cases c2 : t + 1 < G
  · rw [ite_eq_left c2] at run4 ⊢
    refine ⟨k + 1 + (1 + 1 + 1 + 1), by omega, labelBlock L x1 .coding1, m3, fun fuel => ?_,
      ownA F3, ?_⟩
    · rw [show fuel + (k + 1 + (1 + 1 + 1 + 1)) = fuel + (1 + 1 + 1 + 1) + (k + 1) by omega, go]
      exact run4 fuel
    have eg : grouped u = { u with row := #[], i := i + 1, t := t + 1, tables := T } := by
      rw [grouped, hT, hrow, hi, ht]
    rw [eg]
    refine ⟨g, x1, rfl, rfl, rfl, rfl, rfl,
      inv_coding hI .coding1 (by decide) (by decide) #[] (i + 1) (t + 1) T
        ⟨hGd ▸ c2, Tsz, fun z hz => hus ▸ Tok z hz⟩ (fun a => absurd a (by decide)),
      (core_frame_arm hcore F3).congr rfl rfl rfl rfl rfl,
      reader_coding (reader_frame_arm hread hcore F3) _ _ _ _,
      body_coding (x' := x1) hB F3 (hus ▸ hused.2.1) (by omega) .coding1 (by decide) (by decide) #[]
        (i + 1) (t + 1) T (by rw [hx1]) (by rw [hx1]) (by rw [hx1]) (by rw [hx1]) ⟨rows', ?_⟩
        (fun a => absurd a (by decide))⟩
    exact ⟨fun z hz => hus ▸ Rsz z hz, fun z hz j hj => Rrg z hz j (hus ▸ hj),
      fun z hz => Tget z hz, fun z hz j hj => Rby z hz j (hus ▸ hj)⟩
  -- the last group: the tables, `unzftab`, the move-to-front list, the first selector
  rw [ite_eq_right c2] at run4 ⊢
  have htG : t + 1 = G := by omega
  have hsz' : ∀ z < G, (rows' z).size = used + 2 := fun z hz => Rsz z (by omega)
  have hD3 : Reg m3 L.db L.d 64144 := F3.reg hD
  obtain ⟨c, hc, m4, F4, tabs, _, r4⟩ := tables_run E callees L x1 G (used + 2) rows'
    (by omega) (by omega) (by omega) hsz'
    (fun z hz j hj => Rrg z (by omega) j (hsz' z hz ▸ hj)) (by rw [hx1]; exact hxa)
    (by rw [hx1]; exact hxg) hal G 0 m3 (by omega) hD3
    (F3.stackRoom (hf'.frame.stackRoom hroom))
    (fun z hz j hj => Rby z (by omega) j (hsz' z hz ▸ hj))
  have hD4 := F4.reg hD3
  have F4' : Frame (ArmW L) m3 m4 := F4.mono fun b j h => by
    unfold TabW Bytes at h
    unfold ArmW Bytes
    omega
  have F24 := F3.trans F4'
  have used40 : At m4 L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 u.blockSize100k)) :=
    keep_arm F24 (hB.level (by decide)) (Or.inl (by rw [enc32_length]; omega))
  have used3192 : At m4 L.db (L.d + 3192) (encode 32 (BitVec.ofNat 32 used)) :=
    keep_arm F24 (hus ▸ (hB.nInUse (by decide) (by decide)).1)
      (Or.inr (Or.inl (by rw [enc32_length]; omega)))
  obtain ⟨bs, hbs⟩ : ∃ n, n = u.blockSize100k := ⟨_, rfl⟩
  rw [← hbs] at used40 hlev
  have s5 : Runs E 1 (tabHead L x1 (n32 G)) m4 (tabDone L x1 (n32 G)) m4 := by
    refine Runs.one ?_
    have hg1 : x1.nGroups = n32 G := by rw [hx1]; exact hxg
    show (bb2569 E (n32 G) L.dp x1.nextSym x1.es x1.N x1.zt x1.zn x1.zvec x1.zj x1.gSel x1.gMinlen x1.gLimit
            x1.gBase x1.gPerm x1.curr x1.nSelectors x1.nGroups x1.alphaSize x1.j).run m4 = _
    unfold bb2569
    rw [hg1]
    simp only [run_bind, slt_n32 G G (by omega) (by omega), decide_eq_false (Nat.lt_irrefl G),
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    (unfold tabDone; rw [hg1])
  have s6 : Runs E 1 (tabDone L x1 (n32 G)) m4
      (unzHead L x1 (n32 G) (n32 0) (n32 (used + 1)) (n32 (100000 * bs))) m4 := by
    refine Runs.one ?_
    have g0 : (gep L.dp [3192]).run m4 = .ok (.mem L.db ((L.d : Int) + 3192), m4) :=
      run_gep1 hD4 3192 (by omega) (by omega) (by omega) (by omega)
    have l0 : (load 32 (.mem L.db ((L.d : Int) + 3192)) 8).run m4 = .ok (n32 used, m4) :=
      run_load32 (z := (L.d : Int) + 3192) (k := L.d + 3192) (a := 8) hD4 (by omega) used3192
        (by omega)
    have g1 : (gep L.dp [40]).run m4 = .ok (.mem L.db ((L.d : Int) + 40), m4) :=
      run_gep1 hD4 40 (by omega) (by omega) (by omega) (by omega)
    have l1 : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m4 = .ok (n32 bs, m4) :=
      run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) hD4 (by omega) used40 (by omega)
    have mu : (mul true false (Bits.ofBitVec (100000 : BitVec 32)) (n32 bs)).run m4 =
        .ok (n32 (100000 * bs), m4) := by
      rw [run_mul (by
        intro _ c
        have h1 : (BitVec.ofNat 32 bs).toInt = bs :=
          Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 bs (by omega)
        have h2 : (100000 : BitVec 32).toInt = 100000 := by decide
        simp only [BitVec.smulOverflow, h1, h2, Bool.or_eq_true, decide_eq_true_eq] at c
        omega) (by simp), show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl,
        ← BitVec.ofNat_mul]
    show (bb2633 E L.dp x1.nextSym x1.es x1.N x1.zt x1.zn x1.zvec x1.zj x1.gSel x1.gMinlen x1.gLimit x1.gBase
            x1.gPerm x1.curr x1.nSelectors x1.nGroups x1.alphaSize x1.j (n32 G)).run m4 = _
    unfold bb2633
    simp only [run_bind, g0, l0, add_one used (by omega), g1, l1, mu, run_pure]
    (rw [hx1]; rfl)
  obtain ⟨m5, F5, hz5, r7⟩ := unz_run E L x1 (n32 G) (n32 (used + 1)) (n32 (100000 * bs)) hal
    256 0 m4 (by omega) hD4
  have hD5 := F5.reg hD4
  obtain ⟨c', hc', m6, F6, hmtf, r8⟩ := mtf_run E L x1 (n32 G) (n32 256) (n32 (used + 1))
    (n32 (100000 * bs)) hal 16 m5 (le_refl _) hD5
  have hD6 := F6.reg hD5
  have F5' : Frame (ArmW L) m4 m5 := F5.mono fun b j h => by
    unfold Bytes at h
    unfold ArmW Bytes
    omega
  have F6' : Frame (ArmW L) m5 m6 := F6.mono fun b j h => by
    unfold MtfW Bytes at h
    unfold ArmW Bytes
    omega
  have F26 := (F24.trans F5').trans F6'
  -- the first selector
  obtain ⟨z, hzd⟩ : ∃ z, z = u.selector[0]! := ⟨_, rfl⟩
  have hzG : z < G := by
    have h0 : 0 < u.selector.size := by omega
    have := hsels.2 0 h0
    rw [← hzd, ← hGd] at this
    exact this
  have tm : ∀ w < G, TableMem L m6 w (tableOf (rows' w)) (used + 2) := by
    intro w hw
    refine tableMem_frame (tableMem_frame (tabs w (Nat.zero_le _) hw) F5 (by omega) (by omega)
      fun j h => ?_) F6 (by omega) (by omega) fun j h => ?_
    · unfold Bytes at h; omega
    · unfold MtfW Bytes at h; omega
  obtain ⟨ml, hml⟩ : ∃ n, n = (tableOf (rows' z)).minLen := ⟨_, rfl⟩
  have sel6 : At m6 L.db (L.d + 7884) [.val (BitVec.ofNat 8 z)] := by
    have := hB.selector (by decide) (by decide) 0 (by omega)
    rw [← hzd, Nat.add_zero] at this
    exact keep_arm F26 this (Or.inr (Or.inr (by simp only [List.length_singleton]; omega)))
  have s9 : Runs E 1 (mtfDone L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))) m6
      (selCheck L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))) m6 := by
    refine Runs.one ?_
    show (bb2671 E L.dp x1.nextSym x1.es x1.N x1.zt x1.zn x1.zvec x1.zj x1.gSel x1.gMinlen x1.gLimit x1.gBase
            x1.gPerm x1.curr x1.nSelectors x1.nGroups x1.alphaSize x1.j (n32 G) (n32 (used + 1)) (n32
            (100000 * bs)) (n32 256)).run m6 = _
    rfl
  have hns : x1.nSelectors = n32 u.nSelectors := by
    rw [hx1]; exact hB.nSelectors (by decide) (by decide)
  have s10 : Runs E 1 (selCheck L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))) m6
      (selLoad L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs)) (n32 0)) m6 := by
    refine Runs.one ?_
    have a0 : (add true false (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
        (Bits.ofBitVec (1 : BitVec 32))).run m6 = .ok (n32 0, m6) := by
      rw [run_add_nsw (by decide)]
      rfl
    have le : (n32 u.nSelectors).sle (n32 0) = Bits.ofBool false := by
      rw [Bits.sle_ofBitVec, Fn.BZ2_hbCreateDecodeTables.sle_ofNat32 _ 0 (by omega) (by omega),
        decide_eq_false (by omega)]
    show (bb2673 E L.dp x1.nextSym x1.es x1.N x1.zt x1.zn x1.zvec x1.zj x1.gSel x1.gMinlen x1.gLimit x1.gBase
            x1.gPerm x1.curr x1.nSelectors x1.nGroups x1.alphaSize x1.j (n32 G) (n32 (used + 1)) (n32
            (100000 * bs)) (n32 256)).run m6 = _
    unfold bb2673
    rw [hns]
    simp only [run_bind, a0, le, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    (unfold selLoad; rw [hns])
  have s11 : Runs E 1 (selLoad L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))
        (n32 0)) m6
      (symStart L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))
        (.mem L.db ((L.d + 57820 + 1032 * z : Nat) : Int))
        (.mem L.db ((L.d + 51628 + 1032 * z : Nat) : Int))
        (.mem L.db ((L.d + 45436 + 1032 * z : Nat) : Int)) (n32 ml) (n32 z) (n32 50) (n32 0))
      m6 := by
    refine Runs.one ?_
    have g0 : (gep L.dp [7884]).run m6 = .ok (.mem L.db ((L.d : Int) + 7884), m6) :=
      run_gep1 hD6 7884 (by omega) (by omega) (by omega) (by omega)
    have g1 : (gep (.mem L.db ((L.d : Int) + 7884)) [((0 : Nat) : Int)]).run m6 =
        .ok (.mem L.db ((L.d : Int) + 7884 + ((0 : Nat) : Int)), m6) :=
      run_gep1 hD6 _ (by omega) (by omega) (by omega) (by omega)
    have l0 : (load 8 (.mem L.db ((L.d : Int) + 7884 + ((0 : Nat) : Int))) 1).run m6 =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 z), m6) :=
      run_load8 (k := L.d + 7884) hD6 (by omega) sel6
    have wd : (Bits.ofBitVec (BitVec.ofNat 8 z)).setWidth 32 = n32 z := by
      rw [Bits.setWidth_ofBitVec]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have g2 : (gep L.dp [64012]).run m6 = .ok (.mem L.db ((L.d : Int) + 64012), m6) :=
      run_gep1 hD6 64012 (by omega) (by omega) (by omega) (by omega)
    have g3 : (gep (.mem L.db ((L.d : Int) + 64012)) [(z : Int) * 4]).run m6 =
        .ok (.mem L.db ((L.d : Int) + 64012 + (z : Int) * 4), m6) :=
      run_gep1 hD6 _ (by omega) (by omega) (by omega) (by omega)
    have l1 : (load 32 (.mem L.db ((L.d : Int) + 64012 + (z : Int) * 4)) 4).run m6 =
        .ok (n32 ml, m6) :=
      run_load32 (z := (L.d : Int) + 64012 + (z : Int) * 4) (k := L.d + 64012 + 4 * z) (a := 4)
        hD6 (by omega) (hml ▸ (tm z hzG).minLen) (by omega)
    have tab : ∀ o : Nat, 45436 ≤ o → o ≤ 57820 →
        (gep L.dp [(o : Int)]).run m6 = .ok (.mem L.db ((L.d : Int) + o), m6) ∧
        (gep (.mem L.db ((L.d : Int) + o)) [(z : Int) * 1032]).run m6 =
          .ok (.mem L.db ((L.d + o + 1032 * z : Nat) : Int), m6) ∧
        (gep (.mem L.db ((L.d + o + 1032 * z : Nat) : Int)) []).run m6 =
          .ok (.mem L.db ((L.d + o + 1032 * z : Nat) : Int), m6) := by
      intro o h1 h2
      refine ⟨run_gep1 hD6 _ (by omega) (by omega) (by omega) (by omega), ?_,
        run_gep0 hD6 (by omega) (by omega)⟩
      rw [show ((L.d + o + 1032 * z : Nat) : Int) = (L.d : Int) + o + (z : Int) * 1032 by omega]
      exact run_gep1 hD6 _ (by omega) (by omega) (by omega) (by omega)
    obtain ⟨a1, a2, a3⟩ := tab 45436 (by omega) (by omega)
    obtain ⟨b1, b2, b3⟩ := tab 57820 (by omega) (by omega)
    obtain ⟨d1, d2, d3⟩ := tab 51628 (by omega) (by omega)
    simp only [Nat.cast_ofNat] at a1 a2 b1 b2 d1 d2
    show (bb2677 E L.dp x1.nextSym x1.es x1.N x1.zt x1.zvec x1.zj x1.curr x1.nSelectors x1.nGroups x1.alphaSize
            x1.j (n32 G) (n32 (used + 1)) (n32 (100000 * bs)) (n32 256) (n32 0)).run m6 = _
    unfold bb2677
    simp only [run_bind, g0, sext_index 0 (by omega), g1, l0, wd, g2, sext_index z (by omega), g3,
      l1, a1, a2, a3, b1, b2, b3, d1, d2, d3, run_pure]
    rfl
  have s12 : Runs E 1 (symStart L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))
        (.mem L.db ((L.d + 57820 + 1032 * z : Nat) : Int))
        (.mem L.db ((L.d + 51628 + 1032 * z : Nat) : Int))
        (.mem L.db ((L.d + 45436 + 1032 * z : Nat) : Int)) (n32 ml) (n32 z) (n32 50) (n32 0)) m6
      (labelBlock L (symLocals L x1 G used bs z ml) .mtf1) m6 := by
    refine Runs.one ?_
    have a0 : (add true false (n32 50) (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m6 =
        .ok (n32 49, m6) := add_neg_one 50 (by omega) (by omega) _
    show (bb2699 E (.mem L.db ((L.d + 57820 + 1032 * z : Nat) : Int)) (.mem L.db ((L.d + 51628 + 1032
            * z : Nat) : Int)) (.mem L.db ((L.d + 45436 + 1032 * z : Nat) : Int)) (n32 ml) (n32 z)
            (n32 50) (n32 0) L.dp x1.nextSym x1.es x1.N x1.zt x1.zvec x1.zj x1.curr x1.nSelectors x1.nGroups
            x1.alphaSize x1.j (n32 G) (n32 (used + 1)) (n32 (100000 * bs)) (n32 256)).run m6 = _
    unfold bb2699
    simp only [run_bind, a0, run_pure]
    rfl
  have r4' : Runs E c (tabHead L x1 (n32 0)) m3 (tabHead L x1 (n32 G)) m4 := r4
  have r8' : Runs E c' (mtfHead L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))
      (i32 16) (n32 4095)) m5
      (mtfDone L x1 (n32 G) (n32 256) (n32 (used + 1)) (n32 (100000 * bs))) m6 := r8
  have runAll := (((((((run4.trans r4').trans s5).trans s6).trans r7).trans r8').trans s9).trans
    s10).trans s11 |>.trans s12
  have hc9 : c ≤ 9312 := hc.trans (Nat.le_trans (Nat.mul_le_mul (show G ≤ 6 by omega)
    (show 6 * (used + 2) + 4 ≤ 1552 by omega)) (by omega))
  refine ⟨k + 1 + (1 + 1 + 1 + 1 + c + 1 + 1 + (2 * 256 + 1) + c' + 1 + 1 + 1 + 1), by omega,
    labelBlock L (symLocals L x1 G used bs z ml) .mtf1, m6, fun fuel => ?_, ownA F26, ?_⟩
  · rw [show ∀ a, fuel + (k + 1 + a) = fuel + a + (k + 1) by omega, go]
    exact runAll fuel
  -- what holds at `mtf1`
  have eg : grouped u = { u with row := #[], i := i + 1, t := t + 1, tables := T } := by
    rw [grouped, hT, hrow, hi, ht]
  rw [eg]
  obtain ⟨b, hb⟩ : ∃ b : PState,
      b = { u with row := #[], i := i + 1, t := t + 1, tables := T } := ⟨_, rfl⟩
  rw [← hb]
  have bsel : b.selector[0]! = z := by rw [hb, hzd]
  have btab : ∀ w < G, b.tables[w]! = tableOf (rows' w) := fun w hw => by
    rw [hb]; exact Tget w (by omega)
  have bbs : b.blockSize100k = bs := by rw [hb, hbs]
  have eml : (started b).tables[(started b).gSel]!.minLen = ml := by
    show b.tables[b.selector[0]!]!.minLen = ml
    rw [bsel, btab z hzG, hml]
  have mtfget : ∀ w < 256, (started b).mtf.get! w = w.toUInt8 := by
    intro w hw
    show ((Array.range 256).map Nat.toUInt8)[w]! = w.toUInt8
    rw [getElem!_pos _ w (by simpa using hw), Array.getElem_map, Array.getElem_range]
  have mtfnat : ∀ w < 256, ((started b).mtf.get! w).toNat = w := by
    intro w hw
    rw [mtfget w hw]
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']
    omega
  have bus : b.usedBytes = u.usedBytes := by rw [hb]
  have symi : SymInv (started b) := by
    refine
      { tables_size := ?_, tables_ok := ?_, groupsUsed_pos := le_refl 1, groupsUsed_le := ?_,
        groupPos_lt := (show 49 < 50 by omega), gSel := rfl, nblockMAX := rfl,
        nblock_le := Nat.zero_le _, tt_lt := fun w hw => absurd hw (Nat.not_lt_zero w),
        unzftab_size := Array.size_replicate, unzftab_le := ?_, histogram := ?_, mtf_size := ?_,
        mtf_onto := ?_, mtf_used := ?_ }
    · show b.tables.size = b.nGroups
      rw [hb]; show T.size = u.nGroups
      omega
    · intro w hw
      have hw' : w < G := by
        have : (started b).nGroups = G := by rw [hGd, hb]; rfl
        omega
      have := Tok w (by omega)
      show TableOk b.tables[w]! (b.usedBytes.size + 2)
      rw [bus, ← hus, hb]
      exact this
    · show 1 ≤ b.nSelectors
      rw [hb]; exact hsel.1
    · intro w hw
      show (Array.replicate 256 (0 : UInt32))[w]!.toNat ≤ _
      rw [getElem!_pos _ w (by simpa using hw), Array.getElem_replicate]
      exact Nat.zero_le _
    · intro w hw
      show (Array.replicate 256 (0 : UInt32))[w]!.toNat = ([] : List UInt32).count w.toUInt32
      rw [getElem!_pos _ w (by simpa using hw), Array.getElem_replicate]
      rfl
    · show ((Array.range 256).map Nat.toUInt8).size = 256
      rw [Array.size_map, Array.size_range]
    · intro w hw
      exact ⟨w, hw, mtfnat w hw⟩
    · intro w hw
      have hw' : w < used := by
        have : (started b).usedBytes.size = used := by rw [hus, ← bus]; rfl
        omega
      rw [mtfnat w (by omega)]
      show w < b.usedBytes.size
      rw [bus, ← hus]; exact hw'
  have inv : Inv .mtf1 (started b) := by
    subst hb
    exact
      { pos_le := hI.pos_le, inEnd_le := hI.inEnd_le, avail := hI.avail, bsLive := hI.bsLive,
        inUse16_size := hI.inUse16_size,
        level := fun _ => hI.level (by decide),
        noArrays := fun a => absurd a (by decide),
        arrays := fun _ => hI.arrays (by decide),
        origPtrRead := fun _ a => absurd a (by decide),
        origPtr := fun _ _ => hI.origPtr (by decide) (by decide),
        map1 := fun a => absurd a (by decide),
        map2 := fun a => absurd a (by decide),
        used := fun _ _ => hI.used (by decide) (by decide),
        nGroups := fun _ _ => hI.nGroups (by decide) (by decide),
        nSelectorsRead := fun a => absurd a (by decide),
        nSelectors := fun _ _ => hI.nSelectors (by decide) (by decide),
        selectorMtf := fun a => absurd a (by decide),
        selector := fun _ _ => hI.selector (by decide) (by decide),
        coding := fun _ a => absurd a (by decide),
        row := fun _ a => absurd a (by decide),
        symbols := fun _ _ => symi,
        run := fun a => absurd a (by decide),
        first := fun _ _ => rfl,
        finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
  have F36 := (F4'.trans F5').trans F6'
  have hcore6 := core_frame_arm hcore F26
  have hread6 := reader_frame_arm hread hcore F26
  have syms : Symbols L (symLocals L x1 G used bs z ml) (started b) m6 := by
    have gs : (started b).gSel = z := bsel
    have usz : (started b).usedBytes.size = used := by
      show b.usedBytes.size = used
      rw [bus, hus]
    refine
      { eob := ?_, nblockMAX := ?_, nblock := rfl, groupNo := rfl, groupPos := rfl,
        gSel := ?_, gMinlen := ?_, gLimit := ?_, gBase := ?_, gPerm := ?_, zn := ?_,
        tables := ?_, unzftab := ?_, mtf := ⟨fun w => 3840 + 16 * w, ?_⟩,
        tt := fun _ w hw => absurd hw (Nat.not_lt_zero w),
        ll16 := fun _ w hw => absurd hw (Nat.not_lt_zero w) }
    · rw [usz]; rfl
    · show n32 (100000 * bs) = n32 (100000 * b.blockSize100k)
      rw [bbs]
    · rw [gs]; rfl
    · rw [eml]; rfl
    · rw [gs]; rfl
    · rw [gs]; rfl
    · rw [gs]; rfl
    · show n32 ml = n32 (started b).tables[(started b).gSel]!.minLen
      rw [eml]
    · intro w hw
      have hw' : w < G := by
        have : (started b).nGroups = G := by rw [hGd, hb]; rfl
        omega
      rw [usz]
      show TableMem L m6 w b.tables[w]! (used + 2)
      rw [btab w hw']
      exact tm w hw'
    · intro w hw
      have e : (started b).unzftab[w]! = 0 := by
        show (Array.replicate 256 (0 : UInt32))[w]! = 0
        rw [getElem!_pos _ w (by simpa using hw), Array.getElem_replicate]
      rw [e]
      refine F6.at_ (hz5 w (Nat.zero_le _) hw) fun j j1 j2 c => ?_
      unfold MtfW Bytes at c
      rw [enc32_length] at j2
      omega
    · refine ⟨fun w hw => (hmtf w hw).1, (show 1 ≤ 3840 + 16 * 0 by omega),
        fun w hw => (show 3840 + 16 * w + 16 ≤ 3840 + 16 * (w + 1) by omega),
        (show 3840 + 16 * 15 + 16 ≤ 4096 by omega), fun w hw => ?_⟩
      have := (hmtf (w / 16) (by omega)).2 (w % 16) (Nat.mod_lt _ (by omega))
      rw [mtfget w hw, Nat.add_assoc (L.d + 3724) _ (w % 16)]
      rw [show 16 * (w / 16) + w % 16 = w by omega, Nat.add_assoc (L.d + 3724) _ (w % 16)] at this
      exact this
  have body : Body L g .mtf1 (symLocals L x1 G used bs z ml) (started b) m6 := by
    have bbs' : (started b).blockSize100k = u.blockSize100k := by rw [hb]; rfl
    have bcrc : (started b).storedBlockCRC = u.storedBlockCRC := by rw [hb]; rfl
    have brand : (started b).blockRandomised = u.blockRandomised := by rw [hb]; rfl
    have borig : (started b).origPtr = u.origPtr := by rw [hb]; rfl
    have bused : (started b).usedBytes = u.usedBytes := by rw [hb]; rfl
    have bnsel : (started b).nSelectors = u.nSelectors := by rw [hb]; rfl
    have bsels : (started b).selector = u.selector := by rw [hb]; rfl
    refine
      { allocator := fun a => absurd a (by decide),
        level := fun _ => ?_, blockCrc := fun _ _ => ?_, randomised := fun _ _ => ?_,
        origPtr := fun _ _ => ?_, combinedCrc := fun a => absurd a (by decide),
        map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
        seqToUnseq := fun _ _ w hw => ?_, nInUse := fun _ a => absurd a (by decide),
        nGroups := fun _ a => absurd a (by decide), nSelectors := fun _ _ => ?_,
        selectorMtf := fun a => absurd a (by decide), selector := fun _ _ w hw => ?_,
        coding := fun _ a => absurd a (by decide), row := fun _ a => absurd a (by decide),
        symbols := fun _ _ => syms, run := fun a => absurd a (by decide),
        zvec := fun a => absurd a (by decide) }
    · rw [bbs']
      exact keep_arm F26 (hB.level (by decide)) (Or.inl (by rw [enc32_length]; omega))
    · rw [bcrc]
      exact keep_arm F26 (hB.blockCrc (by decide) (by decide))
        (Or.inr (Or.inl (by rw [enc32_length]; omega)))
    · rw [brand]
      exact keep_arm F26 (hB.randomised (by decide) (by decide))
        (Or.inl (by simp only [List.length_singleton]; omega))
    · rw [borig]
      exact keep_arm F26 (hB.origPtr (by decide) (by decide))
        (Or.inl (by rw [enc32_length]; omega))
    · rw [bused] at hw ⊢
      refine keep_arm F26 (hB.seqToUnseq (by decide) (by decide) w hw)
        (Or.inr (Or.inl ?_))
      simp only [List.length_singleton]; omega
    · rw [bnsel]; exact hns
    · rw [bsels] at hw ⊢
      refine keep_arm F26 (hB.selector (by decide) (by decide) w hw)
        (Or.inr (Or.inr ?_))
      have := hsels.1
      simp only [List.length_singleton]; omega
  exact ⟨g, symLocals L x1 G used bs z ml, rfl, rfl, rfl, rfl, rfl, inv,
    hcore6.congr (by rw [hb]; rfl) (by rw [hb]; rfl)
      (by rw [hb]; rfl) (by rw [hb]; rfl) (by rw [hb]; rfl),
    ⟨by subst hb; exact hread6.buff,
      by subst hb; exact hread6.live, by subst hb; exact hread6.availIn,
      by subst hb; exact hread6.totalLo, by subst hb; exact hread6.totalHi,
      by subst hb; exact hread6.cursor,
      fun l => by subst hb; exact ⟨(hread6.input l).obj, (hread6.input l).bytes,
        (hread6.input l).d, (hread6.input l).s_, (hread6.input l).work⟩⟩, body⟩



end Bzip2.Bridge.Fn.BZ2_decompress
