import fn.BZ2_decompress.StateTables
import fn.BZ2_decompress.StateArm

/-!
# The arm `coding2`: the code lengths, the tables and the start of the symbols

`decompress.c:326-333`: one bit of a code length (`bb2411` to `bb2556`). With a `1` the label is
`coding3`. With a `0` the length is stored; then `coding2` again for the next symbol, `coding1`
for the next group, or, after the last group, `decompress.c:339-376` and the head of the first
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
    all_goals (unfold mmLoad; (try rw [hx]) <;> rfl)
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
    · simp only [c, decide_true, ↓reduceIte, run_pure]; all_goals rfl
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]; all_goals rfl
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
        all_goals rfl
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
    · simp only [c, decide_true, ↓reduceIte, run_pure]; all_goals rfl
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]; all_goals rfl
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
        all_goals rfl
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
    all_goals rfl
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
    all_goals (unfold mmHead; (try rw [hg]) <;> rfl)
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
    all_goals (unfold tabCall; (try rw [hx]) <;> rfl)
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
    all_goals (unfold tabHead; (try rw [hx]) <;> rfl)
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

/-- **The loop that makes the tables** (`decompress.c:339-352`), from group `k`. -/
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

/-- **The loop that clears `unzftab`** (`decompress.c:363`), from `u`. -/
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
      all_goals rfl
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
      all_goals rfl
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
      all_goals rfl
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
      all_goals rfl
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
      all_goals rfl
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
      all_goals rfl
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


end Coding2

end Bzip2.Bridge.Fn.BZ2_decompress
