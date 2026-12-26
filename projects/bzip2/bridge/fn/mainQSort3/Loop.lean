import fn.mainQSort3.Push
import fn.mainSimpleSort.Loops

/-!
# `mainQSort3`: the loop over the pending ranges (`blocksort.c:644-716`)

* `pop_run`: from the loop head with a range pending, the assertion of `blocksort.c:646` holds and
  the range is popped (`648`), to the call of `mainSimpleSort` (`bb53`) or to the choice of the
  pivot (`bb58`), as `blocksort.c:649-650` says;
* `leaf_run`: the call (`blocksort.c:651-653`), by the callee's `Spec`;
* `pivot_run`: the pivot (`blocksort.c:656-662`), by `mmed3`'s `Spec`, to the partition;
* `split_run`: the whole of an iteration that partitions (`blocksort.c:656-715`): the Oracle's
  `after3` of `partOf`, in at most `stepBound` blocks;
* `loop_run`: the loop returns, and leaves the rotation map and the budget of `loopOut`, by
  induction on the weight of the stack (`total`), which each iteration lowers.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.QuickModel (swaps)
open Bzip2.Proofs.Compress.MainSort.Quick (total total_append total_single med3_mem)
open Bzip2.Bridge.Fn.mainGtU (toInt_ofNat32 toInt_ofInt32)
open Bzip2.Bridge.Fn.mainSimpleSort (Lay mm load_d toInt_sext run_add_int run_sub_int slt_nat
  slt_zero_int InWin run_asInt8)
open private simpleSort med3 swap from Bzip2.Oracle.Compress.MainSort

section
variable {E : Env} {m : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n loSt hiSt : Nat} {budget B : Int} {q : Array Nat} {S : Loc} {st : Array Range} {lo hi : Int}
  {d : Nat}

/-- The call of `mainSimpleSort` (`blocksort.c:651`). -/
def lab53 (R : Regs) : Label :=
  .bb53 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)

/-- The choice of the pivot (`blocksort.c:656`). -/
def lab58 (R : Regs) : Label :=
  .bb58 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)

/-- **A pop** (`blocksort.c:644-650`). -/
theorem pop_run (o : Own m L) (hS : St S (st.push (lo, hi, d))) (hs : st.size ≤ 24) (h0 : 0 ≤ lo)
    (h1 : lo ≤ hi + 1) (h30 : hi < 2 ^ 30) (hd : d ≤ 15) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (head m L n (st.push (lo, hi, d)).size)).run
        (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (if hi - lo < 20 ∨ 14 < d then lab53 (regs m L n st.size lo hi d)
        else lab58 (regs m L n st.size lo hi d))).run (mm (stk E m S) L q B) := by
  obtain ⟨-, l0, l1, l2⟩ := hS.pop
  have ld := fun (k : Nat) (hk : k < 3) {v} (hv : S k st.size = some v) =>
    load_s (E := E) (S := S) (q := q) (B := B) o k st.size (by omega)
      (by unfold len; rw [ite_pos hk]; omega) hv
  have g := fun (k : Nat) (hk : k < 3) =>
    gep_s (E := E) (S := S) (q := q) (B := B) o k st.size (by omega)
      (by unfold len; rw [ite_pos hk]; omega)
  have x0 := toInt_sext st.size (by omega)
  have c0 : BitVec.slt (0 : BitVec 32) (BitVec.ofNat 32 (st.size + 1)) = true := by
    rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl, slt_nat _ _ (by omega) (by omega)]
    simp
  have c1 : BitVec.slt (BitVec.ofNat 32 (st.size + 1)) (98 : BitVec 32) = true := by
    rw [show (98 : BitVec 32) = BitVec.ofNat 32 98 from rfl, slt_nat _ _ (by omega) (by omega)]
    simp; omega
  have a0 : ∀ M, (add true false (Bits.ofBitVec (BitVec.ofNat 32 (st.size + 1)))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run M =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 st.size), M) := by
    intro M
    have := run_dec ((st.size + 1 : Nat) : Int) M (by omega) (by omega)
    rwa [show ((st.size + 1 : Nat) : Int) - 1 = (st.size : Int) by omega, BitVec.ofInt_natCast,
      BitVec.ofInt_natCast] at this
  have s0 := fun M => run_sub_int hi lo M (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have c2 : BitVec.slt (BitVec.ofInt 32 (hi - lo)) (20 : BitVec 32) = decide (hi - lo < 20) :=
    slt_int (hi - lo) 20 (by omega) (by omega) (by omega) (by omega)
  have c3 : BitVec.slt (14 : BitVec 32) (BitVec.ofNat 32 d) = decide (14 < d) := by
    rw [show (14 : BitVec 32) = BitVec.ofNat 32 14 from rfl, slt_nat _ _ (by omega) (by omega)]
  rw [Array.size_push]
  by_cases h2 : hi - lo < 20 <;> by_cases h3 : 14 < d <;>
  simp only [run_step_succ, head, lab53, lab58, regs, step, bb33, bb35, bb38, run_bind, bits_simp,
    Bits.run_branch, c0, c1, ↓reduceIte, run_pure, a0, Bits.run_index, x0, g 0 (by decide),
    g 1 (by decide), g 2 (by decide), ld 0 (by decide) l0, ld 1 (by decide) l1, ld 2 (by decide) l2,
    s0, c2, c3, h2, h3, decide_true, decide_false, Bits.run_select_bits, Bool.false_eq_true,
    or_true, or_false]

/-- **A small or deep range** (`blocksort.c:651-653`): the call of `mainSimpleSort`, by its `Spec`,
and the test of the budget it leaves. -/
theorem leaf_run (hc : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (h : Base E (stk E m S) L p block quadrant n budget) (hr : StackRoom E m 1296)
    (hI : RInv p n loSt hiSt q (st.push (lo, hi, d))) (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30)
    (hB : B < 2 ^ 31) (hB' : -2 ^ 31 ≤ (simpleSort q block quadrant n lo hi d B).2) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (lab53 (regs m L n st.size lo hi d))).run
        (mm (stk E m S) L q B) =
      (Step.run (step E) fuel (if (simpleSort q block quadrant n lo hi d B).2 < 0 then .bb383
        else head m L n st.size)).run (mm (stk E m S) L (simpleSort q block quadrant n lo hi d B).1
          (simpleSort q block quadrant n lo hi d B).2) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hI.top
  have hsz := hI.sz_le
  unfold sz at hsz
  dsimp only at a1 a2 a3 a4 hsz
  have hcall := call_simple hc h (mm_room h hr (q := q) (B := B)) hI.win hhi h30 a1 a2 a3 (by omega)
    a4 hB hB'
  have hle := simpleSort_le block quadrant n q B lo hi d (by omega) (by omega)
  generalize simpleSort q block quadrant n lo hi d B = r at hcall hle hB' ⊢
  have ld := load_d (q := r.1) (B := r.2) h
  have c := slt_zero_int r.2 (by omega) (by omega)
  by_cases hneg : r.2 < 0 <;>
  simp only [run_step_succ, lab53, head, regs, step, bb53, run_bind, hcall, ld, bits_simp,
    Bits.run_branch, c, hneg, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `(lo + hi) >> 1` (`blocksort.c:659`), an `ashr` of a sum that is not negative. -/
theorem run_half (x : Int) (M : Mem) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    (ashr (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (1 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (x / 2)), M) := by
  rw [run_ashr (by decide)]
  congr 3
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_ofInt32 x (by omega) h1, toInt_ofInt32 (x / 2) (by omega)
    (by omega)]
  simp [Int.shiftRight_eq_div_pow]

theorem pivot_lt (block : ByteArray) (q : Array Nat) (lo hi : Int) (d : Nat) :
    pivot block q lo hi d < 256 := by
  have hb : ∀ v, keyAt block d v < 256 := fun v => (block.get! _).toBitVec.isLt
  unfold pivot
  rcases med3_mem (keyAt block d q[lo.toNat]!) (keyAt block d q[hi.toNat]!)
    (keyAt block d q[((lo + hi) / 2).toNat]!) with h | h | h <;> rw [h] <;> exact hb _

/-- **The pivot** (`blocksort.c:656-662`), by `mmed3`'s `Spec`, to the head of the partition. -/
theorem pivot_run (hc : mmed3.Spec E (E.call "mmed3")) {M : Mem} {R : Regs}
    (h : Base E M R.L p block quadrant R.n budget) (hr : StackRoom E (mm M R.L q B) 0)
    (hw : InWin p R.n loSt hiSt q) (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (hd : R.d ≤ 15)
    (h1 : (loSt : Int) ≤ R.lo) (h2 : R.lo ≤ R.hi) (h3 : R.hi ≤ hiSt) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (lab58 R)).run (mm M R.L q B) =
      (Step.run (step E) fuel (lab85 R (pivot block q R.lo R.hi R.d) R.lo R.lo R.hi R.hi)).run
        (mm M R.L q B) := by
  obtain ⟨xa, ga, la, xa', ga', la'⟩ := key_ops (B := B) h hw hhi h30 hd R.lo (by omega) (by omega)
  obtain ⟨xb, gb, lb, xb', gb', lb'⟩ := key_ops (B := B) h hw hhi h30 hd R.hi (by omega) (by omega)
  obtain ⟨xc, gc, lc, xc', gc', lc'⟩ := key_ops (B := B) h hw hhi h30 hd ((R.lo + R.hi) / 2)
    (by omega) (by omega)
  have p1 : ∀ (a b : BitVec 32) M', (add false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run M' =
      .ok (Bits.ofBitVec (a + b), M') := fun _ _ _ => run_add (by simp) (by simp)
  have a1 := fun M' => run_add_int R.lo R.hi M' (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have a2 := fun M' => run_half (R.lo + R.hi) M' (by omega) (by omega)
  have hcall := call_med hc hr (block.get! (q[R.lo.toNat]! + R.d))
    (block.get! (q[R.hi.toNat]! + R.d))
    (block.get! (q[((R.lo + R.hi) / 2).toNat]! + R.d))
  have hp := pivot_lt block q R.lo R.hi R.d
  have e : (BitVec.ofNat 8 (pivot block q R.lo R.hi R.d)).setWidth 32 =
      BitVec.ofNat 32 (pivot block q R.lo R.hi R.d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [show med3 (block.get! (q[R.lo.toNat]! + R.d)).toNat (block.get! (q[R.hi.toNat]! + R.d)).toNat
    (block.get! (q[((R.lo + R.hi) / 2).toNat]! + R.d)).toNat = pivot block q R.lo R.hi R.d from rfl]
    at hcall
  simp only [run_step_succ, lab58, lab85, step, bb58, bb84, run_bind, bits_simp, Bits.run_index, xa,
    ga, la, p1, xa', ga', la', xb, gb, lb, xb', gb', lb', a1, a2, xc, gc, lc, xc', gc', lc', hcall,
    run_asInt8, e, run_pure]

/-- More blocks than an iteration runs: about 16 for each of at most 2391484 places. -/
def stepBound : Nat := 2 ^ 26

/-- **An iteration that partitions** (`blocksort.c:656-715`): the Oracle's rotation map and
stack. -/
theorem split_run (hc : mmed3.Spec E (E.call "mmed3")) (o : Own m L)
    (h : ∀ S, Base E (stk E m S) L p block quadrant n budget) (hr : StackRoom E m 1296)
    (hI : RInv p n loSt hiSt q (st.push (lo, hi, d))) (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30)
    (hl : ¬ (hi - lo < 20 ∨ 14 < d)) (hS : St S st) :
    ∃ k S', k + 4 ≤ stepBound ∧ St S' (after3 st lo hi d (partOf block q lo hi d)).2 ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (lab58 (regs m L n st.size lo hi d))).run
          (mm (stk E m S) L q B) =
        (Step.run (step E) fuel
          (head m L n (after3 st lo hi d (partOf block q lo hi d)).2.size)).run
          (mm (stk E m S') L (after3 st lo hi d (partOf block q lo hi d)).1 B) := by
  obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hI.top
  have hsz := hI.sz_le
  have hst := hI.size_le (by unfold sz; dsimp only at a2 ⊢; omega)
  unfold sz at hsz
  dsimp only at a1 a2 a3 a4 hsz
  let R := regs m L n st.size lo hi d
  have hb : Base E (stk E m S) R.L p block quadrant R.n budget := h S
  have r1 := pivot_run (R := R) (B := B) hc hb (mm_room (h S) hr) hI.win hhi h30 a4 a1
    (show lo ≤ hi by omega) a3
  obtain ⟨k2, r, er, hk2, r2⟩ := part_run (R := R) (B := B) hb hhi h30 a4
    (pivot block q lo hi d) (pivot_lt _ _ _ _ _) _ q lo lo hi hi rfl hI.win a1 (Int.le_refl _)
    (by omega) (by omega) (Int.le_refl _) a3
  have hps := partOf_spec block (d := d) a1 (by omega) a3 hhi hI.win
  rw [show partFrom (keyAt block R.d) (pivot block q lo hi d) (q, lo, lo, hi, hi) =
    partOf block q lo hi d from rfl] at er
  rw [← er] at hps ⊢
  dsimp only at hps
  clear er
  obtain ⟨hw, i1, i2, i3, i4, i5, -⟩ := hps
  unfold after3
  by_cases hall : r.2.2.2.2 < r.2.2.1
  · -- every byte is the pivot: the range again, one byte deeper
    simp only [hall, ↓reduceIte]
    obtain ⟨S', hS', r3⟩ := again_run (E := E) (n := n) (q := r.1) (B := B) o (lo := lo) (hi := hi)
      hS hst a4 (unLo := r.2.1) (unHi := r.2.2.2.1) (by omega) hall (by omega)
    refine ⟨2 + k2 + 2, S', by unfold stepBound; omega, hS', fun fuel => ?_⟩
    rw [show fuel + (2 + k2 + 2) = fuel + 2 + k2 + 2 by omega]
    exact (r1 _).trans ((r2 _).trans (r3 fuel))
  · simp only [hall, ↓reduceIte]
    -- the two block exchanges
    obtain ⟨n1, hn1⟩ : ∃ n1 : Nat, (n1 : Int) = min (r.2.2.1 - lo) (r.2.1 - r.2.2.1) :=
      ⟨(min (r.2.2.1 - lo) (r.2.1 - r.2.2.1)).toNat, by omega⟩
    obtain ⟨n2, hn2⟩ : ∃ n2 : Nat,
        (n2 : Int) = min (hi - r.2.2.2.2) (r.2.2.2.2 - r.2.2.2.1) :=
      ⟨(min (hi - r.2.2.2.2) (r.2.2.2.2 - r.2.2.2.1)).toNat, by omega⟩
    have r4 := swap1_run (R := R) (B := B) hb hhi h30 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 lo
      (r.2.1 - n1) n1 0 r.1 hw (by omega) (by omega) (by omega) (by omega)
    have hw1 : InWin p n loSt hiSt (swapFrom lo (r.2.1 - n1) n1 0 r.1) :=
      swapFrom_win _ _ _ _ _ hw (by omega) (by omega) (by omega) (by omega)
    have r5 := swap2_run (R := R) (B := B) hb hhi h30 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 r.2.1
      (hi - n2 + 1) n2 0 _ hw1 (by omega) (by omega) (by omega) (by omega)
    have hsw : swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
        swapFrom r.2.1 (hi - n2 + 1) n2 0 (swapFrom lo (r.2.1 - n1) n1 0 r.1) := by
      unfold swaps
      dsimp only
      rw [swapBlock_eq, swapBlock_eq, ← hn1, ← hn2, Int.toNat_natCast, Int.toNat_natCast]
    rw [← hsw] at r5
    obtain ⟨k6, S6, hk6, n6, s6, r6⟩ := next_run (E := E) (n := n)
      (q := swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) (B := B) o (sp := st.size) S r
      (by omega) (by omega) (by omega) a4 i1 i2 i3 i4 i5
    obtain ⟨S7, hS7, r7⟩ := push_run (E := E) (n := n)
      (q := swaps r.1 lo hi r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) (B := B) o n6 (hS.same s6) hst
    -- `bb166` and `bb177`: `n = mmin(ltLo-lo, unLo-ltLo)`
    have c1 := slt_int r.2.2.2.2 r.2.2.1 (by omega) (by omega) (by omega) (by omega)
    rw [decide_eq_false hall] at c1
    have m1 : ∀ fuel M, (Step.run (step E) (fuel + 2)
        (lab166 R r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)).run M =
          (Step.run (step E) fuel (lab188 R r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
            (lo + ((0 : Nat) : Int)) (r.2.1 - n1 + ((0 : Nat) : Int)) n1)).run M := by
      intro fuel M
      have b1 := fun M => run_sub_int r.2.2.1 lo M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have b2 := fun M => run_sub_int r.2.1 r.2.2.1 M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have c2 := slt_int (r.2.2.1 - lo) (r.2.1 - r.2.2.1) (by omega) (by omega) (by omega)
        (by omega)
      have b3 := fun M => run_sub_int r.2.1 n1 M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have e : (if decide (r.2.2.1 - lo < r.2.1 - r.2.2.1) = true then
          BitVec.ofInt 32 (r.2.2.1 - lo) else BitVec.ofInt 32 (r.2.1 - r.2.2.1)) =
            BitVec.ofInt 32 n1 := by
        by_cases hx : r.2.2.1 - lo < r.2.1 - r.2.2.1
        · simp only [hx, decide_true, ↓reduceIte]; congr 1; omega
        · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      simp only [run_step_succ, lab166, lab188, R, regs, step, bb166, bb177, run_bind, bits_simp,
        Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, b1, b2, c2, Bits.run_select,
        e, b3, Nat.cast_zero, Int.add_zero]
    -- `bb204`: `m = mmin(hi-gtHi, gtHi-unHi)`
    have m2 : ∀ fuel M, (Step.run (step E) (fuel + 1)
        (lab204 R r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)).run M =
          (Step.run (step E) fuel (lab216 R r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
            (r.2.1 + ((0 : Nat) : Int)) (hi - n2 + 1 + ((0 : Nat) : Int)) n2)).run M := by
      intro fuel M
      have b1 := fun M => run_sub_int hi r.2.2.2.2 M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have b2 := fun M => run_sub_int r.2.2.2.2 r.2.2.2.1 M (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have c2 := slt_int (hi - r.2.2.2.2) (r.2.2.2.2 - r.2.2.2.1) (by omega) (by omega) (by omega)
        (by omega)
      have b3 := fun M => run_sub_int hi n2 M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have b4 := fun M => run_inc (hi - n2) M (by omega) (by omega)
      have e : (if decide (hi - r.2.2.2.2 < r.2.2.2.2 - r.2.2.2.1) = true then
          BitVec.ofInt 32 (hi - r.2.2.2.2) else BitVec.ofInt 32 (r.2.2.2.2 - r.2.2.2.1)) =
            BitVec.ofInt 32 n2 := by
        by_cases hx : hi - r.2.2.2.2 < r.2.2.2.2 - r.2.2.2.1
        · simp only [hx, decide_true, ↓reduceIte]; congr 1; omega
        · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega
      simp only [run_step_succ, lab204, lab216, R, regs, step, bb204, run_bind, bits_simp,
        run_pure, b1, b2, c2, Bits.run_select, e, b3, b4, Nat.cast_zero, Int.add_zero]
    refine ⟨1 + k6 + (2 * n2 + 1) + 1 + (2 * n1 + 1) + 2 + k2 + 2, S7, by unfold stepBound; omega,
      hS7, fun fuel => ?_⟩
    rw [show fuel + (1 + k6 + (2 * n2 + 1) + 1 + (2 * n1 + 1) + 2 + k2 + 2) =
      fuel + 1 + k6 + (2 * n2 + 1) + 1 + (2 * n1 + 1) + 2 + k2 + 2 by omega]
    exact (r1 _).trans ((r2 _).trans ((m1 _ _).trans ((r4 _).trans ((m2 _ _).trans
      ((r5 _).trans ((r6 _).trans (r7 fuel)))))))

/-- **The loop** (`blocksort.c:644-716`) returns, and leaves what the Oracle's loop does. -/
theorem loop_run (hcs : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (hcm : mmed3.Spec E (E.call "mmed3")) (o : Own m L)
    (h : ∀ S, Base E (stk E m S) L p block quadrant n budget) (hr : StackRoom E m 1296)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) :
    ∀ (t : Nat) (q : Array Nat) (B : Int) (st : Array Range) (S : Loc), total st.toList = t →
      RInv p n loSt hiSt q st → St S st → B < 2 ^ 31 →
      -2 ^ 31 ≤ (loopOut block quadrant n q B st).2 →
      ∃ k S', k ≤ stepBound * t + 2 ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (head m L n st.size)).run (mm (stk E m S) L q B) =
          .ok ((), mm (stk E m S') L (loopOut block quadrant n q B st).1
            (loopOut block quadrant n q B st).2) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro q B st S ht hI hS hB hB'
    rcases stack_cases st with rfl | ⟨st, lo, hi, d, rfl⟩
    · -- no range is left
      refine ⟨2, S, by omega, fun fuel => ?_⟩
      rw [loopOut_empty]
      have c : BitVec.slt (0 : BitVec 32) (BitVec.ofNat 32 (#[] : Array Range).size) = false := by
        decide
      simp only [run_step_succ, head, step, bb33, bb383, run_bind, bits_simp, Bits.run_branch, c,
        Bool.false_eq_true, ↓reduceIte, run_pure]
    · obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hI.top
      have hsz := hI.sz_le
      have hlen := hI.pop.len
      have hwt := weight_pos hI.top.1
      unfold sz at hsz
      dsimp only at a1 a2 a3 a4 hsz
      have hpop := fun fuel => pop_run (E := E) (n := n) (q := q) (B := B) o hS hlen (by omega) a2
        (by omega) a4 fuel
      by_cases hl : hi - lo < 20 ∨ 14 < d
      · have hle := simpleSort_le block quadrant n q B lo hi d (by omega) (by omega)
        have hwin := simpleSort_win block quadrant n q B lo hi d a1 a3 (by omega) hI.win
        have hI' := hI.pop.set hwin
        rw [loopOut_leaf _ _ _ _ _ _ _ _ _ hl] at hB' ⊢
        have hB2 : -2 ^ 31 ≤ (simpleSort q block quadrant n lo hi d B).2 := by
          split_ifs at hB'
          · exact hB'
          · exact Int.le_trans hB' (loopOut_le block quadrant hhi _ _ _ _ rfl hI')
        have hleaf := fun fuel => leaf_run hcs (h S) hr hI hhi h30 hB hB2 fuel
        simp only [hl, ↓reduceIte] at hpop
        by_cases hneg : (simpleSort q block quadrant n lo hi d B).2 < 0
        · -- the budget is used up: `return`
          simp only [hneg, ↓reduceIte] at hleaf ⊢
          refine ⟨1 + 1 + 3, S, ?_, fun fuel => ?_⟩
          · rw [← ht, Array.toList_push, total_append, total_single]
            have : stepBound * 1 ≤ stepBound * (total st.toList + _) :=
              Nat.mul_le_mul_left _ (Nat.le_trans hwt (Nat.le_add_left _ _))
            unfold stepBound at this ⊢
            omega
          · rw [show fuel + (1 + 1 + 3) = fuel + 1 + 1 + 3 by omega, hpop, hleaf]
            simp only [run_step_succ, step, bb383, run_pure]
        · simp only [hneg, ↓reduceIte] at hleaf hB' ⊢
          obtain ⟨k, S', hk, hrun⟩ := ih (total st.toList)
            (by rw [← ht, Array.toList_push, total_append, total_single]; omega) _ _ st S rfl hI'
            hS.pop.1 (by omega) hB'
          refine ⟨k + 1 + 3, S', ?_, fun fuel => ?_⟩
          · rw [← ht, Array.toList_push, total_append, total_single]
            have : stepBound * (total st.toList + 1) ≤ stepBound * (total st.toList + _) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left hwt _)
            unfold stepBound at this hk ⊢
            omega
          · rw [show fuel + (k + 1 + 3) = fuel + k + 1 + 3 by omega, hpop, hleaf, hrun]
      · obtain ⟨hI', hlt⟩ := next_inv block hI hhi hl
        rw [loopOut_split _ _ _ _ _ _ _ _ _ hl] at hB' ⊢
        obtain ⟨k1, S1, hk1, hS1, run1⟩ := split_run (B := B) hcm o h hr hI hhi h30 hl hS.pop.1
        simp only [hl, ↓reduceIte] at hpop
        obtain ⟨k, S', hk, hrun⟩ := ih _ (by omega) _ B _ S1 rfl hI' hS1 hB hB'
        refine ⟨k + k1 + 3, S', ?_, fun fuel => ?_⟩
        · rw [ht] at hlt
          have := Nat.mul_le_mul_left stepBound hlt
          rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
          omega
        · rw [show fuel + (k + k1 + 3) = fuel + k + k1 + 3 by omega, hpop, run1, hrun]

end

end Bzip2.Bridge.Fn.mainQSort3
