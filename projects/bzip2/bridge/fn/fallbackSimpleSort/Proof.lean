import fn.fallbackSimpleSort.Lifted
import fn.fallbackSimpleSort.Loops
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge
open private simpleSort from Bzip2.Oracle.Compress.FallbackSort

/-- The equal-bound case returns immediately, as at `blocksort.c:40`, without reading or
writing either array. This is a useful base case for a full loop proof. -/
theorem equal_bounds (E : Env) (m : Mem) (p ec : Ptr) (i : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 2) p ec i i).run m = .ok ((), m) := by
  simp only [lifted, run_step_succ, step, bb, bits_simp, BEq.rfl, bb89]
  rfl

/-- A path through both loop guards without an array access. This covers the empty ranges
that `fallbackQSort3` pushes once the four signed arithmetic facts are established. -/
theorem empty_guard (E : Env) (m : Mem) (p ec : Ptr) (lo hi : BitVec 32) (fuel : Nat)
    (hne : (lo == hi) = false)
    (hsub : BitVec.ssubOverflow hi lo = false)
    (hgap : BitVec.slt (3 : BitVec 32) (hi - lo) = false)
    (hprev : BitVec.ssubOverflow hi 1 = false)
    (hbefore : BitVec.sle lo (hi - 1) = false) :
    (lifted E (fuel + 5) p ec lo hi).run m = .ok ((), m) := by
  rw [show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb7, bb50, bb52, bb89,
    run_bind, bits_simp, Bits.run_branch, hne, hgap, hbefore, Bool.false_eq_true,
    run_sub_nsw (by rw [hsub]; simp), run_sub_nsw (by rw [hprev]; simp),
    run_pure, ↓reduceIte]

/-- The empty interval `[0, -1]`, which a left partition of `fallbackQSort3` may push
(`blocksort.c:169`), returns without accessing either array. The signed subtractions in
the two loop guards are defined for these arguments. -/
theorem empty_zero (E : Env) (m : Mem) (p ec : Ptr) (fuel : Nat) :
    (lifted E (fuel + 5) p ec (0 : BitVec 32) (BitVec.ofInt 32 (-1))).run m =
      .ok ((), m) := by
  exact empty_guard E m p ec 0 (BitVec.ofInt 32 (-1)) fuel
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The empty interval also returns when its callee is given more than five block steps. -/
theorem empty_zero_ge (E : Env) (m : Mem) (p ec : Ptr) (fuel : Nat)
    (hfuel : 5 ≤ fuel) :
    (lifted E fuel p ec (0 : BitVec 32) (BitVec.ofInt 32 (-1))).run m =
      .ok ((), m) := by
  simpa only [Nat.sub_add_cancel hfuel] using empty_zero E m p ec (fuel - 5)

/-- The blocks a run on a range of `d` places takes at most: two insertion passes of at most `d`
outer iterations of at most `3 * d + 4` blocks each, and the blocks around them. -/
def blocks (d : Nat) : Nat := 2 * (d * (3 * d + 4)) + 8

/-- **Every range returns** (`blocksort.c:30-59`). For `0 ≤ lo ≤ hi + 1` and `hi + 4 < 2 ^ 31`,
with `fmap` the start of a live, writable object `of` whose words `lo .. hi` hold values below `N`,
and `eclass` the start of another live object whose words `0 .. N - 1` are defined, the run
returns. The memory it leaves is `m` with only `of`'s bytes changed (`fm`), and only those of the
words `lo .. hi` (`Out`), which still hold values below `N` (`Win`). For every reading of the
two arrays, those words are exactly the Oracle result. All empty ranges leave the bytes
unchanged, including `[0, -1]` where the Oracle's natural upper bound cannot be used. -/
theorem fallbackSimpleSort_refines (E : Env) (m : Mem) (hs : StackRoom E m 0) (bf be : Nat)
    (of oe : Obj) (lo hi : Int) (N : Nat) (h : Hyps m bf be of oe hi N) (h0 : 0 ≤ lo)
    (hlo : lo ≤ hi + 1) (hhi : hi + 4 < 2 ^ 31) (hw : Win of.bytes lo hi N) :
    ∃ k bs', k ≤ blocks (hi - lo + 1).toNat ∧ bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧
      Out of.bytes bs' lo hi ∧ (hi < lo → bs' = of.bytes) ∧
      (0 ≤ hi → ∀ p eclass, Holds of.bytes lo hi p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Holds bs' lo hi (simpleSort p eclass lo.toNat hi.toNat)) ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi)).run m = .ok ((), fm m bf of bs') := by
  have _ := hs
  unfold blocks
  have ho : Out of.bytes of.bytes lo hi := ⟨rfl, fun _ _ => rfl⟩
  have hm := fm_self h
  have c0 := beq_ofInt32 lo hi (by omega) (by omega) (by omega) (by omega)
  by_cases heq : lo = hi
  · refine ⟨2, of.bytes, by omega, rfl, hw, ho, fun _ => rfl, ?_, fun fuel => ?_⟩
    · intro _ p eclass hp _
      rw [simpleSort_passes, show hi.toNat - lo.toNat = 0 by omega]
      exact hp
    rw [hm]
    simp only [lifted, run_step_succ, step, bb, bb89, run_bind, bits_simp, Bits.run_branch, c0,
      decide_eq_true heq, ↓reduceIte, run_pure]
  · have s0 := run_sub_ofInt32 hi lo m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have c3 := slt_three_ofInt32 (hi - lo) (by omega) (by omega)
    have s1 := run_sub_ofInt32 hi 1 m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    by_cases h3 : 3 < hi - lo
    · have s4 := run_sub_ofInt32 hi 4 m (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      obtain ⟨k, bs', hk, hs', hw', ho', hpass, hrun⟩ :=
        outer4 (E := E) h lo h0 hhi (by omega) (hi - lo + 1).toNat (by omega) _ (hi - 4) of.bytes
          rfl (by omega) (by omega) rfl hw ho
      have hmul := Nat.mul_le_mul_right (3 * (hi - lo + 1).toNat + 4)
        (show (hi - 4 - lo + 1).toNat ≤ (hi - lo + 1).toNat by omega)
      refine ⟨k + 3, bs', by omega, hs', hw', ho', by omega, ?_, fun fuel => ?_⟩
      · intro _ p eclass hp hk
        rw [simpleSort_passes, show hi.toNat - lo.toNat - 3 = (hi - 4 - lo + 1).toNat by omega]
        exact hpass p eclass hp hk
      rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      have hrun' := hrun fuel
      rw [hm] at hrun'
      simp only [lifted, run_step_succ, step, bb, bb7, bb10, run_bind, bits_simp,
        Bits.run_branch, c0, decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, run_pure, s0,
        c3, decide_eq_true h3, four32, s4]
      exact hrun'
    · by_cases hle : lo ≤ hi
      · obtain ⟨k, bs', hk, hs', hw', ho', hpass, hrun⟩ :=
          outer1 (E := E) h lo h0 hhi (hi - lo + 1).toNat (by omega) _ (hi - 1) of.bytes rfl
            (by omega) (by omega) rfl hw ho
        have hmul := Nat.mul_le_mul_right (3 * (hi - lo + 1).toNat + 4)
          (show (hi - 1 - lo + 1).toNat ≤ (hi - lo + 1).toNat by omega)
        refine ⟨k + 3, bs', by omega, hs', hw', ho', by omega, ?_, fun fuel => ?_⟩
        · intro _ p eclass hp hk
          rw [simpleSort_passes, show hi.toNat - lo.toNat - 3 = 0 by omega,
            show hi.toNat - lo.toNat = (hi - 1 - lo + 1).toNat by omega]
          exact hpass p eclass hp hk
        rw [show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
        have hrun' := hrun fuel
        rw [hm] at hrun'
        simp only [lifted, run_step_succ, step, bb, bb7, bb50, run_bind, bits_simp,
          Bits.run_branch, c0, decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, run_pure,
          s0, c3, decide_eq_false h3, one32, s1]
        exact hrun'
      · -- the empty range `lo = hi + 1`
        have c1 := sle_ofInt32 lo (hi - 1) (by omega) (by omega) (by omega) (by omega)
        refine ⟨5, of.bytes, by omega, rfl, hw, ho, fun _ => rfl, ?_, fun fuel => ?_⟩
        · intro _ p eclass hp _
          rw [simpleSort_passes, show hi.toNat - lo.toNat = 0 by omega]
          exact hp
        rw [hm, show fuel + 5 = fuel + 1 + 1 + 1 + 1 + 1 by omega]
        simp only [lifted, run_step_succ, step, bb, bb7, bb50, bb52, bb89, run_bind, bits_simp,
          Bits.run_branch, c0, decide_eq_false heq, Bool.false_eq_true, ↓reduceIte, run_pure,
          s0, c3, decide_eq_false h3, one32, s1, c1, show ¬ lo ≤ hi - 1 by omega,
          decide_false]

/-- The size, index bound and frame guarantees alone. -/
theorem fallbackSimpleSort_run (E : Env) (m : Mem) (hs : StackRoom E m 0) (bf be : Nat)
    (of oe : Obj) (lo hi : Int) (N : Nat) (h : Hyps m bf be of oe hi N) (h0 : 0 ≤ lo)
    (hlo : lo ≤ hi + 1) (hhi : hi + 4 < 2 ^ 31) (hw : Win of.bytes lo hi N) :
    ∃ k bs', k ≤ blocks (hi - lo + 1).toNat ∧ bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧
      Out of.bytes bs' lo hi ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi)).run m = .ok ((), fm m bf of bs') := by
  obtain ⟨k, bs', hk, hs', hw', ho, -, -, hrun⟩ :=
    fallbackSimpleSort_refines E m hs bf be of oe lo hi N h h0 hlo hhi hw
  exact ⟨k, bs', hk, hs', hw', ho, hrun⟩

/-- **L1: no undefined behaviour, and termination**, under the hypotheses of
`fallbackSimpleSort_run`. -/
theorem fallbackSimpleSort_safe (E : Env) (m : Mem) (hs : StackRoom E m 0) (bf be : Nat)
    (of oe : Obj) (lo hi : Int) (N : Nat) (h : Hyps m bf be of oe hi N) (h0 : 0 ≤ lo)
    (hlo : lo ≤ hi + 1) (hhi : hi + 4 < 2 ^ 31) (hw : Win of.bytes lo hi N) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 lo)
        (BitVec.ofInt 32 hi)).run m = .ok (r, m') := by
  obtain ⟨k, bs', -, -, -, -, hrun⟩ :=
    fallbackSimpleSort_run E m hs bf be of oe lo hi N h h0 hlo hhi hw
  exact ⟨k, fun fuel => ⟨(), _, hrun fuel⟩⟩

end Bzip2.Bridge.Fn.fallbackSimpleSort
