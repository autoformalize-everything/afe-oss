import fn.mainSimpleSort.Loops
import Bzip2.Proofs.Compress.Fallback.Sort

/-!
# `mainSimpleSort` refines the Oracle's `simpleSort`, and sorts

* `mainSimpleSort_refines` (L2, L3): from a memory and arguments that meet `Hyps` (`Spec.lean`),
  the lifted function returns, with no undefined behaviour, and leaves the memory changed only in
  the rotation map and the budget, which are the Oracle's. The callee is assumed only to meet its
  own `Spec`, and `Loops.lean` meets its precondition at every call.
* `mainSimpleSort_correct` (L4): chained with `Shell.simpleSort_spec` (`proofs/`), for a block `w`:
  the places `lo .. hi` are rearranged, and in the order of the Spec's rotations unless the
  budget is negative.
* `entry_spec`: the lifted `entry` meets `Spec`, what a caller may assume.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Bridge
open Bzip2.Proofs.Bwt.Prefixes (pre)
open Bzip2.Proofs.Compress.MainSort.Basic (Ext QuadOk Agree)
open private simpleSort gaps from Bzip2.Oracle.Compress.MainSort

section
variable (E : Env) {m : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n : Nat} {lo hi : Int} {d : Nat} {budget : Int}

/-- A bound on the blocks a call runs: 13 passes over at most 2391484 places, each inserted in at
most `2 * 2391483 + 4` blocks. -/
def fuelBound : Nat := 2 ^ 48

/-- **L2 and L3: `mainSimpleSort` refines the Oracle's `simpleSort`.** -/
theorem mainSimpleSort_refines (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU"))
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hs : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n)
          (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od)).run m =
        .ok ((), after m L.kp L.op L.kd L.od L.obp L.obd
          (simpleSort p block quadrant n lo hi d budget)) := by
  have h0 := h.lo_ge
  have h1 := h.lo_lt
  have h2 := h.hi_ge
  have h3 := h.hi_lt31
  have h4 := h.size_le
  have s1 := fun M => run_sub_int hi lo M (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have a1 := fun M => run_add_int (hi - lo) 1 M (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have e1 : (1 : BitVec 32) = BitVec.ofInt 32 1 := rfl
  have c1 : BitVec.slt (BitVec.ofInt 32 (hi - lo + 1)) (2 : BitVec 32) =
      decide (hi - lo + 1 < 2) := by
    rw [BitVec.slt, Bzip2.Bridge.Fn.mainGtU.toInt_ofInt32 _ (by omega) (by omega)]
    rfl
  by_cases hsmall : hi - lo + 1 < 2
  · -- fewer than two places
    refine ⟨2, by unfold fuelBound; omega, fun fuel => ?_⟩
    rw [simpleSort_small _ _ _ _ _ _ _ _ hsmall]
    unfold lifted
    rw [show fuel + 2 = fuel + 1 + 1 by rfl]
    simp only [run_step_succ, step, bb, bb135, run_bind, s1, e1, a1, bits_simp, c1,
      decide_eq_true hsmall, Bits.run_branch, ↓reduceIte, run_pure]
    rw [show after m L.kp L.op L.kd L.od L.obp L.obd (p, budget) = m from mm_self h]
  · obtain ⟨lo, rfl⟩ : ∃ a : Nat, lo = a := ⟨lo.toNat, by omega⟩
    obtain ⟨hi, rfl⟩ : ∃ a : Nat, hi = a := ⟨hi.toNat, by omega⟩
    have hge := h.budget_ge
    rw [simpleSort_eq_passFrom _ _ _ _ _ _ _ _ (by omega)] at hge ⊢
    have hw : InWin p n lo hi p :=
      ⟨rfl, fun i h1 h2 => h.ptr_lt i (by exact_mod_cast h1) (by exact_mod_cast h2)⟩
    obtain ⟨k1, hk1, h13, hall, run1⟩ := search_run h p budget _ 0 rfl (by omega)
      (fun k hk => by omega)
    obtain ⟨k2, hk2, run2⟩ := passes_run hc hs h (by omega) _ p budget h13 hall hw h.budget_lt hge
    have hb : k2 ≤ 13 * (2391484 * 4782970 + 5) + 2 :=
      Nat.le_trans hk2 (Nat.add_le_add_right (Nat.mul_le_mul h13 (Nat.add_le_add_right
        (Nat.mul_le_mul (by omega) (by omega)) _)) _)
    refine ⟨k2 + k1 + 1, by unfold fuelBound; omega, fun fuel => ?_⟩
    have e2 : BitVec.ofInt 32 ((hi : Int) - lo + 1) = BitVec.ofNat 32 (hi - lo + 1) := by
      rw [← BitVec.ofInt_natCast]
      congr 1
      omega
    have start : (lifted E (fuel + (k2 + k1 + 1)) (.mem L.kp L.op) (.mem L.kb L.ob)
          (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi)
          (BitVec.ofNat 32 d) (.mem L.kd L.od)).run m =
        (Step.run (step E) (fuel + k2 + k1) (.bb15 (BitVec.ofNat 32 0) (.mem L.kp L.op)
          (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo)
          (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od)
          (BitVec.ofNat 32 (hi - lo + 1)))).run m := by
      unfold lifted
      rw [show fuel + (k2 + k1 + 1) = fuel + k2 + k1 + 1 by omega]
      simp only [run_step_succ, step, bb, run_bind, s1, e1, a1, bits_simp, c1,
        decide_eq_false hsmall, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      simp only [e2, BitVec.ofInt_natCast]
      rfl
    rw [start]
    have r1 := run1 (fuel + k2)
    have r2 := run2 fuel
    rw [mm_self h] at r1 r2
    rw [r1, r2]

/-- **L4: `mainSimpleSort` sorts the places `lo .. hi` by the Spec's order of the rotations.** For a
block `w` of 10000 bytes or more (`blocksort.c:1044`), with the working copies of the block and
of the quadrant values as `mainSort` keeps them (`Ext`, `QuadOk`), and entries `lo .. hi` that
start rotations with the same first `d` bytes (`Agree`): the function returns, and leaves in the
memory a rotation map `r.1` and a budget `r.2` where the map is `p` rearranged, unchanged outside
`lo .. hi`, the budget is not raised, and, if it is not negative, the rotations at the places
`lo .. hi` are in the order `Spec.Bwt.le`. -/
theorem mainSimpleSort_correct (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU"))
    {w : ByteArray} {lo hi : Nat}
    (h : Hyps E.glob m L p block quadrant w.size lo hi d budget) (hs : StackRoom E m 0)
    (hw : 10000 ≤ w.size) (hext : Ext w block) (hq : QuadOk w quadrant) (hlh : lo ≤ hi)
    (hp : p.size ≤ 900000) (hagree : Agree w p lo (hi + 1) d) :
    ∃ r : Array Nat × Int, r = simpleSort p block quadrant w.size lo hi d budget ∧
      (∃ k, k ≤ fuelBound ∧ ∀ fuel,
        (lifted E (fuel + k) (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
            (BitVec.ofNat 32 w.size) (BitVec.ofInt 32 lo) (BitVec.ofInt 32 hi) (BitVec.ofNat 32 d)
            (.mem L.kd L.od)).run m =
          .ok ((), after m L.kp L.op L.kd L.od L.obp L.obd r)) ∧
      r.1.size = p.size ∧ r.1.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r.1[x]! = p[x]!) ∧
      r.2 ≤ budget ∧
      (0 ≤ r.2 → ∀ x y, lo ≤ x → x ≤ y → y ≤ hi →
        Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList r.1[x]!)
          (Bzip2.Spec.Bwt.rotation w.data.toList r.1[y]!)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Bzip2.Proofs.Compress.MainSort.Shell.simpleSort_spec w block
    quadrant p lo hi d budget hw hext hq h.d_le hlh (by exact_mod_cast h.hi_lt) hp hagree
  refine ⟨_, rfl, mainSimpleSort_refines E hc h hs, h1, h2, h3, h4, fun h0 x y hx hxy hy => ?_⟩
  unfold Bzip2.Spec.Bwt.le
  rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
    Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
  exact not_lt.2 (h5 h0 x y hx hxy (by omega))

/-! ## What a caller may assume -/

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `mainSimpleSort_refines`'s result. -/
theorem entry_run (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU"))
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hs : StackRoom E m 0) (fuel : Nat)
    (hf : fuelBound ≤ fuel) :
    (entry E fuel (callArgs L n lo hi d)).run m =
      .ok (.void, after m L.kp L.op L.kd L.od L.obp L.obd
        (simpleSort p block quadrant n lo hi d budget)) := by
  obtain ⟨k, hk, hkf⟩ := mainSimpleSort_refines E hc h hs
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (`Spec.lean`, what a caller may assume of
`E.call "mainSimpleSort"`), in any `Env` whose `mainGtU` meets its own `Spec`, given at least
`fuelBound` fuel. -/
theorem entry_spec (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU")) (fuel : Nat)
    (hf : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs ⟨L, p, block, quadrant, n, lo, hi, d, budget, rfl, h⟩
  refine ⟨_, _, entry_run E hc h hs fuel hf, ?_⟩
  intro L' p' block' quadrant' n' lo' hi' d' budget' hargs h'
  have e := entry_run E hc h' hs fuel hf
  rw [← hargs, entry_run E hc h hs fuel hf] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact ⟨rfl, e.2⟩

end

end Bzip2.Bridge.Fn.mainSimpleSort
