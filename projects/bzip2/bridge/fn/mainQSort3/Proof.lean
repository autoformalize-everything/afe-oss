import fn.mainQSort3.Loop
import Bzip2.Proofs.Compress.Fallback.Sort

/-!
# `mainQSort3` refines the Oracle's `quickSort`, and sorts

* `mainQSort3_refines` (L2, L3): from a memory and arguments that meet `Hyps` (`Spec.lean`), with
  room for its six arrays, the lifted function returns, with no undefined behaviour and without the
  assertion of `blocksort.c:646`, and leaves the caller's memory changed only in the rotation map
  and the budget, which are the Oracle's. The callees are assumed only to meet their own `Spec`s,
  and `Loop.lean` meets their preconditions at every call.
* `mainQSort3_correct` (L4): chained with `Quick.quickSort_spec` (`proofs/`), for a block `w`: the
  places `lo .. hi` are rearranged, and in the order of the Spec's rotations unless the budget is
  negative.
* `entry_spec`: the lifted `entry` meets `Spec`, what a caller may assume.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.Basic (Ext QuadOk Agree)
open Bzip2.Proofs.Compress.MainSort.Quick (total total_single weight)
open Bzip2.Bridge.Fn.mainSimpleSort (Lay mm mm_self after)
open private quickSort from Bzip2.Oracle.Compress.MainSort

section
variable (E : Env) {m : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n lo hi d : Nat} {budget : Int}

/-- A bound on the blocks a call runs: `stepBound` for each unit of the weight of the first range,
at most `(2391484 ^ 2 + 1) * 16`, which every iteration lowers. -/
def fuelBound : Nat := 2 ^ 74

/-- **The start** (`blocksort.c:633-642`): the six arrays, and the push of the whole range. -/
theorem start_run (h : Hyps E.glob m L p block quadrant n lo hi d budget)
    (hs : StackRoom E m 1296) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
        (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d)
        (.mem L.kd L.od))).run m =
      (Step.run (step E) fuel (head m L n 1)).run
        (mm (stk E m (Loc.push (fun _ _ => none) 0 (lo, hi, d))) L p budget) := by
  have al := fun k N hk hN => run_alloca_k E m hs k N hk hN
  have a0 := al 0 400 (by decide) rfl
  rw [show fresh E m 0 = m from rfl] at a0
  have a5 := al 5 12 (by decide) rfl
  rw [show 5 + 1 = 6 from rfl, fresh_stk, ← mm_self (h.base fun _ _ => none)] at a5
  have g := fun S k (hk : k < 6) =>
    gep_s (E := E) (S := S) (q := p) (B := budget) h.own k 0 hk (Nat.zero_le _)
  have w := fun S k (hk : k < 6) v =>
    store_s (E := E) (S := S) (q := p) (B := budget) h.own k 0 hk
      (by unfold len; split_ifs <;> omega) v
  have x0 : ((0 : BitVec 32).signExtend 64).toInt = ((0 : Nat) : Int) := by decide
  have i1 : ∀ M, (add true false (Bits.ofBitVec (0 : BitVec 32))
      (Bits.ofBitVec (1 : BitVec 32))).run M = .ok (Bits.ofBitVec (BitVec.ofNat 32 1), M) := by
    intro M
    exact run_add (by decide) (by simp)
  simp only [run_step_succ, step, bb, head, run_bind, a0, al 1 400 (by decide) rfl,
    al 2 400 (by decide) rfl, al 3 12 (by decide) rfl, al 4 12 (by decide) rfl, a5, bits_simp,
    Bits.run_index, x0, g _ 0 (by decide), g _ 1 (by decide), g _ 2 (by decide), w _ 0 (by decide),
    w _ 1 (by decide), w _ 2 (by decide), i1, run_pure, Loc.push, BitVec.ofInt_natCast]

/-- **L2 and L3: `mainQSort3` refines the Oracle's `quickSort`.** `dead E m S` is the function's
own six arrays, dead, after the caller's objects. -/
theorem mainQSort3_refines (hcs : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (hcm : mmed3.Spec E (E.call "mmed3"))
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hs : StackRoom E m 1296) :
    ∃ k S, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n)
          (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od)).run m =
        .ok ((), after m L.kp L.op L.kd L.od L.obp L.obd
          (quickSort p block quadrant n lo hi d budget) ++ dead E m S) := by
  have hI := h.rinv
  have hS : St (Loc.push (fun _ _ => none) 0 (lo, hi, d)) #[((lo : Int), (hi : Int), d)] :=
    St.push (st := #[]) (fun j hj => absurd hj (Nat.not_lt_zero _)) (lo, hi, d)
  have hge := h.budget_ge
  rw [quickSort_eq] at hge ⊢
  obtain ⟨k, S, hk, hrun⟩ := loop_run hcs hcm h.own h.base hs h.hi_lt h.hi_lt30 _ p budget _ _ rfl
    hI hS h.budget_lt hge
  refine ⟨k + 1, S, ?_, fun fuel => ?_⟩
  · have hsz := h.size_le
    have ht : total (#[((lo : Int), (hi : Int), d)] : Array Range).toList ≤
        (2391484 ^ 2 + 1) * 16 := by
      rw [total_single]
      unfold weight
      dsimp only
      exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) 2)) (Nat.sub_le _ _)
    have := Nat.mul_le_mul_left stepBound ht
    unfold stepBound at this hk
    unfold fuelBound
    omega
  · unfold lifted
    rw [show fuel + (k + 1) = fuel + k + 1 by omega]
    rw [run_frame _ _ _ _ ((start_run E h hs _).trans (hrun fuel)), kill_stk h.own]

/-- **L4: `mainQSort3` sorts the places `lo .. hi` by the Spec's order of the rotations.** For a
block `w` of 10000 bytes or more (`blocksort.c:1044`), with the working copies of the block and
of the quadrant values as `mainSort` keeps them (`Ext`, `QuadOk`), and entries `lo .. hi` that
start rotations with the same first `d` bytes (`Agree`): the function returns, and leaves in the
memory a rotation map `r.1` and a budget `r.2` where the map is `p` rearranged, unchanged outside
`lo .. hi`, the budget is not raised, and, if it is not negative, the rotations at the places
`lo .. hi` are in the order `Spec.Bwt.le`. -/
theorem mainQSort3_correct (hcs : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (hcm : mmed3.Spec E (E.call "mmed3")) {w : ByteArray}
    (h : Hyps E.glob m L p block quadrant w.size lo hi d budget) (hs : StackRoom E m 1296)
    (hw : 10000 ≤ w.size) (hext : Ext w block) (hq : QuadOk w quadrant) (hlh : lo ≤ hi)
    (hp : p.size ≤ 900000) (hagree : Agree w p lo (hi + 1) d) :
    ∃ r : Array Nat × Int, r = quickSort p block quadrant w.size lo hi d budget ∧
      (∃ k S, k ≤ fuelBound ∧ ∀ fuel,
        (lifted E (fuel + k) (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
            (BitVec.ofNat 32 w.size) (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d)
            (.mem L.kd L.od)).run m =
          .ok ((), after m L.kp L.op L.kd L.od L.obp L.obd r ++ dead E m S)) ∧
      r.1.size = p.size ∧ r.1.Perm p ∧ (∀ x, (x < lo ∨ hi < x) → r.1[x]! = p[x]!) ∧
      r.2 ≤ budget ∧
      (0 ≤ r.2 → ∀ x y, lo ≤ x → x ≤ y → y ≤ hi →
        Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList r.1[x]!)
          (Bzip2.Spec.Bwt.rotation w.data.toList r.1[y]!)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Bzip2.Proofs.Compress.MainSort.Quick.quickSort_spec w block
    quadrant p lo hi d budget hw hext hq h.d_le hlh h.hi_lt hp hagree
  refine ⟨_, rfl, mainQSort3_refines E hcs hcm h hs, h1, h2, h3, h4, fun h0 x y hx hxy hy => ?_⟩
  unfold Bzip2.Spec.Bwt.le
  rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
    Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
  exact not_lt.2 (h5 h0 x y hx hxy (by omega))

/-! ## What a caller may assume -/

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `mainQSort3_refines`'s result. -/
theorem entry_run (hcs : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (hcm : mmed3.Spec E (E.call "mmed3"))
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hs : StackRoom E m 1296) (fuel : Nat)
    (hf : fuelBound ≤ fuel) :
    ∃ S, (entry E fuel (callArgs L n lo hi d)).run m =
      .ok (.void, after m L.kp L.op L.kd L.od L.obp L.obd
        (quickSort p block quadrant n lo hi d budget) ++ dead E m S) := by
  obtain ⟨k, S, hk, hkf⟩ := mainQSort3_refines E hcs hcm h hs
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  refine ⟨S, ?_⟩
  simp only [entry, callArgs, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (`Spec.lean`, what a caller may assume of `E.call "mainQSort3"`), in
any `Env` whose `mainSimpleSort` and `mmed3` meet their own `Spec`s, given at least `fuelBound`
fuel. -/
theorem entry_spec (hcs : mainSimpleSort.Spec E (E.call "mainSimpleSort"))
    (hcm : mmed3.Spec E (E.call "mmed3")) (fuel : Nat) (hf : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hs ⟨L, p, block, quadrant, n, lo, hi, d, budget, rfl, h⟩
  obtain ⟨S, e⟩ := entry_run E hcs hcm h hs fuel hf
  refine ⟨_, _, e, ?_⟩
  intro L' p' block' quadrant' n' lo' hi' d' budget' hargs h'
  obtain ⟨S', e'⟩ := entry_run E hcs hcm h' hs fuel hf
  rw [← hargs, e] at e'
  simp only [Except.ok.injEq, Prod.mk.injEq] at e'
  exact ⟨rfl, S', e'.2⟩

end

end Bzip2.Bridge.Fn.mainQSort3
