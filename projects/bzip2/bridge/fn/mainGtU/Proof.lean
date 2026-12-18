import fn.mainGtU.Loops
import Bzip2.Proofs.Compress.Fallback.Sort
import Bzip2.Spec.Bwt

/-!
# `mainGtU`, lifted from C, is the Oracle's `gt`

`Bzip2.Bridge.Fn.mainGtU.lifted` is `mainGtU` (`blocksort.c:345-469`) as
`bridge/tools/lift_llvm.py` lifts it from Clang's LLVM IR: 59 blocks, one loop. In any `Env`
(the function calls nothing and reads no global), for every call that meets `Hyps`
(`Spec.lean`), which `mainSimpleSort`'s calls do (`blocksort.c:514-516`, `528-530`, `542-544`):

* `mainGtU_refines` (L2): given enough fuel the run returns, with no undefined behaviour, the
  Oracle's answer (`Bzip2.Oracle.Compress.MainSort.gt`, the `Bool` as 1 or 0), having changed
  only the budget's four bytes, which hold the Oracle's budget;
* `mainGtU_correct` (L4): for the comparison `mainSimpleSort` makes, of two rotations of a block
  `w` that agree on their first `d ≤ 15` bytes, from `d` on (the places `x + d` and `y + d`),
  with the block and the quadrant values as `mainSort` keeps them (`Ext`, `QuadOk`), the answer
  is right for the specification's order of the rotations: 1 only if the rotation at `y` is not
  above the one at `x` (`Spec.Bwt.le`), 0 only if the one at `x` is not above the one at `y`;
  and the budget only goes down. It chains `mainGtU_refines` with the Oracle's
  `Proofs.Compress.MainSort.Gt.gt_sound` and `Proofs.Compress.Fallback.Sort.key_rotation`;
* `entry_spec`: with at least `fuelBound` fuel, `entry` meets `Spec`, what a caller may assume.

The proof (`Loops.lean`) runs the blocks comparison by comparison against the Oracle's `gt`
unrolled the same way (`Oracle.lean`): `prologue` for the first twelve comparisons, `loop` for
the rounds, by induction on `k`, `round_run` for the eight comparisons of a round.
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.Basic (Ext QuadOk rot)
open Bzip2.Proofs.Bwt.Prefixes (pre)
open private gt from Bzip2.Oracle.Compress.MainSort

/-- Blocks enough for every call that meets `Hyps`: with `nblock + 8 < 2 ^ 31`, at most
`2 ^ 28 + 1` rounds of 17 blocks, after the first twelve comparisons. -/
def fuelBound : Nat := 17 * 2 ^ 28 + 49

section
variable (E : Env) {m : Mem} {kb ob kq oq kd od : Nat} {obk obq obd : Obj} {block : ByteArray}
  {quadrant : Array Nat} {n i1 i2 : Nat} {budget : Int}

/-- **`mainGtU` refines the Oracle's `gt`** (L2). For a call that meets `Hyps`, there is a `k`,
at most `17 * (nblock / 8) + 49` blocks, such that for every `fuel` the lifted function run
with `fuel + k` returns the Oracle's answer (1 for "greater", 0 for not) and leaves the memory
`m` with only the budget's four bytes changed, to the Oracle's budget. -/
theorem mainGtU_refines (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (_hstack : StackRoom E m 0) :
    ∃ k, k ≤ 17 * (n / 8) + 49 ∧ ∀ fuel,
      (lifted E (fuel + k) (BitVec.ofNat 32 i1) (BitVec.ofNat 32 i2) (.mem kb ob) (.mem kq oq)
          (BitVec.ofNat 32 n) (.mem kd od)).run m =
        .ok (ret8 (gt block quadrant n i1 i2 budget).1,
          withBudget m kd od obd (gt block quadrant n i1 i2 budget).2) := by
  have hV : -2 ^ 31 ≤ (pro12 block quadrant n i1 i2 budget 0).2 := by
    rw [← gt_eq_pro12]; exact h.budget_ge
  obtain ⟨K, hK, hrun⟩ := prologue E h budget h.budget_lt i1 i2 h.i1_lt h.i2_lt 12 0 rfl hV
  refine ⟨K, by omega, fun fuel => ?_⟩
  have e := hrun fuel
  rw [withBudget_self h] at e
  rw [gt_eq_pro12]
  exact e

/-- **`mainGtU` is right for the specification's order of rotations** (L4). For the block `w`
(`nblock = w.size ≥ 10000`: `BZ2_blockSort` takes the main sort only then,
`blocksort.c:1044-1046`), `block` its copy with its first 34 bytes after the end (`Ext`,
`blocksort.c:795-798`), quadrant values that `gt` may rely on (`QuadOk`), and two rotations
at `x` and `y` that agree on their first `d ≤ 15` bytes, compared from `d` on as
`mainSimpleSort` does (`ptr[j-h]+d`, `v+d`): the run is `mainGtU_refines`'s, and its answer
is right for `Spec.Bwt`'s order of the rotations of `w` (`Spec.Bwt.le`, on
`Spec.Bwt.rotation`): 1 only if the rotation at `y` is not above the one at `x`, 0 only if the
rotation at `x` is not above the one at `y`; the budget is not raised. -/
theorem mainGtU_correct (w : ByteArray) (x y d : Nat)
    (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant w.size (x + d) (y + d) budget)
    (hstack : StackRoom E m 0) (hw : 10000 ≤ w.size) (hext : Ext w block)
    (hq : QuadOk w quadrant) (hx : x < w.size)
    (hy : y < w.size) (hd : d ≤ 15) (hpre : pre w d x = pre w d y) :
    (∃ k, k ≤ 17 * (w.size / 8) + 49 ∧ ∀ fuel,
      (lifted E (fuel + k) (BitVec.ofNat 32 (x + d)) (BitVec.ofNat 32 (y + d)) (.mem kb ob)
          (.mem kq oq) (BitVec.ofNat 32 w.size) (.mem kd od)).run m =
        .ok (ret8 (gt block quadrant w.size (x + d) (y + d) budget).1,
          withBudget m kd od obd (gt block quadrant w.size (x + d) (y + d) budget).2)) ∧
    ((gt block quadrant w.size (x + d) (y + d) budget).1 = true →
      Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList y)
        (Bzip2.Spec.Bwt.rotation w.data.toList x)) ∧
    ((gt block quadrant w.size (x + d) (y + d) budget).1 = false →
      Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList x)
        (Bzip2.Spec.Bwt.rotation w.data.toList y)) ∧
    (gt block quadrant w.size (x + d) (y + d) budget).2 ≤ budget := by
  obtain ⟨h1, h2, h3⟩ :=
    Bzip2.Proofs.Compress.MainSort.Gt.gt_sound w block quadrant x y d budget hw hext hq hx hy hd
      hpre
  refine ⟨mainGtU_refines E h hstack, fun hb => ?_, fun hb => ?_, h3⟩
  · unfold Bzip2.Spec.Bwt.le
    rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
      Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
    exact not_lt.2 (h1 hb)
  · unfold Bzip2.Spec.Bwt.le
    rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
      Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
    exact not_lt.2 (h2 hb)

/-! ## What a caller may assume -/

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `mainGtU_refines`'s result. -/
theorem entry_run (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (hstack : StackRoom E m 0) (fuel : Nat) (hf : fuelBound ≤ fuel) :
    (entry E fuel (callArgs kb ob kq oq kd od n i1 i2)).run m =
      .ok (.int 8 (ret8 (gt block quadrant n i1 i2 budget).1),
        withBudget m kd od obd (gt block quadrant n i1 i2 budget).2) := by
  obtain ⟨k, hk, hkf⟩ := mainGtU_refines E h hstack
  have hn := h.n_lt
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by unfold fuelBound at hf; omega] at e
  simp only [entry, callArgs, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (`Spec.lean`, what a caller may assume of `E.call "mainGtU"`), in
any `Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (fuel : Nat) (hf : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hstack ⟨kb, ob, kq, oq, kd, od, obk, obq, obd, block, quadrant, n, i1, i2, budget,
    rfl, h⟩
  refine ⟨_, _, entry_run E h hstack fuel hf, ?_⟩
  intro kb' ob' kq' oq' kd' od' obk' obq' obd' block' quadrant' n' i1' i2' budget' hargs h'
  have e := entry_run E h' hstack fuel hf
  rw [← hargs, entry_run E h hstack fuel hf] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact ⟨e.1, e.2⟩

end

end Bzip2.Bridge.Fn.mainGtU
