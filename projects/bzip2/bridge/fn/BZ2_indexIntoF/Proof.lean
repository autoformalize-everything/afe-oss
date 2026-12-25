import fn.BZ2_indexIntoF.Lifted
import fn.BZ2_indexIntoF.Spec
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Bridge.Proofs.Stack

/-!
# Safety and termination of `BZ2_indexIntoF`

The interval starts at `[0, 256]` and halves on each iteration until its width is one
(`bzlib.c:690-697`). The loop invariant tracks the endpoints as natural numbers and the
interval width as a power of two. The table is a byte range inside a live object, as in
`BZ_GET_SMALL` (`bzlib_private.h:475-479`), which passes the `DState` field
`cftab[257]` (`bzlib_private.h:377`). The proof permits any defined table values because
either result of the signed comparison halves the interval.

The preconditions (`CftabAt`) and what a caller may assume (`Spec`) are in `Spec.lean`;
`entry_spec` shows that `entry` meets it with at least `fuelBound` fuel.
-/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF

open Bzip2.Bridge

private theorem toInt_ofNat32 (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

private theorem ashr_half (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).sshiftRight (1 : BitVec 32).toNat = BitVec.ofNat 32 (n / 2) := by
  change (BitVec.ofNat 32 n).sshiftRight 1 = _
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_ofNat32 n hn, toInt_ofNat32 _ (by omega)]
  rw [Int.shiftRight_eq_div_pow]
  omega

private theorem gep_cftab {m : Mem} {b off : Nat} {obj : Obj}
    (h : CftabAt m b off obj) (i : Nat) (hi : i < 256) :
    (gep (.mem b off) [(i : Int) * 4]).run m = .ok (.mem b (off + (i : Int) * 4), m) := by
  have hfits := h.fits
  rw [run_gep h.object_at h.live (by simp [inbounds]; omega)]
  simp

private theorem load_cftab {m : Mem} {b off : Nat} {obj : Obj}
    (h : CftabAt m b off obj) (i : Nat) (hpos : 0 < i) (hi : i < 256) :
    ∃ v : BitVec 32, decode 32 (readBytes obj.bytes (off + 4 * i) 4) = some v ∧
      (load 32 (.mem b (off + (i : Int) * 4)) 4).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨v, hv⟩ := h.defined_words i hpos hi
  have hfits := h.fits
  have halign := h.aligned
  refine ⟨v, hv, run_load h.object_at h.live (by omega) (by simp; omega) (by omega) ?_⟩
  rw [show (off + (i : Int) * 4).toNat = off + 4 * i by omega]
  exact hv

/-- One search block halves the interval, then exits if the new width is one.
The memory stays unchanged through the address calculation and load. The new endpoints keep
the invariant: `cftab[lo] <= indx` unless `lo = 0`, and `indx < cftab[hi]` unless `hi = 256`. -/
private theorem run_bb4 (E : Env) {m : Mem} {b off : Nat} {obj : Obj}
    (h : CftabAt m b off obj) (indx : BitVec 32) (lo hi half : Nat)
    (hhi : hi ≤ 256) (hwidth : hi = lo + 2 * half) (hhalf : 0 < half)
    (hlower : 0 < lo → SlotLe obj off lo indx) (hupper : hi < 256 → LtSlot obj off hi indx) :
    ∃ nextLo nextHi : Nat, nextHi ≤ 256 ∧ nextHi = nextLo + half ∧
      (0 < nextLo → SlotLe obj off nextLo indx) ∧
      (nextHi < 256 → LtSlot obj off nextHi indx) ∧
      (bb4 E (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) indx (.mem b off)).run m =
        .ok ((if half = 1 then .jump (.bb16 (BitVec.ofNat 32 nextLo)) else
          .jump (.bb4 (BitVec.ofNat 32 nextLo) (BitVec.ofNat 32 nextHi) indx (.mem b off))),
          m) := by
  let mid := lo + half
  have hmid : (lo + hi) / 2 = mid := by dsimp [mid]; omega
  have hmid_pos : 0 < mid := by dsimp [mid]; omega
  have hmid_lt : mid < hi := by dsimp [mid]; omega
  obtain ⟨v, hv, hload⟩ := load_cftab h mid hmid_pos (by omega)
  let takeUpper := v.sle indx
  let nextLo := if takeUpper then mid else lo
  let nextHi := if takeUpper then hi else mid
  have hnextHi : nextHi ≤ 256 := by
    dsimp [nextHi]
    split <;> omega
  have hnextWidth : nextHi = nextLo + half := by
    dsimp only [nextHi, nextLo, mid]
    by_cases hc : takeUpper = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      omega
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hadd : ¬ (BitVec.ofNat 32 lo).saddOverflow (BitVec.ofNat 32 hi) := by
    rw [BitVec.saddOverflow, toInt_ofNat32 lo (by omega), toInt_ofNat32 hi (by omega)]
    simp
    omega
  have hsub : ¬ (BitVec.ofNat 32 nextHi).ssubOverflow (BitVec.ofNat 32 nextLo) := by
    rw [BitVec.ssubOverflow, toInt_ofNat32 nextHi (by omega), toInt_ofNat32 nextLo (by omega)]
    simp
    omega
  have hindex : ((BitVec.ofNat 32 mid).signExtend 64).toInt = mid := by
    rw [BitVec.toInt_signExtend_of_le (by decide), toInt_ofNat32 mid (by omega)]
  have hlo_select : (if takeUpper then BitVec.ofNat 32 mid else BitVec.ofNat 32 lo) =
      BitVec.ofNat 32 nextLo := by
    exact (apply_ite (BitVec.ofNat 32) (takeUpper = true) mid lo).symm
  have hhi_select : (if takeUpper then BitVec.ofNat 32 hi else BitVec.ofNat 32 mid) =
      BitVec.ofNat 32 nextHi := by
    exact (apply_ite (BitVec.ofNat 32) (takeUpper = true) hi mid).symm
  have hgap : BitVec.ofNat 32 nextHi - BitVec.ofNat 32 nextLo = BitVec.ofNat 32 half := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
      show nextHi - nextLo = half by omega]
  have hdone : ((BitVec.ofNat 32 half != (1 : BitVec 32)) = true) ↔ half ≠ 1 := by
    rw [bne_iff_ne, ← BitVec.toInt_ne, toInt_ofNat32 half (by omega)]
    change (half : Int) ≠ 1 ↔ half ≠ 1
    omega
  have hinv : (0 < nextLo → SlotLe obj off nextLo indx) ∧
      (nextHi < 256 → LtSlot obj off nextHi indx) := by
    dsimp only [nextLo, nextHi]
    by_cases hc : takeUpper = true
    · simp only [ite_eq_left hc]
      refine ⟨fun _ w hw => ?_, hupper⟩
      rw [show w = v from Option.some.inj (hw.symm.trans hv)]
      exact hc
    · simp only [ite_eq_right hc]
      refine ⟨hlower, fun _ w hw => ?_⟩
      rw [show w = v from Option.some.inj (hw.symm.trans hv), BitVec.slt_iff_toInt_lt]
      rw [show takeUpper = v.sle indx from rfl, BitVec.sle_iff_toInt_le] at hc
      omega
  refine ⟨nextLo, nextHi, hnextHi, hnextWidth, hinv.1, hinv.2, ?_⟩
  simp only [bb4, run_bind, run_add_nsw hadd, BitVec.ofNat_add_ofNat,
    run_ashr (show (1 : BitVec 32).toNat < 32 by decide), ashr_half (lo + hi) (by omega),
    hmid, bits_simp, Bits.run_index, hindex, gep_cftab h mid (by omega), hload,
    ← show takeUpper = v.sle indx from rfl, Bits.run_select, hlo_select, hhi_select,
    run_sub_nsw hsub, hgap, Bits.run_branch, hdone]
  by_cases he : half = 1 <;> simp [he] <;> rfl

/-- From a loop head of width `2 ^ (rounds + 1)`, the search takes `rounds + 1`
iterations and one return block. Its fully defined result is below 256 and keeps the
invariant of the endpoints. -/
private theorem run_loop (E : Env) {m : Mem} {b off : Nat} {obj : Obj}
    (h : CftabAt m b off obj) (indx : BitVec 32) (rounds lo hi : Nat)
    (hhi : hi ≤ 256) (hwidth : hi = lo + 2 ^ (rounds + 1))
    (hlower : 0 < lo → SlotLe obj off lo indx) (hupper : hi < 256 → LtSlot obj off hi indx) :
    ∃ r : Nat, r < 256 ∧
      (0 < r → SlotLe obj off r indx) ∧ (r < 255 → LtSlot obj off (r + 1) indx) ∧ ∀ fuel,
      (Step.run (step E) (fuel + rounds + 1 + 1)
        (.bb4 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) indx (.mem b off))).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 r), m) := by
  induction rounds generalizing lo hi with
  | zero =>
    obtain ⟨nextLo, nextHi, hnextHi, hnextWidth, hnextLower, hnextUpper, hblock⟩ :=
      run_bb4 E h indx lo hi 1 hhi (by simpa using hwidth) (by decide) hlower hupper
    refine ⟨nextLo, by omega, hnextLower,
      fun hr => hnextWidth ▸ hnextUpper (by omega), fun fuel => ?_⟩
    simp only [Nat.add_zero, run_step_succ, step, hblock, ite_true, bb16, run_pure]
  | succ rounds ih =>
    have hp : 0 < 2 ^ (rounds + 1) := Nat.two_pow_pos _
    have hne : 2 ^ (rounds + 1) ≠ 1 := by rw [pow_succ]; omega
    obtain ⟨nextLo, nextHi, hnextHi, hnextWidth, hnextLower, hnextUpper, hblock⟩ :=
      run_bb4 E h indx lo hi (2 ^ (rounds + 1)) hhi (by rw [hwidth, pow_succ]; omega) hp
        hlower hupper
    obtain ⟨r, hr, hle, hlt, hrun⟩ :=
      ih nextLo nextHi hnextHi hnextWidth hnextLower hnextUpper
    refine ⟨r, hr, hle, hlt, fun fuel => ?_⟩
    rw [Nat.add_succ fuel rounds, run_step_succ]
    simpa only [step, hblock, hne, ite_false] using hrun fuel

/-- The fuel the run needs: the initial jump, eight search blocks and the return block. -/
def fuelBound : Nat := 10

/-- The whole run, from the interval `[0, 256]`, with the invariant of its result. -/
private theorem run_lifted (E : Env) {m : Mem} {b off : Nat} {obj : Obj}
    (h : CftabAt m b off obj) (indx : BitVec 32) :
    ∃ r : Nat, r < 256 ∧
      (0 < r → SlotLe obj off r indx) ∧ (r < 255 → LtSlot obj off (r + 1) indx) ∧ ∀ fuel,
      (lifted E (fuel + 10) indx (.mem b off)).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 r), m) := by
  obtain ⟨r, hr, hle, hlt, hrun⟩ := run_loop E h indx 7 0 256 (by decide) (by decide)
    (fun h0 => absurd h0 (by decide)) (fun h256 => absurd h256 (by decide))
  refine ⟨r, hr, hle, hlt, fun fuel => ?_⟩
  rw [show fuel + 10 = fuel + 7 + 1 + 1 + 1 by omega, lifted, run_step_succ]
  exact hrun fuel

/-- Eight search blocks, the initial jump, and the return suffice with a readable table.
The result is fully defined and in `[0, 256)`, and the memory is unchanged. -/
theorem BZ2_indexIntoF_returns (E : Env) (m : Mem) (indx : BitVec 32)
    (b off : Nat) (obj : Obj) (_hs : StackRoom E m 0) (h : CftabAt m b off obj) :
    ∃ r : Nat, r < 256 ∧ ∀ fuel,
      (lifted E (fuel + 10) indx (.mem b off)).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 r), m) := by
  obtain ⟨r, hr, _, _, hrun⟩ := run_lifted E h indx
  exact ⟨r, hr, hrun⟩

/-- The lifted binary search returns without UB when given a defined index and readable table. -/
theorem BZ2_indexIntoF_safe (E : Env) (m : Mem) (indx : BitVec 32)
    (b off : Nat) (obj : Obj) (hs : StackRoom E m 0) (h : CftabAt m b off obj) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) indx (.mem b off)).run m = .ok (r, m') := by
  obtain ⟨r, _, hrun⟩ := BZ2_indexIntoF_returns E m indx b off obj hs h
  exact ⟨10, fun fuel => ⟨Bits.ofBitVec (BitVec.ofNat 32 r), m, hrun fuel⟩⟩

/-- `entry`, as `Env.call` runs it, meets `Spec` (`Spec.lean`) with at least `fuelBound` fuel,
in any `Env`. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro m indx b off obj _hs h
  obtain ⟨r, hr, hle, hlt, hrun⟩ := run_lifted E h indx
  have e := hrun (fuel - 10)
  rw [show fuel - 10 + 10 = fuel by unfold fuelBound at hfuel; omega] at e
  refine ⟨r, hr, ?_, hle, hlt⟩
  simp only [entry, Val.asInt, Val.asPtr, ↓reduceDIte, pure_bind, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_indexIntoF
