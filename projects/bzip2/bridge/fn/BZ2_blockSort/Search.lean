import fn.BZ2_blockSort.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
The final assertion in `BZ2_blockSort` (`blocksort.c:1083-1088`). Once the search has
stored an index other than the sentinel in `s->origPtr`, the lifted code returns
without calling `BZ2_bz__AssertH__fail`. This is a local step toward the search
proof; the sorters must still supply a zero entry in `ptr`.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge

/-- A non-sentinel `origPtr` makes the final check return, without any callee call. -/
theorem search_tail_returns (E : Env) (m : Mem) (b : Nat) (o : Obj) (v : BitVec 32)
    (ho : m[b]? = some o) (hl : o.live = true) (hs : 52 ≤ o.bytes.size)
    (hv : decode 32 (readBytes o.bytes 48 4) = some v)
    (hne : v ≠ BitVec.ofInt 32 (-1)) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb87 (.mem b 0))).run m = .ok ((), m) := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, run_step_succ]
  simp only [step, bb87, run_bind]
  rw [run_gep ho hl (by simp [inbounds]; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [run_load ho hl (by omega) (by omega) (by omega) hv]
  simp only [bits_simp, Bits.run_branch]
  have hneBool : (v != BitVec.ofInt 32 (-1)) = true := by simpa using hne
  simp only [hneBool, ↓reduceIte, run_pure]
  rw [run_step_succ]
  rfl

/-- When `ptr[j]` is zero, the search takes its found branch. This is the load and
comparison at `blocksort.c:1084-1086`, before the store to `origPtr`. -/
theorem search_found_step (E : Env) (m : Mem) (pb sb j : Nat) (p : Obj)
    (hp : m[pb]? = some p) (hl : p.live = true)
    (hj : ((BitVec.ofNat 32 j).signExtend 64).toInt = (j : Int))
    (hsize : 4 * (j + 1) ≤ p.bytes.size)
    (hz : decode 32 (readBytes p.bytes (4 * j) 4) = some (0 : BitVec 32))
    (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb77 (.mem sb 0) (.mem pb 0) (BitVec.ofNat 32 j))).run m =
      (Step.run (step E) fuel (.bb82 (.mem sb 0) (BitVec.ofNat 32 j))).run m := by
  rw [run_step_succ]
  simp only [step, bb77, bits_simp, Bits.run_index, run_bind, hj]
  rw [run_gep hp hl (by simp [inbounds]; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  have hz' : decode 32 (readBytes p.bytes ((j : Int) * 4).toNat (32 / 8)) =
      some (0 : BitVec 32) := by
    simpa [show ((j : Int) * 4).toNat = 4 * j by omega] using hz
  rw [run_load hp hl (by omega) (by omega) (by omega) hz']
  simp only [bits_simp, Bits.run_branch]
  simp only [BEq.rfl, ↓reduceIte, run_pure]

/-- The search head enters its array load while the index is below `nblock`.
The caller must provide the decoded `s->nblock` (`blocksort.c:1084`). -/
theorem search_head_step (E : Env) (m : Mem) (sb pb j n : Nat) (s : Obj)
    (hs : m[sb]? = some s) (hl : s.live = true) (hsize : 112 ≤ s.bytes.size)
    (hn : decode 32 (readBytes s.bytes 108 4) = some (BitVec.ofNat 32 n))
    (hj : j < n) (hjn : n < 2 ^ 31) (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb73 (BitVec.ofNat 32 j) (.mem sb 0) (.mem pb 0))).run m =
      (Step.run (step E) fuel
        (.bb77 (.mem sb 0) (.mem pb 0) (BitVec.ofNat 32 j))).run m := by
  rw [run_step_succ]
  simp only [step, bb73, run_bind]
  rw [run_gep hs hl (by simp [inbounds]; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  rw [run_load hs hl (by omega) (by omega) (by omega) hn]
  simp only [bits_simp, Bits.run_branch]
  have hc : BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 n) = true := by
    rw [BitVec.slt]
    have hto (x : Nat) (hx : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [hto j (by omega), hto n hjn]
    simp [hj]
  simp only [hc, ↓reduceIte, run_pure]

/-- A nonzero `ptr[j]` advances the lifted search to `j + 1`.
The bound rules out signed overflow in the increment at `blocksort.c:1084`. -/
theorem search_skip_step (E : Env) (m : Mem) (pb sb j : Nat) (p : Obj) (v : BitVec 32)
    (hp : m[pb]? = some p) (hl : p.live = true)
    (hj : ((BitVec.ofNat 32 j).signExtend 64).toInt = (j : Int))
    (hsize : 4 * (j + 1) ≤ p.bytes.size)
    (hv : decode 32 (readBytes p.bytes (4 * j) 4) = some v)
    (hne : v ≠ 0) (hbound : j + 1 < 2 ^ 31) (fuel : Nat) :
    (Step.run (step E) (fuel + 2)
      (.bb77 (.mem sb 0) (.mem pb 0) (BitVec.ofNat 32 j))).run m =
      (Step.run (step E) fuel
        (.bb73 (BitVec.ofNat 32 (j + 1)) (.mem sb 0) (.mem pb 0))).run m := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega, run_step_succ]
  simp only [step, bb77, bits_simp, Bits.run_index, run_bind, hj]
  rw [run_gep hp hl (by simp [inbounds]; omega)]
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  have hv' : decode 32 (readBytes p.bytes ((j : Int) * 4).toNat (32 / 8)) = some v := by
    simpa [show ((j : Int) * 4).toNat = 4 * j by omega] using hv
  rw [run_load hp hl (by omega) (by omega) (by omega) hv']
  simp only [bits_simp, Bits.run_branch]
  have hb : (v == (0 : BitVec 32)) = false := by simpa using hne
  simp only [hb, Bool.false_eq_true, ↓reduceIte, run_pure]
  rw [run_step_succ]
  simp only [step, bb85, run_bind]
  have hov : ¬ BitVec.saddOverflow (BitVec.ofNat 32 j) (1 : BitVec 32) := by
    rw [BitVec.saddOverflow]
    have hto (x : Nat) (hx : x < 2 ^ 31) : (BitVec.ofNat 32 x).toInt = x := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      split <;> omega
    rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 by rfl,
      hto j (by omega), hto 1 (by omega)]
    simp
    omega
  rw [run_add_nsw hov]
  have hplus : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  simp only [hplus, bits_simp, run_pure]

/-- The signed extension used for a `ptr` subscript is its natural index while it fits
in a positive signed 32-bit integer. -/
private theorem search_index_int (j : Nat) (hj : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = (j : Int) := by
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- Starting at index `j`, the search reaches the first zero at `t`. This is a
whole-loop statement about the lifted blocks, conditional on the sorter leaving a
zero word in `ptr`; it does not assume a particular sorting algorithm. -/
theorem search_reaches_zero (E : Env) (m : Mem) (sb pb n t : Nat) (s p : Obj)
    (hs : m[sb]? = some s) (hsl : s.live = true) (hss : 112 ≤ s.bytes.size)
    (hn : decode 32 (readBytes s.bytes 108 4) = some (BitVec.ofNat 32 n))
    (hp : m[pb]? = some p) (hpl : p.live = true)
    (hps : 4 * n ≤ p.bytes.size) (hnt : t < n) (hnb : n < 2 ^ 31)
    (hz : decode 32 (readBytes p.bytes (4 * t) 4) = some (0 : BitVec 32))
    (hbefore : ∀ j < t, ∃ v : BitVec 32,
      decode 32 (readBytes p.bytes (4 * j) 4) = some v ∧ v ≠ 0) :
    ∀ r j, j + r = t → ∀ fuel,
      (Step.run (step E) (fuel + (3 * r + 2))
        (.bb73 (BitVec.ofNat 32 j) (.mem sb 0) (.mem pb 0))).run m =
      (Step.run (step E) fuel (.bb82 (.mem sb 0) (BitVec.ofNat 32 t))).run m := by
  intro r
  induction r with
  | zero =>
    intro j heq fuel
    have hj : j = t := by omega
    subst j
    rw [show fuel + (3 * 0 + 2) = (fuel + 1) + 1 by omega]
    rw [search_head_step E m sb pb t n s hs hsl hss hn hnt hnb (fuel + 1)]
    exact search_found_step E m pb sb t p hp hpl
      (search_index_int t (by omega)) (by omega) hz fuel
  | succ r ih =>
    intro j heq fuel
    have hj : j < t := by omega
    obtain ⟨v, hv, hvne⟩ := hbefore j hj
    have hnext : j + 1 + r = t := by omega
    rw [show fuel + (3 * (r + 1) + 2) =
      (fuel + (3 * r + 2) + 2) + 1 by omega]
    rw [search_head_step E m sb pb j n s hs hsl hss hn (by omega) hnb
      (fuel + (3 * r + 2) + 2)]
    rw [search_skip_step E m pb sb j p v hp hpl
      (search_index_int j (by omega)) (by omega) hv hvne (by omega)
      (fuel + (3 * r + 2))]
    exact ih (j + 1) hnext fuel

end Bzip2.Bridge.Fn.BZ2_blockSort
