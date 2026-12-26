import fn.bsFinishWrite.Layout
import fn.bsFinishWrite.Stack
import fn.bsW.Proof

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Bridge
open Bzip2.Bridge.Fn.bsW (cur zbk topByte)

private theorem signed (l : Int) (hl : -7 ≤ l) (hu : l ≤ 32) :
    (BitVec.ofInt 32 l).toInt = l := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega

private theorem positive (l : Int) (hl : -7 ≤ l) (hu : l ≤ 32) :
    BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 l) = decide (0 < l) := by
  rw [BitVec.slt_eq_decide, signed l hl hu]
  rfl

private theorem sub_safe (l : Int) (hl : 1 ≤ l) (hu : l ≤ 32) :
    BitVec.ssubOverflow (BitVec.ofInt 32 l) (8 : BitVec 32) = false := by
  simp [BitVec.ssubOverflow, signed l (by omega) hu]
  omega

private theorem sub_eight (l : Int) :
    BitVec.ofInt 32 l - (8 : BitVec 32) = BitVec.ofInt 32 (l - 8) := by
  rw [show l - 8 = l + (-8) by omega, BitVec.ofInt_add]
  have h : BitVec.ofInt 32 (-8) = -(8 : BitVec 32) := by decide
  rw [h]
  simp only [sub_eq_add_neg]

section
variable {m : Mem} {sb so zb zo : Nat} {os oz : Obj} {Z : List UInt8}
  {buff : BitVec 32} {live : Nat}
variable (E : Env)

/-- The loop consumes one or two blocks per emitted byte, then the return block. -/
theorem loop_safe (h : Hyps m sb so zb zo os oz Z buff live) :
    ∀ (t : Nat) (d : List UInt8) (b : BitVec 32) (l : Int),
      ((8 * t : Nat) : Int) - 7 ≤ l → l ≤ ((8 * t : Nat) : Int) → l ≤ 32 →
      Z.length ≤ d.length → d.length + t = Z.length + emitted live →
      ∃ k m', ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb1 (.mem sb so))).run
          (cur m sb so os zb oz (BitVec.ofNat 32 d.length) b (BitVec.ofInt 32 l)
            (zbk oz.bytes zo Z.length d)) = .ok ((), m') := by
  intro t
  induction t with
  | zero =>
    intro d b l hl hu h32 hd hc
    refine ⟨2, cur m sb so os zb oz (BitVec.ofNat 32 d.length) b (BitVec.ofInt 32 l)
      (zbk oz.bytes zo Z.length d), fun fuel => ?_⟩
    rw [show fuel + 2 = fuel + 1 + 1 by omega, run_step_succ]
    simp only [bits_simp, Bits.run_branch, run_bind, step, bb1,
      bsW.gep_s h.layout 644 (by norm_num) (by norm_num), bsW.load_live h.layout,
      positive l hl h32, show decide (0 < l) = false by simp; omega,
      Bool.false_eq_true, ↓reduceIte, run_pure, run_step_succ, bb24]
  | succ t ih =>
    intro d b l hl hu h32 hd hc
    have hp : 1 ≤ l := by omega
    have hlen : d.length + 1 < 2 ^ 31 := by have := h.count; omega
    obtain ⟨k, m', hk⟩ := ih (d ++ [topByte b]) (b <<< (8 : Nat)) (l - 8)
      (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)
    refine ⟨k + 2, m', fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega, run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, run_bind, step, bb1,
      bsW.gep_s h.layout 644 (by norm_num) (by norm_num), bsW.load_live h.layout,
      positive l (by omega) h32, show decide (0 < l) = true by simp; omega,
      ↓reduceIte, run_pure, run_step_succ, bb4,
      bsW.gep_s h.layout 640 (by norm_num) (by norm_num), bsW.load_buff h.layout,
      run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
      bsW.gep_s h.layout 80 (by norm_num) (by norm_num), bsW.loadPtr_zbits h.layout,
      bsW.gep_s h.layout 116 (by norm_num) (by norm_num), bsW.load_numZ h.layout,
      gep_z h d.length (by have := h.count; omega),
      show (24 : BitVec 32).toNat = 24 from rfl,
      store_z h d hd (by have := h.count; omega),
      run_add_nsw (by rw [bsW.saddOverflow_one d.length hlen]; simp),
      bsW.ofNat_add_one32, bsW.store_numZ h.layout,
      run_shl (a := b) (b := (8 : BitVec 32)) (by decide),
      show (8 : BitVec 32).toNat = 8 from rfl,
      bsW.store_buff h.layout,
      run_sub_nsw (by rw [sub_safe l hp h32]; simp),
      sub_eight, bsW.store_live h.layout]
    simpa only [List.length_append, List.length_singleton, Nat.add_one, Nat.cast_add,
      Nat.cast_one] using hk fuel

end

/-- With a valid writer and room for its final byte, the lifted C returns without UB. -/
theorem bsFinishWrite_safe {m : Mem} {sb so zb zo : Nat} {os oz : Obj}
    {Z : List UInt8} {buff : BitVec 32} {live : Nat} (E : Env)
    (h : Hyps m sb so zb zo os oz Z buff live) (_hs : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (.mem sb so)).run m = .ok (r, m') := by
  have hlo : ((8 * emitted live : Nat) : Int) - 7 ≤ (live : Int) := by
    unfold emitted
    omega
  have hhi : (live : Int) ≤ ((8 * emitted live : Nat) : Int) := by
    unfold emitted
    omega
  obtain ⟨k, m', hk⟩ := loop_safe E h (emitted live) Z buff live hlo hhi
    (by exact_mod_cast h.layout.live_le) le_rfl (by omega)
  refine ⟨k + 1, fun fuel => ⟨(), m', ?_⟩⟩
  rw [show fuel + (k + 1) = fuel + k + 1 by omega]
  unfold lifted
  rw [run_step_succ]
  simp only [step, bb, run_pure]
  rw [← bsW.cur_start h.layout]
  simpa only [BitVec.ofInt_natCast] using hk fuel

end Bzip2.Bridge.Fn.bsFinishWrite
