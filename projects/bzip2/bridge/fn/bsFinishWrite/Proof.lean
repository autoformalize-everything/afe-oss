import fn.bsFinishWrite.Layout
import fn.bsFinishWrite.Finish
import fn.bsFinishWrite.Stack
import fn.bsW.Proof

namespace Bzip2.Bridge.Fn.bsFinishWrite

open Bzip2.Bridge
open Bzip2.Bridge.Fn.bsW (cur zbk est topByte topBytes)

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

/-- The loop `while (s->bsLive > 0) { ... }` (`compress.c:48-53`): from its head `bb1` with
`numZ = d.length`, `bsBuff = b` and `bsLive = l`, where `zbits` holds `d` from `Z.length` on and
`t = ceil(l / 8)` bytes are left to emit, the run returns in `2 * t + 2` blocks, having moved
the `t` top bytes of `b` to `zbits[d.length ..]` (`topBytes b t`), shifted `b` left by `8 t`
and left `l - 8 t` (from -7 to 0) in `bsLive`. -/
theorem loop (h : Hyps m sb so zb zo os oz Z buff live) :
    ∀ (t : Nat) (d : List UInt8) (b : BitVec 32) (l : Int),
      ((8 * t : Nat) : Int) - 7 ≤ l → l ≤ ((8 * t : Nat) : Int) → l ≤ 32 →
      Z.length ≤ d.length → d.length + t = Z.length + emitted live → ∀ fuel,
        (Step.run (step E) (fuel + (2 * t + 2)) (.bb1 (.mem sb so))).run
          (cur m sb so os zb oz (BitVec.ofNat 32 d.length) b (BitVec.ofInt 32 l)
            (zbk oz.bytes zo Z.length d)) =
        .ok ((), cur m sb so os zb oz (BitVec.ofNat 32 (d.length + t)) (b <<< (8 * t))
          (BitVec.ofInt 32 (l - ((8 * t : Nat) : Int)))
          (zbk oz.bytes zo Z.length (d ++ topBytes b t))) := by
  intro t
  induction t with
  | zero =>
    intro d b l hl hu h32 hd hc fuel
    rw [show d.length + 0 = d.length from rfl, Nat.mul_zero, BitVec.shiftLeft_zero,
      Nat.cast_zero, sub_zero, topBytes, List.append_nil,
      show fuel + (2 * 0 + 2) = fuel + 1 + 1 by rfl, run_step_succ]
    simp only [bits_simp, Bits.run_branch, run_bind, step, bb1,
      bsW.gep_s h.layout 644 (by norm_num) (by norm_num), bsW.load_live h.layout,
      positive l hl h32, show decide (0 < l) = false by simp; omega,
      Bool.false_eq_true, ↓reduceIte, run_pure, run_step_succ, bb24]
  | succ t ih =>
    intro d b l hl hu h32 hd hc fuel
    have hp : 1 ≤ l := by omega
    have hlen : d.length + 1 < 2 ^ 31 := by have := h.count; omega
    have e := ih (d ++ [topByte b]) (b <<< (8 : Nat)) (l - 8)
      (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega) fuel
    rw [List.length_append, List.length_singleton, bsW.topBytes_succ, bsW.shiftLeft_eight,
      show d.length + 1 + t = d.length + (t + 1) by omega,
      show l - 8 - ((8 * t : Nat) : Int) = l - ((8 * (t + 1) : Nat) : Int) by push_cast; ring] at e
    rw [show fuel + (2 * (t + 1) + 2) = fuel + (2 * t + 2) + 1 + 1 by ring, run_step_succ]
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
    exact e

/-- The run, block by block: the entry block, then the loop (`loop`, `2 * emitted live + 2`
blocks, the return block included). -/
theorem run_eq (h : Hyps m sb so zb zo os oz Z buff live) (fuel : Nat) :
    (lifted E (fuel + (2 * emitted live + 3)) (.mem sb so)).run m =
      .ok ((), cur m sb so os zb oz (BitVec.ofNat 32 (Z.length + emitted live))
        (buff <<< (8 * emitted live))
        (BitVec.ofInt 32 ((live : Int) - ((8 * emitted live : Nat) : Int)))
        (zbk oz.bytes zo Z.length (Z ++ topBytes buff (emitted live)))) := by
  have hlo : ((8 * emitted live : Nat) : Int) - 7 ≤ (live : Int) := by
    unfold emitted
    omega
  have hhi : (live : Int) ≤ ((8 * emitted live : Nat) : Int) := by
    unfold emitted
    omega
  have hk := loop E h (emitted live) Z buff live hlo hhi
    (by exact_mod_cast h.layout.live_le) le_rfl rfl fuel
  rw [BitVec.ofInt_natCast] at hk
  unfold lifted
  conv_lhs => rw [← bsW.cur_start h.layout]
  rw [show fuel + (2 * emitted live + 3) = fuel + (2 * emitted live + 2) + 1 by ring,
    run_step_succ]
  simp only [step, bb, run_pure]
  exact hk

/-- Enough fuel for every call that meets `Hyps`: `2 * emitted 32 + 3` blocks (`live ≤ 32`). -/
def fuelBound : Nat := 11

theorem k_le (h : Hyps m sb so zb zo os oz Z buff live) : 2 * emitted live + 3 ≤ fuelBound := by
  have := emitted_le live h.layout.live_le
  unfold fuelBound
  omega

end

/-- With a valid writer and room for its final byte, the lifted C returns without UB (L1). -/
theorem bsFinishWrite_safe {m : Mem} {sb so zb zo : Nat} {os oz : Obj}
    {Z : List UInt8} {buff : BitVec 32} {live : Nat} (E : Env)
    (h : Hyps m sb so zb zo os oz Z buff live) (_hs : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (.mem sb so)).run m = .ok (r, m') :=
  ⟨2 * emitted live + 3, fun fuel => ⟨(), _, run_eq E h fuel⟩⟩

/-- **`bsFinishWrite` refines the Oracle (L2).** In any `Env`, for every call
`bsFinishWrite (s)` that meets `Hyps` (`s` at byte `so` of the `EState`'s object `sb`,
`s->zbits` at byte `zo` of another object `zb`, the `EState` holding the C's bit writer: the
bytes `Z` in `zbits[0..numZ)`, `buff` in `bsBuff` and `live ≤ 32` in `bsLive`, the bits of
`buff` below its top `live` zero; room in `zbits` for `emitted live = ceil(live / 8)` more bytes,
and `numZ + emitted live < 2 ^ 31`): with `k ≤ 11` blocks of fuel, or more, the lifted C
returns without undefined behaviour and leaves the memory `m'`, given exactly: in the
`EState`, `numZ`, `bsBuff` and `bsLive` hold `Z'.length = numZ + emitted live`,
`buff <<< 8 * emitted live` and `live - 8 * emitted live` (from -7 to 0); in `zbits`'s object,
`zbits[numZ .. numZ + emitted live)` hold the `emitted live` top bytes of `buff` (`topBytes`);
every other byte of these two objects, and every other object, is unchanged. The bytes
`zbits[0..numZ)` then hold `Z'`, and `Z'` is the Oracle function
`Oracle.BitIO.BitWriter.finish` itself, applied to the Oracle's writer of the state `m` holds
(`bsW.writer`, the abstraction of `trial/oracle-map.tsv`). -/
theorem bsFinishWrite_refines {m : Mem} {sb so zb zo : Nat} {os oz : Obj}
    {Z : List UInt8} {buff : BitVec 32} {live : Nat} (E : Env)
    (h : Hyps m sb so zb zo os oz Z buff live) (_hs : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Int),
      (∀ fuel, (lifted E (fuel + k) (.mem sb so)).run m = .ok ((), m')) ∧
      Z' = (bsW.writer Z buff live).finish.data.toList ∧
      Z' = Z ++ topBytes buff (emitted live) ∧
      buff' = buff <<< (8 * emitted live) ∧
      live' = (live : Int) - ((8 * emitted live : Nat) : Int) ∧ -7 ≤ live' ∧ live' ≤ 0 ∧
      m' = (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 Z'.length) buff'
          (BitVec.ofInt 32 live')) }).set! zb { oz with bytes := zbk oz.bytes zo Z.length Z' } ∧
      ∀ i < Z'.length, (zbk oz.bytes zo Z.length Z')[zo + i]! = .val Z'[i]!.toBitVec := by
  have hl := h.layout.live_le
  refine ⟨2 * emitted live + 3, k_le h, _, Z ++ topBytes buff (emitted live), _, _,
    run_eq E h, (finish_writer Z buff live hl h.layout.buff_low).symm, rfl, rfl, rfl,
    by unfold emitted; omega, by unfold emitted; omega, ?_,
    bsW.zbk_append h.layout _ (by rw [bsW.length_topBytes]; exact h.room)⟩
  rw [List.length_append, bsW.length_topBytes]
  rfl

/-- **`bsFinishWrite` meets the Spec's bit order (L4).** With the hypotheses of
`bsFinishWrite_refines`, the lifted C returns without undefined behaviour and leaves the memory
`m'` of `bsFinishWrite_refines`, given exactly, whose bytes `zbits[0..numZ)` are `Z'`; and `Z'`,
in the Spec's bit order (`Bzip2.Spec.Format.bits`: each byte most significant bit first), is
the bits the state held before the call, the bytes `Z` followed by the top `bsLive` bits of
`bsBuff` (`bsW.cbits`), padded with zero bits to a whole byte. It chains
`bsFinishWrite_refines` with the project's `Oracle ⊑ Spec` theorem for `finish`,
`Bzip2.Proofs.Compress.Writer.bits_finish`, through `bsW.view_writer`. -/
theorem bsFinishWrite_spec {m : Mem} {sb so zb zo : Nat} {os oz : Obj}
    {Z : List UInt8} {buff : BitVec 32} {live : Nat} (E : Env)
    (h : Hyps m sb so zb zo os oz Z buff live) (hs : StackRoom E m 0) :
    ∃ k, k ≤ fuelBound ∧ ∃ (m' : Mem) (Z' : List UInt8) (buff' : BitVec 32) (live' : Int),
      (∀ fuel, (lifted E (fuel + k) (.mem sb so)).run m = .ok ((), m')) ∧
      Z' = (bsW.writer Z buff live).finish.data.toList ∧
      Z' = Z ++ topBytes buff (emitted live) ∧
      buff' = buff <<< (8 * emitted live) ∧
      live' = (live : Int) - ((8 * emitted live : Nat) : Int) ∧ -7 ≤ live' ∧ live' ≤ 0 ∧
      m' = (m.set! sb { os with bytes := (est os.bytes so (BitVec.ofNat 32 Z'.length) buff'
          (BitVec.ofInt 32 live')) }).set! zb { oz with bytes := zbk oz.bytes zo Z.length Z' } ∧
      (∀ i < Z'.length, (zbk oz.bytes zo Z.length Z')[zo + i]! = .val Z'[i]!.toBitVec) ∧
      Bzip2.Spec.Format.bits Z' =
        bsW.cbits Z buff live ++ List.replicate ((8 - live % 8) % 8) false := by
  obtain ⟨k, hk, m', Z', buff', live', hrun, hZo, hZ', hbuff', hlive', hlo, hhi, hm', hz⟩ :=
    bsFinishWrite_refines E h hs
  refine ⟨k, hk, m', Z', buff', live', hrun, hZo, hZ', hbuff', hlive', hlo, hhi, hm', hz, ?_⟩
  rw [hZo, Bzip2.Proofs.Compress.Writer.bits_finish _ (bsW.wf_writer Z buff live),
    bsW.view_writer _ _ _ h.layout.live_le, bsW.nbits_writer]

end Bzip2.Bridge.Fn.bsFinishWrite
