import fn.copy_output_until_stop.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
The first exit of `copy_output_until_stop` (`bzlib.c:340-341`): if `avail_out` is zero,
the function returns false before reading or changing the output state. This is one branch
of the caller-facing contract; the copying loop still needs a proof.
-/

namespace Bzip2.Bridge.Fn.copy_output_until_stop

open Bzip2.Bridge

/-- The two objects and the field read on the no-space path. Offsets are from the lifted IR. -/
structure NoSpace (m : Mem) (sb so tb tOff : Nat) (os ot : Obj) : Prop where
  state_obj : m[sb]? = some os
  state_live : os.live = true
  state_fit : so + 8 ≤ os.bytes.size
  state_align : so % 8 = 0
  stream_ptr : decodePtr (readBytes os.bytes so 8) = some (.mem tb (tOff : Int))
  stream_obj : m[tb]? = some ot
  stream_live : ot.live = true
  stream_fit : tOff + 36 ≤ ot.bytes.size
  stream_align : tOff % 8 = 0
  avail_zero : decode 32 (readBytes ot.bytes (tOff + 32) 4) = some (0 : BitVec 32)

/-- With no output space, three blocks return false and leave every object unchanged. -/
theorem no_space_returns (E : Env) (m : Mem) (sb so tb tOff : Nat) (os ot : Obj)
    (_hs : StackRoom E m 0) (h : NoSpace m sb so tb tOff os ot) (fuel : Nat) :
    (lifted E (fuel + 3) (.mem sb (so : Int))).run m =
      .ok ((0 : BitVec 8), m) := by
  have g0 : (gep (.mem sb (so : Int)) []).run m = .ok (.mem sb (so : Int), m) := by
    simpa using (run_gep h.state_obj h.state_live (by
      have hf := h.state_fit
      simp [inbounds]; omega : inbounds os.bytes.size (so : Int) [] = true))
  have l0 : (loadPtr (.mem sb (so : Int)) 8).run m =
      .ok (.mem tb (tOff : Int), m) := by
    apply run_loadPtr h.state_obj h.state_live (by omega) (by
      have hf := h.state_fit; omega) (by
      have ha := h.state_align; omega)
    simpa using h.stream_ptr
  have g1 : (gep (.mem tb (tOff : Int)) [32]).run m =
      .ok (.mem tb ((tOff + 32 : Nat) : Int), m) := by
    simpa using (run_gep h.stream_obj h.stream_live (by
      have hf := h.stream_fit
      simp [inbounds]; omega : inbounds ot.bytes.size (tOff : Int) [32] = true))
  have l1 : (load 32 (.mem tb ((tOff + 32 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (0 : BitVec 32), m) := by
    apply run_load h.stream_obj h.stream_live (by omega) (by
      have hf := h.stream_fit; omega) (by
      have ha := h.stream_align; omega)
    simpa only [Int.toNat_natCast, Nat.reduceDiv] using h.avail_zero
  rw [show fuel + 3 = fuel + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb1, bb56, run_bind, run_pure,
    g0, l0, g1, l1, bits_simp, Bits.run_branch]
  rfl

/-- The second exit reads `state_out_pos` and `numZ`, without writing either. -/
structure BlockDone (m : Mem) (sb so tb tOff : Nat) (os ot : Obj)
    (avail pos numZ : BitVec 32) : Prop where
  state_obj : m[sb]? = some os
  state_live : os.live = true
  state_fit : so + 124 ≤ os.bytes.size
  state_align : so % 8 = 0
  stream_ptr : decodePtr (readBytes os.bytes so 8) = some (.mem tb (tOff : Int))
  stream_obj : m[tb]? = some ot
  stream_live : ot.live = true
  stream_fit : tOff + 36 ≤ ot.bytes.size
  stream_align : tOff % 8 = 0
  avail_read : decode 32 (readBytes ot.bytes (tOff + 32) 4) = some avail
  avail_nonzero : avail ≠ 0
  pos_read : decode 32 (readBytes os.bytes (so + 120) 4) = some pos
  numZ_read : decode 32 (readBytes os.bytes (so + 116) 4) = some numZ
  finished : BitVec.sle numZ pos = true

/-- With a finished block and available output space, four blocks return false unchanged. -/
theorem block_done_returns (E : Env) (m : Mem) (sb so tb tOff : Nat) (os ot : Obj)
    (avail pos numZ : BitVec 32) (_hs : StackRoom E m 0)
    (h : BlockDone m sb so tb tOff os ot avail pos numZ) (fuel : Nat) :
    (lifted E (fuel + 4) (.mem sb (so : Int))).run m =
      .ok ((0 : BitVec 8), m) := by
  have g0 : (gep (.mem sb (so : Int)) []).run m = .ok (.mem sb (so : Int), m) := by
    simpa using (run_gep h.state_obj h.state_live (by
      have hf := h.state_fit
      simp [inbounds]; omega : inbounds os.bytes.size (so : Int) [] = true))
  have l0 : (loadPtr (.mem sb (so : Int)) 8).run m =
      .ok (.mem tb (tOff : Int), m) := by
    apply run_loadPtr h.state_obj h.state_live (by omega) (by
      have hf := h.state_fit; omega) (by
      have ha := h.state_align; omega)
    simpa using h.stream_ptr
  have g1 : (gep (.mem tb (tOff : Int)) [32]).run m =
      .ok (.mem tb ((tOff + 32 : Nat) : Int), m) := by
    simpa using (run_gep h.stream_obj h.stream_live (by
      have hf := h.stream_fit
      simp [inbounds]; omega : inbounds ot.bytes.size (tOff : Int) [32] = true))
  have l1 : (load 32 (.mem tb ((tOff + 32 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec avail, m) := by
    apply run_load h.stream_obj h.stream_live (by omega) (by
      have hf := h.stream_fit; omega) (by
      have ha := h.stream_align; omega)
    simpa only [Int.toNat_natCast, Nat.reduceDiv] using h.avail_read
  have gp : (gep (.mem sb (so : Int)) [120]).run m =
      .ok (.mem sb ((so + 120 : Nat) : Int), m) := by
    simpa using (run_gep h.state_obj h.state_live (by
      have hf := h.state_fit
      simp [inbounds]; omega : inbounds os.bytes.size (so : Int) [120] = true))
  have lp : (load 32 (.mem sb ((so + 120 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec pos, m) := by
    apply run_load h.state_obj h.state_live (by omega) (by
      have hf := h.state_fit; omega) (by
      have ha := h.state_align; omega)
    simpa only [Int.toNat_natCast, Nat.reduceDiv] using h.pos_read
  have gn : (gep (.mem sb (so : Int)) [116]).run m =
      .ok (.mem sb ((so + 116 : Nat) : Int), m) := by
    simpa using (run_gep h.state_obj h.state_live (by
      have hf := h.state_fit
      simp [inbounds]; omega : inbounds os.bytes.size (so : Int) [116] = true))
  have ln : (load 32 (.mem sb ((so + 116 : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec numZ, m) := by
    apply run_load h.state_obj h.state_live (by omega) (by
      have hf := h.state_fit; omega) (by
      have ha := h.state_align; omega)
    simpa only [Int.toNat_natCast, Nat.reduceDiv] using h.numZ_read
  have havail : (avail == (0 : BitVec 32)) = false := by
    rw [beq_eq_false_iff_ne]
    exact h.avail_nonzero
  rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb1, run_bind, run_pure,
    g0, l0, g1, l1, bits_simp, Bits.run_branch, havail, Bool.false_eq_true, ↓reduceIte]
  simp only [bb7, run_bind, run_pure, gp, lp, gn, ln,
    bits_simp, Bits.run_branch, h.finished, ↓reduceIte, bb56]

end Bzip2.Bridge.Fn.copy_output_until_stop
