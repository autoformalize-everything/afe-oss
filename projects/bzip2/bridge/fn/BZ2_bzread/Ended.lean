import fn.BZ2_bzread.Stack
import Bzip2.Bridge.Proofs.Ops

/-!
# The return after `BZ_STREAM_END`

This is the branch at `bzlib.c:1484`. The wrapper does not call `BZ2_bzRead`
again, and returns zero with the caller's memory unchanged apart from the dead
local `bzerr` object.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge

/-- The allocated local error slot. -/
def slot (E : Env) (m : Mem) : Obj :=
  { bytes := Array.replicate 4 .undef, kind := .stack,
    addr := some (E.stackPlace m 4) }

/-- The entry block takes its stream-end branch when `lastErr` is 4. -/
theorem ended_block (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : Bits 32) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some (4 : BitVec 32)) :
    (bb E (.mem b 0) buf len).run m =
      .ok (.jump (.bb17 (Bits.ofBitVec (0 : BitVec 32))), m.push (slot E m)) := by
  have hb : b < m.size := (Array.getElem?_eq_some_iff.mp hm).1
  have hg : (m.push (slot E m))[b]? = some o := by
    rw [Array.getElem?_push, ite_eq_right (by omega), hm]
  have hp : (gep (.mem b 0) [5096]).run (m.push (slot E m)) =
      .ok (.mem b (0 + [5096].sum), m.push (slot E m)) :=
    run_gep hg hl (by simp [inbounds]; omega)
  have hr : (load 32 (.mem b 5096) 8).run (m.push (slot E m)) =
      .ok (Bits.ofBitVec (4 : BitVec 32), m.push (slot E m)) := by
    exact run_load hg hl (by omega) (by omega) (by decide) hd
  have ha : Mem.stackUse m + Mem.reserve 4 ≤ E.stack := by
    unfold StackRoom at hs
    have : Mem.reserve 4 = 16 := by decide
    omega
  unfold bb
  rw [run_bind, run_alloca E 4 m ha]
  simp only [slot] at hp hr
  norm_num [List.sum] at hp
  simp only [run_bind, hp, hr, bits_simp, Bits.run_branch]
  simp [slot]
  rfl

/-- With a defined stream-end code, the lifted function returns zero without a
callee call. The only new memory is the dead local error slot. -/
theorem ended_run (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : Bits 32) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some (4 : BitVec 32)) :
    ∀ fuel, (lifted E (fuel + 2) (.mem b 0) buf len).run m =
      .ok (Bits.ofBitVec (0 : BitVec 32), killStack m.size (m.push (slot E m))) := by
  intro fuel
  have hbb := ended_block E m b o buf len hm hl hz hs hd
  have hrun : (Step.run (step E) (fuel + 2) (.bb (.mem b 0) buf len)).run m =
      .ok (Bits.ofBitVec (0 : BitVec 32), m.push (slot E m)) := by
    rw [show fuel + 2 = (fuel + 1) + 1 by omega, run_step_succ]
    simp only [step, hbb]
    rw [run_step_succ]
    simp only [step, bb17, run_pure]
  exact run_frame _ _ _ _ hrun

end Bzip2.Bridge.Fn.BZ2_bzread
