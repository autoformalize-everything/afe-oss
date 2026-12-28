import fn.BZ2_bzread.Ended

/-!
# The return after `BZ2_bzRead`

This is the second basic block of `BZ2_bzread` (`bzlib.c:1485-1490`).
The call's result and its write to the local `bzerr` are kept explicit so this
lemma can be used with `BZ2_bzRead.Spec` for every return code.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge

/-- The wrapper returns the count for `BZ_OK` or `BZ_STREAM_END`, and -1
for every other defined error code. -/
theorem called_block (E : Env) (m m' : Mem) (b : Ptr) (buf : Ptr)
    (len : Bits 32) (i : Nat) (o : Obj) (n c : BitVec 32)
    (hc : (E.call "BZ2_bzRead" [.ptr (.mem i 0), .ptr b, .ptr buf, .int 32 len]).run m =
      .ok (.int 32 (Bits.ofBitVec n), m'))
    (hm : m'[i]? = some o) (hl : o.live = true) (hz : 4 ≤ o.bytes.size)
    (hd : decode 32 (readBytes o.bytes 0 4) = some c) :
    (bb8 E b buf len (.mem i 0)).run m =
      .ok (.jump (.bb17 (Bits.ofBitVec
        (if (c == 0 || c == 4) then n else BitVec.ofInt 32 (-1)))), m') := by
  have hr : (load 32 (.mem i 0) 4).run m' = .ok (Bits.ofBitVec c, m') :=
    run_load hm hl (by omega) (by omega) (by decide) hd
  simp only [bb8, run_bind, hc, Val.asInt, ↓reduceDIte, run_pure, hr, bits_simp]
  cases h0 : c == 0 <;> cases h4 : c == 4 <;>
    simp_all [Bits.run_select_bits, Bits.phi_ofBitVec]

/-- When `lastErr` is not `BZ_STREAM_END`, the wrapper calls `BZ2_bzRead`. -/
theorem initial_call (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : Bits 32) (c : BitVec 32) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some c) (hne : c ≠ 4) :
    (bb E (.mem b 0) buf len).run m =
      .ok (.jump (.bb8 (.mem b 0) buf len (.mem m.size 0)),
        m.push (slot E m)) := by
  have hb : b < m.size := (Array.getElem?_eq_some_iff.mp hm).1
  have hg : (m.push (slot E m))[b]? = some o := by
    rw [Array.getElem?_push, ite_eq_right (by omega), hm]
  have hp : (gep (.mem b 0) [5096]).run (m.push (slot E m)) =
      .ok (.mem b (0 + [5096].sum), m.push (slot E m)) :=
    run_gep hg hl (by simp [inbounds]; omega)
  have hr : (load 32 (.mem b 5096) 8).run (m.push (slot E m)) =
      .ok (Bits.ofBitVec c, m.push (slot E m)) :=
    run_load hg hl (by omega) (by omega) (by decide) hd
  have ha : Mem.stackUse m + Mem.reserve 4 ≤ E.stack := by
    unfold StackRoom at hs
    have : Mem.reserve 4 = 16 := by decide
    omega
  unfold bb
  rw [run_bind, run_alloca E 4 m ha]
  simp only [slot] at hp hr
  norm_num [List.sum] at hp
  simp only [run_bind, hp, hr, bits_simp, Bits.run_branch]
  split_ifs with h
  · exact (hne (by simpa using h)).elim
  · rfl

/-- A complete lifted call, given the callee's defined count and error slot.
The memory after return is exactly the callee's memory with local stack objects
made dead. -/
theorem called_run (E : Env) (m m' : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : BitVec 32) (before n c : BitVec 32)
    (errObj : Obj) (hm : m[b]? = some o) (hl : o.live = true)
    (hz : 5100 ≤ o.bytes.size) (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some before)
    (hne : before ≠ 4)
    (hc : (E.call "BZ2_bzRead" [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
      .int 32 (Bits.ofBitVec len)]).run (m.push (slot E m)) =
        .ok (.int 32 (Bits.ofBitVec n), m'))
    (hm' : m'[m.size]? = some errObj) (hl' : errObj.live = true)
    (hz' : 4 ≤ errObj.bytes.size)
    (hd' : decode 32 (readBytes errObj.bytes 0 4) = some c) :
    ∀ fuel, (lifted E (fuel + 3) (.mem b 0) buf (Bits.ofBitVec len)).run m =
      .ok (Bits.ofBitVec (if c == 0 || c == 4 then n else BitVec.ofInt 32 (-1)),
        killStack m.size m') := by
  intro fuel
  have hstart := initial_call E m b o buf (Bits.ofBitVec len) before hm hl hz hs hd hne
  have hcall := called_block E (m.push (slot E m)) m' (.mem b 0) buf
    (Bits.ofBitVec len) m.size errObj n c hc hm' hl' hz' hd'
  have hrun : (Step.run (step E) (fuel + 3)
      (.bb (.mem b 0) buf (Bits.ofBitVec len))).run m =
      .ok (Bits.ofBitVec (if c == 0 || c == 4 then n else BitVec.ofInt 32 (-1)), m') := by
    rw [show fuel + 3 = (fuel + 2) + 1 by omega, run_step_succ]
    simp only [step, hstart]
    rw [show fuel + 2 = (fuel + 1) + 1 by omega, run_step_succ]
    simp only [step, hcall]
    rw [run_step_succ]
    simp only [step, bb17, run_pure]
  exact run_frame _ _ _ _ hrun

end Bzip2.Bridge.Fn.BZ2_bzread
