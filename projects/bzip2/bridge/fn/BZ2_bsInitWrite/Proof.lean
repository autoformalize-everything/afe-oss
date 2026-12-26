import fn.BZ2_bsInitWrite.Spec
import Bzip2.Bridge.Proofs.Ops

/-! `BZ2_bsInitWrite` (`compress.c:37-41`) stores zero to `bsLive` and `bsBuff`.
It does not inspect their old values or any other field. -/

namespace Bzip2.Bridge.Fn.BZ2_bsInitWrite

open Bzip2.Bridge

private theorem set_twice {α : Type} (a : Array α) (i : Nat) (x y : α) :
    (a.set! i x).set! i y = a.set! i y := by
  simp [Array.set!]

private theorem at_after_first {m : Mem} {sb so : Nat} {os : Obj}
    (h : Writable m sb so os) :
    (m.set! sb { os with bytes :=
      (writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32))) })[sb]? =
      some { os with bytes := writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32)) } := by
  have hb := bsW.lt_size_of_get? h.object_at
  simp [Array.set!, hb]

/-- Both stores succeed and only their four-byte ranges change. One block of fuel suffices. -/
theorem bsInitWrite_returns (E : Env) (m : Mem) (sb so : Nat) (os : Obj)
    (_hs : StackRoom E m 0) (h : Writable m sb so os) (fuel : Nat) :
    (lifted E (fuel + 1) (.mem sb (so : Int))).run m =
      .ok ((), after m sb so os) := by
  have hf := h.fits
  have g1 : (gep (.mem sb (so : Int)) [644]).run m =
      .ok (.mem sb ((so : Int) + 644), m) := by
    simpa using (run_gep h.object_at h.live (by simp [inbounds]; omega :
      inbounds os.bytes.size (so : Int) [644] = true))
  have s1' := run_store h.object_at h.live h.writable (by omega)
    (by have := h.fits; omega) (by have := h.aligned; omega)
      (v := (0 : BitVec 32)) (o := (so + 644 : Int)) (align := 4)
  have s1 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem sb ((so : Int) + 644)) 4).run m =
      .ok ((), m.set! sb { os with bytes :=
        (writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32))) }) := by
    simpa only [show ((so : Int) + 644).toNat = so + 644 by omega] using s1'
  have g2 : (gep (.mem sb (so : Int)) [640]).run
      (m.set! sb { os with bytes := (writeBytes os.bytes (so + 644)
        (encode 32 (0 : BitVec 32))) }) =
      .ok (.mem sb ((so : Int) + 640),
        m.set! sb { os with bytes := (writeBytes os.bytes (so + 644)
          (encode 32 (0 : BitVec 32))) }) := by
    simpa using (run_gep (at_after_first h) h.live (by
    simp [inbounds, bsW.writeBytes_size]; omega :
    inbounds (writeBytes os.bytes (so + 644) (encode 32 (0 : BitVec 32))).size
      (so : Int) [640] = true))
  have s2' := run_store (at_after_first h) h.live h.writable (by omega)
    (by rw [bsW.writeBytes_size]; have := h.fits; omega)
    (by have := h.aligned; omega)
      (v := (0 : BitVec 32)) (o := (so + 640 : Int)) (align := 8)
  have s2 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem sb ((so : Int) + 640)) 8).run
      (m.set! sb { os with bytes := (writeBytes os.bytes (so + 644)
        (encode 32 (0 : BitVec 32))) }) = .ok ((), after m sb so os) := by
    simpa only [show ((so : Int) + 640).toNat = so + 640 by omega, after,
      set_twice] using s2'
  simp only [lifted, run_step_succ, step, bb, run_bind, g1, s1, g2, s2, run_pure,
    after]

/-- L1: the initializer returns without UB for every writable EState. -/
theorem bsInitWrite_safe (E : Env) (m : Mem) (sb so : Nat) (os : Obj)
    (hs : StackRoom E m 0) (h : Writable m sb so os) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (.mem sb (so : Int))).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨(), after m sb so os, bsInitWrite_returns E m sb so os hs h fuel⟩⟩

/-- With one block or more, the call entry meets the exact-memory spec. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs ⟨sb, so, os, rfl, h⟩
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  refine ⟨.void, after m sb so os, ?_, ?_⟩
  · simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind,
      bsInitWrite_returns E m sb so os hs h n, run_pure]
  · intro sb' so' os' hargs h'
    have hr : (entry E (n + 1) (callArgs sb' so')).run m =
        .ok (.void, after m sb' so' os') := by
      simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind,
        bsInitWrite_returns E m sb' so' os' hs h' n, run_pure]
    rw [← hargs] at hr
    have hr0 : (entry E (n + 1) (callArgs sb so)).run m =
        .ok (.void, after m sb so os) := by
      simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind,
        bsInitWrite_returns E m sb so os hs h n, run_pure]
    rw [hr0] at hr
    have he := Except.ok.inj hr
    exact ⟨rfl, (Prod.mk.inj he).2⟩

end Bzip2.Bridge.Fn.BZ2_bsInitWrite
