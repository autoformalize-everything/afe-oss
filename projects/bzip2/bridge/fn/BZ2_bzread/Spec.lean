import fn.BZ2_bzread.Proof

/-!
# What a caller may assume of BZ2_bzread

The handle points at a live lastErr word. Only when the last call did
not end the stream does the wrapper need the rest of the handle and
the buffer (Input.lean). Post (Output.lean) exposes the count, bytes,
frame and the callee's state with the local error word retired.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (bzread)

/-- Refinement on stream end, a successful read, and every error return. -/
theorem BZ2_bzread_refines (E : Env) (L : Lib) (hc : Contract E L)
    (spec : BZ2_bzRead.Spec E (E.call "BZ2_bzRead")) (m : Mem) (a : Args)
    (hs : StackRoom E m 32) (pre : Pre E L m a) :
    ∃ r out, (∀ fuel, (lifted E (fuel + 3) (.mem a.hb 0) a.buf
        (Bits.ofBitVec a.len)).run m = .ok (r, out)) ∧
      Post E L m a (bzread a.handle (a.buf != .null) a.len.toInt a.alloc) r out :=
  refines (.of_contract hc) spec hs pre

/-- Safety and termination. -/
theorem BZ2_bzread_safe (E : Env) (L : Lib) (hc : Contract E L)
    (spec : BZ2_bzRead.Spec E (E.call "BZ2_bzRead")) (m : Mem) (a : Args)
    (hs : StackRoom E m 32) (pre : Pre E L m a) :
    ∃ k, ∀ fuel, ∃ r out, (lifted E (fuel + k) (.mem a.hb 0) a.buf
      (Bits.ofBitVec a.len)).run m = .ok (r, out) := by
  obtain ⟨r, out, run, _⟩ := BZ2_bzread_refines E L hc spec m a hs pre
  exact ⟨3, fun fuel => ⟨r, out, run fuel⟩⟩

/-- The wrapper needs only the stdio clauses used by its callee. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, BZ2_bzRead.Callees E L → ∀ m a, StackRoom E m 32 → Pre E L m a →
    ∃ (r : Bits 32) (out : Mem), (call a.vals).run m = .ok (.int 32 r, out) ∧
      Post E L m a (bzread a.handle (a.buf != .null) a.len.toInt a.alloc) r out

theorem entry_spec (E : Env) (spec : BZ2_bzRead.Spec E (E.call "BZ2_bzRead"))
    (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc m a hs pre
  obtain ⟨r, out, run, post⟩ := refines hc spec hs pre
  have e := run (fuel - 3)
  rw [Nat.sub_add_cancel hfuel] at e
  refine ⟨r, out, ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e,
    run_pure]

end Bzip2.Bridge.Fn.BZ2_bzread
