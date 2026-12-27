import fn.BZ2_bzopen.Spec
import fn.BZ2_bzopen.Stack
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.BZ2_bzopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Bridge.Fn.bzopen_or_bzdopen (Pre Post text)
open Bzip2.Oracle.Stdio (bzopen)

/-- The single block forwards the path and mode, the fixed descriptor -1, and open mode 0. -/
theorem BZ2_bzopen_refines (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok (fun m n => some (place m n)))
    (a : Args) (hcallee : bzopen_or_bzdopen.Spec (a.mode.getD []).length E
      (E.call "bzopen_or_bzdopen")) (m : Mem)
    (hs : StackRoom E m 5040) (pre : Pre E L ok place m a.inner) :
    ∃ p m', (∃ k, ∀ fuel, (lifted E (fuel + k) a.pathPtr a.modePtr).run m = .ok (p, m')) ∧
      Post E L m a.inner (bzopen a.host (a.path.map text) (a.mode.map text) a.alloc) p m' := by
  obtain ⟨p, m', run, post⟩ := hcallee L ok place (.of_contract hc) heap m a.inner
    (by simp [Args.inner]) hs pre
  refine ⟨p, m', ⟨1, fun fuel => ?_⟩, ?_⟩
  · have call : (E.call "bzopen_or_bzdopen" [.ptr a.pathPtr,
        .int 32 (Bits.ofBitVec (BitVec.ofInt 32 (-1))), .ptr a.modePtr,
        .int 32 (Bits.ofBitVec (0 : BitVec 32))]).run m = .ok (.ptr p, m') := by
        simpa [bzopen_or_bzdopen.Args.vals, Args.inner] using run
    simp only [lifted, run_step_succ, step, bb, run_bind]
    rw [call]
    rfl
  · simpa [bzopen, Args.inner] using post

/-- Every call covered by the file and allocator contracts returns. -/
theorem BZ2_bzopen_safe (E : Env) (L : Lib) (hc : Contract E L)
    (ok : Mem → Nat → Bool) (place : Mem → Nat → Nat)
    (heap : BZ2_bzWriteOpen.Heap E ok (fun m n => some (place m n)))
    (a : Args) (hcallee : bzopen_or_bzdopen.Spec (a.mode.getD []).length E
      (E.call "bzopen_or_bzdopen")) (m : Mem)
    (hs : StackRoom E m 5040) (pre : Pre E L ok place m a.inner) :
    ∃ k, ∀ fuel, ∃ p m', (lifted E (fuel + k) a.pathPtr a.modePtr).run m = .ok (p, m') := by
  obtain ⟨p, m', ⟨k, run⟩, _⟩ := BZ2_bzopen_refines E L hc ok place heap a hcallee m hs pre
  exact ⟨k, fun fuel => ⟨p, m', run fuel⟩⟩

/-- A call of the lifted wrapper satisfies the public contract when the inner call does. -/
theorem entry_spec (E : Env) (n fuel : Nat) (hfuel : 0 < fuel)
    (hcallee : bzopen_or_bzdopen.Spec n E (E.call "bzopen_or_bzdopen")) :
    Spec n E (entry E fuel) := by
  intro L ok place hc heap m a hn hs pre
  obtain ⟨p, m', run, post⟩ := hcallee L ok place hc heap m a.inner
    (by simpa [Args.inner] using hn) hs pre
  refine ⟨p, m', ?_, ?_⟩
  · cases fuel with
    | zero => omega
    | succ fuel =>
      have call : (E.call "bzopen_or_bzdopen" [.ptr a.pathPtr,
          .int 32 (Bits.ofBitVec (BitVec.ofInt 32 (-1))), .ptr a.modePtr,
          .int 32 (Bits.ofBitVec (0 : BitVec 32))]).run m = .ok (.ptr p, m') := by
        simpa [bzopen_or_bzdopen.Args.vals, Args.inner] using run
      simp only [entry, Args.vals, Val.asPtr, pure_bind, run_bind]
      simp only [lifted, run_step_succ, step, bb, run_bind]
      rw [call]
      rfl
  · simpa [bzopen, Args.inner] using post

end Bzip2.Bridge.Fn.BZ2_bzopen
