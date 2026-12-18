import Bzip2.Bridge.Proofs.Ops
import fn.myfeof.Lifted
import fn.myfeof.Spec

/-!
# Safety and termination of `myfeof` (`bzlib.c:906-912`)

The lifted comparison uses the 32-bit value -1 for EOF. On that path the entry block
jumps straight to the return block. The other path spends one more block calling
`ungetc` and returns false even if that call reports EOF.
-/

namespace Bzip2.Bridge.Fn.myfeof

open Bzip2.Bridge

/-- Three blocks suffice on both paths. The result and final memory are independent of
the extra fuel. -/
theorem myfeof_returns (E : Env) (m : Mem) (f : Ptr) (hc : Callees E f m)
    (_hroom : StackRoom E m 0) :
    ∃ r m', Post E f m r m' ∧ ∀ fuel, (lifted E (fuel + 3) f).run m = .ok (r, m') := by
  obtain ⟨x, m₁, hm, hget, hput⟩ := hc
  have heq : Bits.eq x (Bits.ofBitVec (BitVec.ofInt 32 (-1))) =
      Bits.ofBool (x.val == BitVec.ofInt 32 (-1)) := by
    simp [Bits.eq, Bits.icmp, hm]
  by_cases heof : x.val = BitVec.ofInt 32 (-1)
  · refine ⟨1, m₁, ⟨x, hm, .inl ⟨rfl, heof, hget⟩⟩, fun fuel => ?_⟩
    simp only [lifted, Step.run, step, bb, run_bind, hget, Val.asInt, ↓reduceDIte, run_pure,
      heq, Bits.run_branch, beq_iff_eq, heof, ↓reduceIte]
    rfl
  · obtain ⟨u, m₂, hu⟩ := hput heof
    refine ⟨0, m₂, ⟨x, hm, .inr ⟨rfl, heof, m₁, u, hget, hu⟩⟩, fun fuel => ?_⟩
    simp only [lifted, Step.run, step, bb, bb3, run_bind, run_pure, hget,
      Val.asInt, ↓reduceDIte, heq, Bits.run_branch, beq_iff_eq, heof, ↓reduceIte, hu]
    rfl

/-- L1 safety and termination for any stream and memory satisfying the stdio assumptions. -/
theorem myfeof_safe (E : Env) (m : Mem) (f : Ptr) (hc : Callees E f m)
    (hroom : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) f).run m = .ok (r, m') := by
  obtain ⟨r, m', _, hrun⟩ := myfeof_returns E m f hc hroom
  exact ⟨3, fun fuel => ⟨r, m', hrun fuel⟩⟩

/-- The lifted entry point meets the caller's specification with at least three blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E (entry E fuel) := by
  intro f m hroom hc
  obtain ⟨r, m', hpost, hrun⟩ := myfeof_returns E m f hc hroom
  refine ⟨r, m', ?_, hpost⟩
  rw [← Nat.sub_add_cancel hfuel]
  simp only [entry, Val.asPtr, pure_bind, StateT.run_bind, hrun]
  rfl

end Bzip2.Bridge.Fn.myfeof
