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
theorem myfeof_returns (E : Env) (m : Mem) (f : Ptr) (hc : Callees E f m) :
    ∃ r m', Post E f m r m' ∧ ∀ fuel, (lifted E (fuel + 3) f).run m = .ok (r, m') := by
  obtain ⟨c, m₁, hget, hput⟩ := hc
  by_cases heof : c = BitVec.ofInt 32 (-1)
  · subst c
    refine ⟨1, m₁, .inl ⟨rfl, hget⟩, fun fuel => ?_⟩
    simp only [lifted, Step.run, step, bb, StateT.run_bind, hget, bits_simp, Bits.run_branch,
      beq_self_eq_true, ↓reduceIte]
    rfl
  · obtain ⟨u, m₂, hu⟩ := hput heof
    refine ⟨0, m₂, .inr ⟨rfl, c, m₁, u, hget, heof, hu⟩, fun fuel => ?_⟩
    change (callExt E "fgetc" [.ptr f]).run m = pure (.int 32 c, m₁) at hget
    simp only [lifted, Step.run, step, bb, bb3, StateT.run_bind, StateT.run_pure, hget,
      pure_bind, Val.asInt, ↓reduceDIte, bits_simp, Bits.run_branch, beq_iff_eq, heof, ↓reduceIte, hu]
    rfl

/-- L1 safety and termination for any stream and memory satisfying the stdio assumptions. -/
theorem myfeof_safe (E : Env) (m : Mem) (f : Ptr) (hc : Callees E f m) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) f).run m = .ok (r, m') := by
  obtain ⟨r, m', _, hrun⟩ := myfeof_returns E m f hc
  exact ⟨3, fun fuel => ⟨r, m', hrun fuel⟩⟩

/-- The lifted entry point meets the caller's specification with at least three blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 3 ≤ fuel) : Spec E (entry E fuel) := by
  intro f m hc
  obtain ⟨r, m', hpost, hrun⟩ := myfeof_returns E m f hc
  refine ⟨r, m', ?_, hpost⟩
  rw [← Nat.sub_add_cancel hfuel]
  simp only [entry, Val.asPtr, pure_bind, StateT.run_bind, hrun]
  rfl

end Bzip2.Bridge.Fn.myfeof
