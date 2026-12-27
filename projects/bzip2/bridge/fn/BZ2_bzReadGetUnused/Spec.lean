import fn.BZ2_bzReadGetUnused.Proof

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr ErrOk setErr)

/-- The proved null-handle part of the future full call specification. -/
def NullSpec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (e : Option (Nat × Nat)) (n : Nat) (unused nUnused : Ptr),
    StackRoom E m 0 → ErrOk e n m →
    (call [.ptr (errPtr e), .ptr .null, .ptr unused, .ptr nUnused]).run m =
      .ok (.void, setErr m e (BitVec.ofInt 32 (-2)))

/-- The entry point meets `NullSpec` with five blocks of fuel. -/
theorem entry_null_spec (E : Env) (fuel : Nat) (hf : 5 ≤ fuel) :
    NullSpec E (entry E fuel) := by
  intro m e n unused nUnused hs he
  obtain ⟨k, hk, run⟩ := null_handle_refines E m e n he unused nUnused hs
  have h := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hf)] at h
  simp only [entry, Val.asPtr, ↓reduceDIte, pure_bind, run_bind, h, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
