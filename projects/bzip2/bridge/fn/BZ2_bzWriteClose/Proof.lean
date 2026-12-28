import fn.BZ2_bzWriteClose.Spec

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (writeClose)

private theorem wide_vals (x : Args) : (wide x).vals =
    [.ptr (BZ2_bzWriteOpen.errPtr x.err), .ptr x.ptr, .int 32 x.abandon,
      .ptr (BZ2_bzWriteOpen.errPtr x.d.il), .ptr .null,
      .ptr (BZ2_bzWriteOpen.errPtr x.d.ol), .ptr .null] := by
  cases x
  rfl

private theorem call_run (E : Env) (Lb : Lib)
    (hc : BZ2_bzWriteClose64.Spec E (E.call "BZ2_bzWriteClose64"))
    (m : Mem) (x : Args) (hs : StackRoom E m 5312)
    (pre : BZ2_bzWriteClose64.Pre E Lb m (wide x))
    (hl : BZ2_bzWriteClose64.Callees E Lb) :
    ∃ m', (E.call "BZ2_bzWriteClose64"
      [.ptr (BZ2_bzWriteOpen.errPtr x.err), .ptr x.ptr, .int 32 x.abandon,
        .ptr (BZ2_bzWriteOpen.errPtr x.d.il), .ptr .null,
        .ptr (BZ2_bzWriteOpen.errPtr x.d.ol), .ptr .null]).run m = .ok (.void, m') ∧
      Post E Lb m x (writeClose x.handle (x.abandon != 0) x.alloc) m' := by
  obtain ⟨m', hr, hp⟩ := hc Lb hl m (wide x) hs pre
  refine ⟨m', ?_, Bzip2.Oracle.Stdio.writeClose64 x.handle (x.abandon != 0) x.alloc,
    hp, ?_⟩
  · simpa only [wide_vals] using hr
  rfl

/-- The wrapper returns after one basic block and carries all of the close64 postcondition.
The high counters passed to close64 are null. -/
theorem BZ2_bzWriteClose_refines (E : Env) (Lb : Lib) (hlib : Contract E Lb)
    (hc : BZ2_bzWriteClose64.Spec E (E.call "BZ2_bzWriteClose64"))
    (m : Mem) (x : Args) (hs : StackRoom E m 5312)
    (pre : BZ2_bzWriteClose64.Pre E Lb m (wide x)) :
    ∃ m', (∃ k, ∀ fuel,
      (lifted E (fuel + k) (BZ2_bzWriteOpen.errPtr x.err) x.ptr x.abandon
        (BZ2_bzWriteOpen.errPtr x.d.il) (BZ2_bzWriteOpen.errPtr x.d.ol)).run m = .ok ((), m')) ∧
      Post E Lb m x (Bzip2.Oracle.Stdio.writeClose x.handle (x.abandon != 0) x.alloc) m' := by
  obtain ⟨m', hr, hp⟩ := call_run E Lb hc m x hs pre (.of_contract hlib)
  refine ⟨m', ⟨1, fun fuel => ?_⟩, hp⟩
  simp only [lifted, run_step_succ, step, bb, run_bind, hr, run_pure]

/-- The exported caller contract follows from the close64 contract. -/
theorem entry_spec (E : Env)
    (hc : BZ2_bzWriteClose64.Spec E (E.call "BZ2_bzWriteClose64"))
    (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hl m x hs pre
  obtain ⟨m', hr, hp⟩ := call_run E Lb hc m x hs pre hl
  refine ⟨m', ?_, hp⟩
  have run : (lifted E fuel (BZ2_bzWriteOpen.errPtr x.err) x.ptr x.abandon
      (BZ2_bzWriteOpen.errPtr x.d.il) (BZ2_bzWriteOpen.errPtr x.d.ol)).run m =
      .ok ((), m') := by
    have hf : fuel = (fuel - 1) + 1 := by omega
    rw [hf]
    simp only [lifted, run_step_succ, step, bb, run_bind, hr, run_pure]
  simp only [entry, vals, Val.run_asPtr, Val.run_asInt, run_bind, run, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzWriteClose
