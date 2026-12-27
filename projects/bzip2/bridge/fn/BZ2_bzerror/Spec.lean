import fn.BZ2_bzerror.Proof

/-!
# What a caller may assume of `BZ2_bzerror`

`BZ2_bzerror` (`bzlib.c:1562-1569`) takes a handle and the address of an `int`. No function of the
library calls it: it is there for the library's users. `Pre` and `Post` are in `Contract.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle bzerror)
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)
open Bzip2.Bridge.Fn.BZ2_bzWriteOpen (Framed)

/-- The arguments of a call. -/
def callArgs (b : Ptr) (err : Address) : List Val := [.ptr b, .ptr err.ptr]

/-- What a caller may assume of `E.call "BZ2_bzerror"`, for every C library whose state depends on
its own memory only (`Framed`, two clauses of `Stdio.Contract`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, Framed Lb → ∀ (m : Mem) (b : Ptr) (err : Address) (h : Handle) (alloc : Alloc),
    StackRoom E m 0 → Pre E Lb b err h m →
    ∃ p m', (call (callArgs b err)).run m = .ok (.ptr p, m') ∧
      Post E Lb b err h alloc m (bzerror h alloc) p m'

/-- **`entry` meets `Spec`** in any `Env`, given one block of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hc m b err h alloc hs pre
  obtain ⟨p, m', run, post⟩ := BZ2_bzerror_refines E Lb hc m b err h alloc hs pre
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  refine ⟨p, m', ?_, post⟩
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, run n, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzerror
