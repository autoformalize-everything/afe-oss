import fn.BZ2_bzReadGetUnused.Proof

/-!
# What a caller may assume of `BZ2_bzReadGetUnused`

`BZ2_bzReadGetUnused (bzerror, b, unused, nUnused)` (`bzlib.c:1224-1241`) is the Oracle's
`Stdio.readGetUnused`, on every return: a null handle, a `lastErr` that is not `BZ_STREAM_END`, a
null `unused` or `nUnused`, and success.

* `BZ2_bzReadGetUnused_refines` (L2): from `Pre`, the lifted function returns within `fuelBound`
  of its blocks, with what `Post` says of the Oracle's answer.
* `BZ2_bzReadGetUnused_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`.

`Pre` and `Post` are in `Contract.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr)
open Bzip2.Oracle.Stdio (readGetUnused)

/-- **`BZ2_bzReadGetUnused` refines the Oracle's `readGetUnused`**, on every return. -/
theorem BZ2_bzReadGetUnused_refines (E : Env) (L : Lib) (hc : Contract E L) (m : Mem) (a : Args)
    (_hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
        (lifted E (fuel + k) (errPtr a.err) a.ptr a.unused a.nUnused).run m = .ok ((), m')) ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m' :=
  runs E L (Unnoticed.of_contract hc) m a pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzReadGetUnused_safe (E : Env) (L : Lib) (hc : Contract E L) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (errPtr a.err) a.ptr a.unused a.nUnused).run m = .ok (r, m') :=
  let ⟨m', ⟨k, _, run⟩, _⟩ := BZ2_bzReadGetUnused_refines E L hc m a hs pre
  ⟨k, fun fuel => ⟨(), m', run fuel⟩⟩

/-- What a caller may assume of `E.call "BZ2_bzReadGetUnused"`, for every C library that does not
notice changes outside its footprint. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, Unnoticed L → ∀ (m : Mem) (a : Args), StackRoom E m 0 → Pre L m a →
    ∃ m', (call a.vals).run m = .ok (.void, m') ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc m a _ pre
  obtain ⟨m', ⟨k, hk, run⟩, post⟩ := runs E L hc m a pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, pure_bind, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
