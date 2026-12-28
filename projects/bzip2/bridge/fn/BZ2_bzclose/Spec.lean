import fn.BZ2_bzclose.Proof

/-!
# What a caller may assume of `BZ2_bzclose`

`BZ2_bzclose (b)` (`bzlib.c:1517-1535`) refines the Oracle's `Stdio.bzclose` on every return: for a
null handle, a handle opened for reading and one opened for writing, whatever the calls on it
returned.

* `BZ2_bzclose_refines` (L3): from `Pre`, in an environment that meets the contract of C's stdio and
  in which `BZ2_bzWriteClose` and `BZ2_bzReadClose` meet their own `Spec`, the lifted function
  returns within `fuelBound` of its own blocks, with what `Post` says of the Oracle's answer.
* `BZ2_bzclose_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`.

`Pre` and `Post` are in `Contract.lean`. `After.lean` gives `Pre` from what the functions that open,
read and write leave.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzclose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (bzclose)

/-- **`BZ2_bzclose` refines the Oracle's `bzclose`**, on every return. -/
theorem BZ2_bzclose_refines (E : Env) (Lb : Lib) (hlib : Contract E Lb)
    (hW : BZ2_bzWriteClose.Spec E (E.call "BZ2_bzWriteClose"))
    (hR : BZ2_bzReadClose.Spec E (E.call "BZ2_bzReadClose")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5328) (pre : Pre E Lb m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) a.ptr).run m = .ok ((), m')) ∧
      Post E Lb m a (bzclose a.handle a.alloc) m' :=
  refines (.of_contract hlib) hW hR hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzclose_safe (E : Env) (Lb : Lib) (hlib : Contract E Lb)
    (hW : BZ2_bzWriteClose.Spec E (E.call "BZ2_bzWriteClose"))
    (hR : BZ2_bzReadClose.Spec E (E.call "BZ2_bzReadClose")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5328) (pre : Pre E Lb m a) :
    ∃ k, ∀ fuel, ∃ m', (lifted E (fuel + k) a.ptr).run m = .ok ((), m') :=
  let ⟨m', ⟨k, _, run⟩, _⟩ := BZ2_bzclose_refines E Lb hlib hW hR m a hs pre
  ⟨k, fun fuel => ⟨m', run fuel⟩⟩

/-- What a caller may assume of `E.call "BZ2_bzclose"`, for every C library that meets the clauses
the function uses (`Callees`). Besides `StackRoom`, the only premise about the stack is
`Finish.fits` in `Pre.finish`, asked only of a close that finishes the stream: in each memory where
the first `BZ2_bzWriteClose` calls the compressor, with `bzerr` live, and in those grown from it,
an object of 256 bytes ends below `2 ^ 64`. `fits_reuse` (`Contract.lean`) derives it for the
default placement when the live objects lie below `2 ^ 62`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, Callees E Lb → ∀ (m : Mem) (a : Args), StackRoom E m 5328 → Pre E Lb m a →
    ∃ m', (call a.vals).run m = .ok (.void, m') ∧
      Post E Lb m a (bzclose a.handle a.alloc) m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more, given the callees'. -/
theorem entry_spec (E : Env)
    (hW : BZ2_bzWriteClose.Spec E (E.call "BZ2_bzWriteClose"))
    (hR : BZ2_bzReadClose.Spec E (E.call "BZ2_bzReadClose")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hc m a hs pre
  obtain ⟨m', ⟨k, hk, run⟩, post⟩ := refines hc hW hR hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨m', ?_, post⟩
  simp only [entry, Args.vals, Val.run_asPtr, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzclose
