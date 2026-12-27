import fn.BZ2_bzReadOpen.Proof

/-!
# What a caller may assume of `BZ2_bzReadOpen`

`BZ2_bzReadOpen (bzerror, f, verbosity, small, unused, nUnused)` (`bzlib.c:1090-1142`) is the
Oracle's `Stdio.readOpen`, on every return: the parameter errors, the error indicator of `f`, both
allocations that can fail, and success, with 0 to 5000 bytes copied from `unused`.

* `BZ2_bzReadOpen_refines` (L3): from `Pre`, in an environment that meets the contract of C's stdio
  and in which `BZ2_bzDecompressInit` meets its own `Spec`, the lifted function returns within
  `fuelBound` of its own blocks, with what `Post` says of the Oracle's answer.
* `BZ2_bzReadOpen_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`.

`Pre` and `Post` are in `Contract.lean`, and `ReadRep`, the relation between the handle and memory
that the other read functions take, is in `Handle.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (readOpen)

/-- **`BZ2_bzReadOpen` refines the Oracle's `readOpen`**, on every return. -/
theorem BZ2_bzReadOpen_refines (E : Env) (L : Lib) (hc : Contract E L)
    (init : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit")) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre E L m a) :
    ∃ p m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.file
        (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small) a.unused
        (Bits.ofBitVec a.nUnused)).run m = .ok (p, m')) ∧
      Post E L m a (readOpen a.oracleFile a.verbosity.toInt a.small.toInt a.bytes a.nUnused.toInt
        a.alloc) p m' :=
  refines E L (.of_contract hc) init m a hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzReadOpen_safe (E : Env) (L : Lib) (hc : Contract E L)
    (init : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit")) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre E L m a) :
    ∃ k, ∀ fuel, ∃ p m', (lifted E (fuel + k) (errPtr a.err) a.file
      (Bits.ofBitVec a.verbosity) (Bits.ofBitVec a.small) a.unused
      (Bits.ofBitVec a.nUnused)).run m = .ok (p, m') :=
  let ⟨p, m', ⟨k, _, run⟩, _⟩ := BZ2_bzReadOpen_refines E L hc init m a hs pre
  ⟨k, fun fuel => ⟨p, m', run fuel⟩⟩

/-- What a caller may assume of `E.call "BZ2_bzReadOpen"`, for every C library that meets the
clauses the function uses. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, Callees E L → ∀ (m : Mem) (a : Args), StackRoom E m 0 → Pre E L m a →
    ∃ (p : Ptr) (m' : Mem), (call a.vals).run m = .ok (.ptr p, m') ∧
      Post E L m a (readOpen a.oracleFile a.verbosity.toInt a.small.toInt a.bytes a.nUnused.toInt
        a.alloc) p m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more, given the initializer's. -/
theorem entry_spec (E : Env)
    (init : BZ2_bzDecompressInit.Spec E (E.call "BZ2_bzDecompressInit")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc m a hs pre
  obtain ⟨p, m', ⟨k, hk, run⟩, post⟩ := refines E L hc init m a hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨p, m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e,
    run_pure]

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
