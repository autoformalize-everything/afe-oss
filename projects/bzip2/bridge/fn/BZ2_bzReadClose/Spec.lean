import fn.BZ2_bzReadClose.Proof

/-!
# What a caller may assume of `BZ2_bzReadClose`

`BZ2_bzReadClose (bzerror, b)` (`bzlib.c:1146-1160`) returns on a null handle, a handle opened
for writing, and a read handle, whatever the calls of `BZ2_bzRead` on it returned. `bzerror`
may be null. The relation to the Oracle's `Stdio.readClose` is partial for read handles with
block arrays because stream preservation needs a stronger ownership condition.

* `BZ2_bzReadClose_partial`: from `Pre`, in an environment that meets the contract of C's stdio
  and that of `free`, and in which `BZ2_bzDecompressEnd` and `default_bzfree` meet their own `Spec`,
  the lifted function returns within `fuelBound` of its own blocks, with what `Post` says of the
  Oracle's answer. Stream preservation after a read with block arrays remains conditional.
* `BZ2_bzReadClose_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`.

`Pre` and `Post` are in `Contract.lean`. `After.lean` gives `Pre` from what `BZ2_bzReadOpen` and
`BZ2_bzRead` leave.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (readClose)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr CloseAt)
open Bzip2.Bridge.Fn.BZ2_bzRead (setBoth)

/-- The lifted run satisfies the partial relation to the Oracle's `readClose` on every return. -/
theorem BZ2_bzReadClose_partial (E : Env) (L : Lib) (hc : Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.ptr).run m =
        .ok ((), m')) ∧
      Post L m a (readClose a.handle a.alloc) m' :=
  refines (.of_contract hc) dend dfree free hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzReadClose_safe (E : Env) (L : Lib) (hc : Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ k, ∀ fuel, ∃ m', (lifted E (fuel + k) (errPtr a.err) a.ptr).run m = .ok ((), m') :=
  let ⟨m', ⟨k, _, run⟩, _⟩ := BZ2_bzReadClose_partial E L hc dend dfree free m a hs pre
  ⟨k, fun fuel => ⟨m', run fuel⟩⟩

/-- On a read handle, the run ends with the exact `gone` memory: the decompressor allocations
and handle have ended, and the stream state pointer was cleared before the handle was freed. -/
theorem BZ2_bzReadClose_frees (E : Env) (L : Lib) (hc : Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (errPtr a.err) a.ptr).run m = .ok ((), m')) ∧
      ∀ h s, a.handle = some h → h.strm = .decompress s →
        ∃ Y, CloseAt L a.hb a.f Y s.parser h.file h.lastErr m ∧
          m' = gone a.hb Y s.parser (setBoth m a.err a.hb 0) := by
  obtain ⟨m', run, post⟩ := BZ2_bzReadClose_partial E L hc dend dfree free m a hs pre
  refine ⟨m', run, fun h s eh es => ?_⟩
  obtain ⟨_, _, _, cl⟩ := post.read h s eh es
  exact cl.memory

/-- What a caller may assume of `E.call "BZ2_bzReadClose"`, for every C library whose state meets
the clause that the function uses (`Callees`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, Callees L → ∀ (m : Mem) (a : Args), StackRoom E m 0 → Pre L m a →
    ∃ m' : Mem, (call a.vals).run m = .ok (.void, m') ∧
      Post L m a (readClose a.handle a.alloc) m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more, given the callees'. -/
theorem entry_spec (E : Env)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc m a hs pre
  obtain ⟨m', ⟨k, hk, run⟩, post⟩ := refines hc dend dfree free hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, pure_bind, run_bind, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzReadClose
