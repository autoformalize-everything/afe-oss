import fn.BZ2_bzWrite.Proof

/-!
# What a caller may assume of `BZ2_bzWrite`

`Pre` and `Post` are in `Contract.lean`. The theorems under "What the callers use" say what
`Post` is for the next call on the handle. `Open.lean` has the first call after
`BZ2_bzWriteOpen`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (Handle Writer Reply)
open BZ2_bzWriteOpen (WriteRep errPtr)

/-- **`BZ2_bzWrite` refines the Oracle's `write`**, with the contract of the C library and
`BZ2_bzCompress`'s `Spec`: it returns, whatever the arguments, and leaves the Oracle's reply. -/
theorem BZ2_bzWrite_refines (E : Env) (Lb : Lib) (hc : Contract E Lb)
    (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress")) (m : Mem) (a : Args)
    (hs : StackRoom E m 5312) (pre : Pre E Lb m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.handlePtr a.ptr
        (Bits.ofBitVec a.len)).run m = .ok ((), m')) ∧
      Post E Lb a m (Bzip2.Oracle.Stdio.write a.handle a.buf a.len.toInt a.alloc) m' :=
  refines (.of_contract hc) hz hs pre

/-- What a caller may assume of `E.call "BZ2_bzWrite"`, for every C library that meets the clauses
the function uses (`Callees`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ Lb : Lib, Callees E Lb → ∀ (m : Mem) (a : Args), StackRoom E m 5312 → Pre E Lb m a →
    ∃ m', (call a.vals).run m = .ok (.void, m') ∧
      Post E Lb a m (Bzip2.Oracle.Stdio.write a.handle a.buf a.len.toInt a.alloc) m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more, given `BZ2_bzCompress`'s. -/
theorem entry_spec (E : Env) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro Lb hc m a hs pre
  obtain ⟨m', ⟨k, hk, run⟩, post⟩ := refines hc hz hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (hk.trans hfuel)] at e
  refine ⟨m', ?_, post⟩
  simp only [entry, Args.vals, Val.run_asPtr, Val.run_asInt, run_bind, e, run_pure]

/-! ## What the callers use -/

/-- **The next call.** After any code, the handle is one that `BZ2_bzWrite` and
`BZ2_bzWriteClose64` take, at the same address, and the compressor can go on. -/
theorem Post.next {E : Env} {Lb : Lib} {a : Args} {m m' : Mem} {r : Reply Unit}
    (p : Post E Lb a m r m') {h : Handle} {w : Writer} (e : a.handle = some h)
    (s : h.strm = .compress w) (ab : Able E a.L w m)
    (hi : ∀ e o, a.err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o) :
    ∃ h' w' n k, r.handle = some h' ∧ WriteRep E Lb (a.L.moved n k) a.f h' w' m' ∧
      Able E (a.L.moved n k) w' m' ∧ Placed (a.L.moved n k).stream.block m' :=
  let ⟨h', w', n, k, h1, _, h3, h4, h5⟩ := p.write h w e s
  ⟨h', w', n, k, h1, h3, h5 ab hi, h4⟩

end Bzip2.Bridge.Fn.BZ2_bzWrite
