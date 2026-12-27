import fn.BZ2_bzRead.Proof

/-!
# What a caller may assume of `BZ2_bzRead`

`BZ2_bzRead (bzerror, b, buf, len)` (`bzlib.c:1164-1220`) is the Oracle's `Stdio.read`, on every
return: the parameter errors, a handle opened for writing, `len` 0, `BZ_IO_ERROR` before and after
`fread`, `BZ_UNEXPECTED_EOF`, every code of the decompressor, `BZ_STREAM_END` and a full buffer.
`bzerror` may be null.

* `BZ2_bzRead_refines` (L2): from `Pre`, in an environment that meets the contract of C's stdio and
  in which `myfeof` and `BZ2_bzDecompress` meet their own `Spec`, the lifted function returns within
  `fuelBound` of its own blocks, with what `Post` says of the Oracle's answer. It has the form of an
  L3 theorem, but what `Pre` asks of `malloc` no usual allocator meets (`DefaultMalloc.lean`).
* `BZ2_bzRead_safe` (L1): it has no undefined behaviour and it returns.
* `Spec`, `entry_spec`: the same for `E.call`, from the clauses of the contract that the function
  uses (`Callees`).

`Pre` and `Post` are in `Contract.lean`; the relation between the handle and memory is `ReadRep`
(`fn/BZ2_bzReadOpen/Handle.lean`), which `BZ2_bzReadOpen` gives and `Post` gives again for the next
call (`Post.next`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (read)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr ReadRep CloseRep)

/-- **`BZ2_bzRead` refines the Oracle's `read`**, on every return. -/
theorem BZ2_bzRead_refines (E : Env) (L : Lib) (hc : Contract E L)
    (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (m : Mem) (a : Args)
    (hs : StackRoom E m 16) (pre : Pre E L m a) :
    ∃ r m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.ptr a.buf
        (Bits.ofBitVec a.len)).run m = .ok (r, m')) ∧
      Post L m a (read a.handle (a.buf != .null) a.len.toInt a.alloc) r m' :=
  refines (.of_contract hc) feof dec hs pre

/-- No undefined behaviour, and termination, on every call that meets `Pre`. -/
theorem BZ2_bzRead_safe (E : Env) (L : Lib) (hc : Contract E L)
    (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (m : Mem) (a : Args)
    (hs : StackRoom E m 16) (pre : Pre E L m a) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (errPtr a.err) a.ptr a.buf
      (Bits.ofBitVec a.len)).run m = .ok (r, m') :=
  let ⟨r, m', ⟨k, _, run⟩, _⟩ := BZ2_bzRead_refines E L hc feof dec m a hs pre
  ⟨k, fun fuel => ⟨r, m', run fuel⟩⟩

/-- What a caller may assume of `E.call "BZ2_bzRead"`, for every C library that meets the clauses
the function uses (`Callees`). -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ L : Lib, Callees E L → ∀ (m : Mem) (a : Args), StackRoom E m 16 → Pre E L m a →
    ∃ (r : Bits 32) (m' : Mem), (call a.vals).run m = .ok (.int 32 r, m') ∧
      Post L m a (read a.handle (a.buf != .null) a.len.toInt a.alloc) r m'

/-- **`entry` meets `Spec`** with `fuelBound` blocks of fuel or more, given the callees'. -/
theorem entry_spec (E : Env) (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro L hc m a hs pre
  obtain ⟨r, m', ⟨k, hk, run⟩, post⟩ := refines hc feof dec hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨r, m', ?_, post⟩
  simp only [entry, Args.vals, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, e,
    run_pure]

/-! ## What the callers use -/

/-- **The next call**: after `BZ_OK` and `BZ_STREAM_END` the handle is one that `BZ2_bzRead`,
`BZ2_bzReadGetUnused` and `BZ2_bzReadClose` take. -/
theorem Post.next {L : Lib} {m m' : Mem} {a : Args}
    {R : Bzip2.Oracle.Stdio.Reply ByteArray} {r : Bits 32} (p : Post L m a R r m')
    {h : Bzip2.Oracle.Stdio.Handle} (e : R.handle = some h) (w : h.writing = false)
    (c : R.code = some .ok ∨ R.code = some .streamEnd) :
    ReadRep L a.hb a.f a.verbosity h m' := (p.ok h e w c).rep

/-- **A handle opened for writing is refused, and nothing is written but the code**: `*bzerror` and
the handle's `lastErr`. -/
theorem Post.refused {L : Lib} {m m' : Mem} {a : Args}
    {R : Bzip2.Oracle.Stdio.Reply ByteArray} {r : Bits 32} (p : Post L m a R r m')
    {h : Bzip2.Oracle.Stdio.Handle} {w : Bzip2.Oracle.Stdio.Writer} (e : a.handle = some h)
    (s : h.strm = .compress w) :
    BZ2_decompress.Frame a.slots m m' ∧ ∀ d f F, L.Holds d f F m → L.Holds d f F m' := by
  have n : ∀ h' s', ¬ a.Reads h' s' := fun h' s' q => by
    have q1 := q.handle
    rw [e] at q1
    obtain rfl := Option.some.inj q1
    have q2 := q.strm
    rw [s] at q2
    cases q2
  exact ⟨p.frame n, p.quiet n⟩

/-- **After any code** the handle is one that `BZ2_bzReadClose` takes. -/
theorem Post.closes {L : Lib} {m m' : Mem} {a : Args}
    {R : Bzip2.Oracle.Stdio.Reply ByteArray} {r : Bits 32} (p : Post L m a R r m')
    {h : Bzip2.Oracle.Stdio.Handle} (e : R.handle = some h) (w : h.writing = false) :
    CloseRep L a.hb a.f h m' := (p.close h e w).rep

end Bzip2.Bridge.Fn.BZ2_bzRead
