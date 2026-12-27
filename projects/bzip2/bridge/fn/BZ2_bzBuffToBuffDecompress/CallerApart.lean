import fn.BZ2_decompress.State
import fn.BZ2_decompress.StateMem
import fn.BZ2_bzDecompress.PassEnv

/-!
# Separating the wrapper's input and output windows

The wrapper passes the caller's source and destination ranges to its one
decompression call (`bzlib.c:1325-1330`). Their API separation gives the
`Caller.apart` field required by that callee.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge.Fn.BZ2_decompress (Layout Bytes Disj)

/-- Every original caller object is disjoint from the fresh local stream and
the decompressor state allocated during Init (`bzlib.c:1310,1322`). This holds
for empty source and destination windows as well. -/
theorem first_call_fresh_disj (L : Layout) (base b o n : Nat)
    (hold : b < base) (hstream : L.sb = base) (hstate : L.db = base + 1) :
    Disj b o n L.sb L.s 80 ∧ Disj b o n L.db L.d 64144 := by
  constructor <;> exact Or.inl (by omega)

/-- An old caller object is outside the decompressor's first-call footprint.
The fresh stream and DState follow the original objects; the initial parser
has no workspace arrays and the default allocator has no heap footprint
(`bzlib.c:1322-1330`). -/
theorem first_call_outside (L : Layout)
    (p : Bzip2.Oracle.Stream.Decompress.Machine.State) (m : Bzip2.Bridge.Mem)
    (base b k : Nat) (hold : b < base) (hsize : base + 2 ≤ m.size)
    (hstream : L.sb = base) (hstate : L.db = base + 1)
    (htt : p.hasTt = false) (h16 : p.hasLl16 = false) (h4 : p.hasLl4 = false)
    (hheap : ∀ b k, ¬ L.heap b k) :
    BZ2_bzDecompress.Outside L p m b k := by
  refine ⟨by omega, ?_, ?_, ?_, hheap b k⟩
  · unfold Bytes
    rintro ⟨e, _, _⟩
    omega
  · unfold Bytes
    rintro ⟨e, _, _⟩
    omega
  · simp [BZ2_bzDecompress.Arrays, htt, h16, h4]

/-- The first call's source and output windows satisfy the `Outside` clauses
of `Caller.source` and `Caller.sink`, including empty windows. -/
theorem first_call_windows_outside (L : Layout)
    (p : Bzip2.Oracle.Stream.Decompress.Machine.State) (m : Bzip2.Bridge.Mem)
    (base ob oo room : Nat) (hsize : base + 2 ≤ m.size)
    (hsource : L.ib < base) (hout : ob < base)
    (hstream : L.sb = base) (hstate : L.db = base + 1)
    (htt : p.hasTt = false) (h16 : p.hasLl16 = false) (h4 : p.hasLl4 = false)
    (hheap : ∀ b k, ¬ L.heap b k) :
    (∀ k, p.pos ≤ k → k < p.inEnd →
      BZ2_bzDecompress.Outside L p m L.ib (L.io + k)) ∧
    (∀ k, oo ≤ k → k < oo + room →
      BZ2_bzDecompress.Outside L p m ob k) := by
  constructor
  · intro k _ _
    exact first_call_outside L p m base L.ib (L.io + k) hsource hsize
      hstream hstate htt h16 h4 hheap
  · intro k _ _
    exact first_call_outside L p m base ob k hout hsize
      hstream hstate htt h16 h4 hheap

/-- The API's disjoint source and destination ranges give `Caller.apart` at
the wrapper's decompression call (`bzlib.c:1325-1330`). This also covers an
empty source or an empty destination range. -/
theorem first_call_apart (L : Layout) (sourceLen ob oo room : Nat)
    (hsep : Disj L.ib L.io sourceLen ob oo room)
    {p : Bzip2.Oracle.Stream.Decompress.Machine.State}
    (hend : p.inEnd ≤ sourceLen) :
    ∀ k, p.pos ≤ k → k < p.inEnd → ¬ Bytes ob oo room L.ib (L.io + k) := by
  intro k _ hk ⟨he, hlo, hhi⟩
  rcases hsep with h | h | h
  · exact h he
  · omega
  · omega

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
