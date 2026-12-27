import fn.BZ2_decompress.State
import fn.BZ2_decompress.StateMem

/-!
# Separating the wrapper's input and output windows

The wrapper passes the caller's source and destination ranges to its one
decompression call (`bzlib.c:1325-1330`). Their API separation gives the
`Caller.apart` field required by that callee.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge.Fn.BZ2_decompress (Layout Bytes Disj)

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
