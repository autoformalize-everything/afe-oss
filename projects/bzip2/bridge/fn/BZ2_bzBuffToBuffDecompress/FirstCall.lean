import fn.BZ2_bzBuffToBuffDecompress.CallPre
import fn.BZ2_bzBuffToBuffDecompress.CallerApart

/-!
# The initial parser window

The wrapper installs `sourceLen` as `avail_in` for its first decompression
call (`bzlib.c:1325-1330`). The initialized parser starts at byte zero and
has no block workspaces. These facts discharge the numerical parts of the
callee's `Source` precondition even when the source window is empty.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost)

/-- The first parser window begins at zero, ends within the supplied source,
fits in an unsigned word, and has no block arrays (`bzlib.c:1322-1330`). -/
theorem first_call_source_shape (small : Bool) (source : ByteArray)
    (sourceLen : BitVec 32) (room : Nat) (a : Bzip2.Oracle.Stream.Alloc)
    (totalIn : BitVec 64) (nextOut : Ptr) (ob oo : Nat) :
    let p := ((firstCall source sourceLen room a totalIn nextOut ob oo).begin
      (BZ2_bzDecompressInit.initialState small)).parser
    p.pos = 0 ∧ p.inEnd = min sourceLen.toNat source.size ∧
    p.pos ≤ p.inEnd ∧ p.inEnd ≤ p.inp.size ∧
    p.inEnd - p.pos < 2 ^ 32 ∧
    p.hasTt = false ∧ p.hasLl16 = false ∧ p.hasLl4 = false := by
  simp [firstCall, BZ2_bzDecompress.Call.begin,
    BZ2_bzDecompress.startCall, BZ2_bzDecompressInit.initialState,
    Bzip2.Oracle.Stream.Decompress.Machine.State.init]
  exact Or.inl sourceLen.isLt

/-- At the actual first call, the source and destination windows avoid all
parser storage when they are in original caller objects. -/
theorem first_call_windows_outside_init (L : Layout) (m : Mem)
    (small : Bool) (source : ByteArray) (sourceLen : BitVec 32)
    (room : Nat) (a : Bzip2.Oracle.Stream.Alloc)
    (totalIn : BitVec 64) (nextOut : Ptr) (ob oo : Nat)
    (base : Nat) (hsize : base + 2 ≤ m.size)
    (hsource : L.ib < base) (hout : ob < base)
    (hstream : L.sb = base) (hstate : L.db = base + 1)
    (hheap : ∀ b k, ¬ L.heap b k) :
    let p := ((firstCall source sourceLen room a totalIn nextOut ob oo).begin
      (BZ2_bzDecompressInit.initialState small)).parser
    (∀ k, p.pos ≤ k → k < p.inEnd →
      BZ2_bzDecompress.Outside L p m L.ib (L.io + k)) ∧
    (∀ k, oo ≤ k → k < oo + room →
      BZ2_bzDecompress.Outside L p m ob k) := by
  apply first_call_windows_outside L _ m base ob oo room hsize hsource hout
    hstream hstate
  · rfl
  · rfl
  · rfl
  · exact hheap

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
