import fn.BZ2_bzBuffToBuffDecompress.DecompressSpecCall

/-!
# The first decompression call's state and block bound

After `BZ2_bzDecompressInit`, the parser is live and its block counter is zero
(`bzlib.c:524`). The wrapper passes the whole `sourceLen` window at its one
decompression call (`bzlib.c:1325-1330`). This discharges the two corresponding
parts of `BZ2_bzDecompress.CallPre`, including when `sourceLen` is zero.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Call CallPre Caller Handle)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost)

/-- The wrapper's one call, from the start of its source buffer. -/
def firstCall (source : ByteArray) (sourceLen : BitVec 32) (room : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) (totalIn : BitVec 64)
    (nextOut : Ptr) (ob oo : Nat) : Call :=
  ⟨source, 0, sourceLen.toNat, room, a, totalIn, nextOut, ob, oo⟩

/-- For a first call, the initial parser is live and the block counter has
enough credit for any unsigned 32-bit input length. The remaining premises are
the initialized handle and the caller's actual windows. -/
theorem initial_call_pre (E : Env) (L : Layout) (g : Ghost) (m : Mem)
    (small : Bool) (source : ByteArray) (sourceLen : BitVec 32)
    (room : Nat) (a : Bzip2.Oracle.Stream.Alloc) (totalIn : BitVec 64)
    (nextOut : Ptr) (ob oo : Nat)
    (hzero : g.currBlockNo = 0)
    (hhandle : Handle L g (BZ2_bzDecompressInit.initialState small) m)
    (hcaller : Caller E L g
      ((firstCall source sourceLen room a totalIn nextOut ob oo).begin
        (BZ2_bzDecompressInit.initialState small)) totalIn nextOut ob oo room m) :
    CallPre E L g (BZ2_bzDecompressInit.initialState small)
      (firstCall source sourceLen room a totalIn nextOut ob oo) m := by
  refine ⟨hhandle, ?_, hcaller, ?_⟩
  · intro status
    simp [BZ2_bzDecompressInit.initialState]
  · rw [hzero]
    exact BZ2_bzDecompress.blocks_first small
      (firstCall source sourceLen room a totalIn nextOut ob oo) (by
      change sourceLen.toNat < 2 ^ 32
      exact BitVec.isLt sourceLen)

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
