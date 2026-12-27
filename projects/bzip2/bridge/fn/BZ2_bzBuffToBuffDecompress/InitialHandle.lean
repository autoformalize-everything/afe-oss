import fn.BZ2_bzBuffToBuffDecompress.WindowHandle
import fn.BZ2_bzDecompress.BetweenCall

/-!
# The initialized handle at the wrapper's decompression call

The initializer's result represents the Oracle's initial parser. The four
window stores at `bzlib.c:1325-1328` leave that representation intact.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost AllocatorFields)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Allocation)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Handle)

/-- Compose the initializer's memory contract with the wrapper's window stores.
The empty heap footprint is the one supplied by the wrapper's `malloc`
contract (`Heap.lean`); the stream and DState are different allocations. -/
theorem window_handle_from_init (r : Allocation) (s d : Address)
    (v : BitVec 32) (small : Bool) (L : Layout)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (htarget : r.target = some d) (hr : r.Room s)
    (hsep : s.block ≠ d.block)
    (hdb : L.db = d.block) (hdo : L.d = d.offset)
    (hsb : L.sb = s.block) (hso : L.s = s.offset) (ht : L.t = 0)
    (halloc : AllocatorFields L r.memory)
    (hempty : ∀ b k, ¬ L.heap b k) :
    Handle L { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }
      (BZ2_bzDecompressInit.initialState small)
      (windows (BZ2_bzDecompressInit.resultMemory r s v
        (some (BZ2_bzDecompressInit.initialState small)))
        s dest source sourceLen room) := by
  obtain ⟨hs, hd, _⟩ := hr d htarget
  have hinit := BZ2_bzDecompress.handle_initialized r.memory s d v small
    hs hd (Or.inl hsep) L hdb hdo hsb hso ht halloc
    (fun k h => (hempty L.db k h).elim)
    (fun k h => (hempty L.sb k h).elim)
  have hwin := windows_handle_initial L
    { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }
    small (BZ2_bzDecompressInit.initialized r.memory s d v
      (BZ2_bzDecompressInit.initialState small)) s dest source sourceLen room
    hsb hso (by omega) hinit
  simpa only [BZ2_bzDecompressInit.resultMemory, htarget] using hwin

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
