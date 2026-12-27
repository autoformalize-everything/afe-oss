import fn.BZ2_bzBuffToBuffDecompress.WindowHandle
import fn.BZ2_bzBuffToBuffDecompress.Heap
import fn.BZ2_bzBuffToBuffDecompress.Init
import fn.BZ2_bzBuffToBuffDecompress.InitCall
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

/-- The wrapper's successful `malloc` allocation retains the callback fields
installed in its fresh stack stream (`bzlib.c:1319-1322`). -/
theorem allocation_fields (E : Env) (m : Mem) (x : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) (L : Layout)
    (hsb : L.sb = m.size) (hso : L.s = 0)
    (hn : L.allocName = "default_bzalloc") (hc : L.context = .null) :
    AllocatorFields L
      (allocation (callbacks.installed
        (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a).memory := by
  let s : Address := ⟨m.size, 0⟩
  let mc := cleared (m.push (stream E m)) s
  have hs : BZ2_bzDecompressInit.StreamPre mc s callbacks := by
    exact stack_stream_pre E m
  have hsize : (callbacks.installed mc s).size = m.size + 1 := by
    simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write,
      mc, cleared]
  have hss : (⟨L.sb, L.s⟩ : Address) = s := by
    simp [s, hsb, hso]
  have hs' : BZ2_bzDecompressInit.StreamPre mc ⟨L.sb, L.s⟩ callbacks := by
    simpa only [hss] using hs
  apply BZ2_decompress.allocatorFields_installed (c := callbacks) hs' hn hc
  · intro k _
    rw [hss]
    change ((callbacks.installed mc s).push (block 64144 x))[L.sb]?.bind
        (·.bytes[L.s + k]?) = (callbacks.installed mc s)[L.sb]?.bind
          (·.bytes[L.s + k]?)
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  · exact usable_null _

/-- Under the common `malloc` contract, the actual Init allocation and the
wrapper's four window stores give the first decompression call its parser
handle (`bzlib.c:1322-1330`). -/
theorem window_handle_heap (E : Env) (m : Mem) (hheap : Heap E m)
    (a : Bzip2.Oracle.Stream.Alloc) (nf : a.failIn = none)
    (v : BitVec 32) (small : Bool) (L : Layout)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (hdb : L.db = m.size + 1) (hdo : L.d = 0)
    (hsb : L.sb = m.size) (hso : L.s = 0) (ht : L.t = 0)
    (hn : L.allocName = "default_bzalloc") (hc : L.context = .null)
    (hempty : ∀ b k, ¬ L.heap b k) :
    ∃ x, Handle L { currBlockNo := 0, verbosity := v, combinedCRC := 0, totalIn := 0 }
      (BZ2_bzDecompressInit.initialState small)
      (windows (BZ2_bzDecompressInit.resultMemory
        (allocation (callbacks.installed
          (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a)
        ⟨m.size, 0⟩ v (some (BZ2_bzDecompressInit.initialState small)))
        ⟨m.size, 0⟩ dest source sourceLen room) := by
  let s : Address := ⟨m.size, 0⟩
  let mc := cleared (m.push (stream E m)) s
  obtain ⟨x, _, hr, _⟩ := init_allocation hheap (later_at_init E m) (size_at_init E m) s
    (cleared_pre (stack_stream_region E m)).region nf
  let r := allocation (callbacks.installed mc s) 64144 x a
  have hsize : (callbacks.installed mc s).size = m.size + 1 := by
    simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write,
      mc, cleared]
  have htarget : r.target = some ⟨m.size + 1, 0⟩ := by
    simp [r, allocation, hsize]
  refine ⟨x, ?_⟩
  exact window_handle_from_init r s ⟨m.size + 1, 0⟩ v small L dest source sourceLen room
    htarget hr (by simp [s]) hdb hdo hsb hso ht
    (allocation_fields E m x a L hsb hso hn hc) hempty

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
