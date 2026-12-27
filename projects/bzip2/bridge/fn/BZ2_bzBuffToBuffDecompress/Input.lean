import fn.BZ2_bzDecompressInit.Spec
import fn.BZ2_bzBuffToBuffDecompress.DecompressCall
import fn.BZ2_bzBuffToBuffDecompress.InitCall

/-!
# The caller's length at the decompression call

Initialization writes the local stream and the new decompressor state. The
lemmas here show that those writes, the allocation, and the window stores
preserve a separate `destLen` object (`bzlib.c:1328`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)

theorem get_write_other (m : Mem) (a : Address) (i : Nat) (bs : List Byte) (b : Nat)
    (h : b ≠ a.block) : (BZ2_bzDecompressInit.write m a i bs)[b]? = m[b]? := by
  simp [BZ2_bzDecompressInit.write, Array.getElem?_modify, Ne.symm h]

/-- The wrapper's fresh stream, its callback writes, and the successful DState
allocation preserve every caller object. -/
theorem allocation_get_caller (E : Env) (m : Mem) (b x : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) (hb : b < m.size) :
    (allocation (callbacks.installed
      (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a).memory[b]? =
      m[b]? := by
  let s : Address := ⟨m.size, 0⟩
  have ne : b ≠ s.block := by dsimp [s]; omega
  have hpush : (m.push (stream E m))[b]? = m[b]? := by
    rw [Array.getElem?_push, ite_eq_right (by omega)]
  have hclear : (cleared (m.push (stream E m)) s)[b]? = m[b]? := by
    simp only [cleared, get_write_other _ _ _ _ _ ne, hpush]
  have hinst : (callbacks.installed (cleared (m.push (stream E m)) s) s)[b]? =
      m[b]? := by
    simp only [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, Option.isNone_none, ↓reduceIte,
      get_write_other _ _ _ _ _ ne, hclear]
  have hsize : (callbacks.installed (cleared (m.push (stream E m)) s) s).size =
      m.size + 1 := by
    simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write, cleared]
  change ((callbacks.installed (cleared (m.push (stream E m)) s) s).push
    (block 64144 x))[b]? = m[b]?
  rw [Array.getElem?_push, ite_eq_right (by omega), hinst]

/-- Initialization changes only the stream and DState objects. -/
theorem initialized_get_other (m : Mem) (s d : Address) (v : BitVec 32)
    (st : Bzip2.Oracle.Stream.Decompress.State) (b : Nat)
    (hs : b ≠ s.block) (hd : b ≠ d.block) :
    (BZ2_bzDecompressInit.initialized m s d v st)[b]? = m[b]? := by
  unfold BZ2_bzDecompressInit.initialized
  split_ifs <;> simp only [get_write_other _ _ _ _ _ hd, get_write_other _ _ _ _ _ hs]

/-- The initializer's result retains an object distinct from its stream and DState on both
its success and failure paths, relative to the allocator's returned memory. -/
theorem resultMemory_get_other (r : BZ2_bzDecompressInit.Allocation) (s : Address)
    (v : BitVec 32) (st : Option Bzip2.Oracle.Stream.Decompress.State) (b : Nat)
    (hs : b ≠ s.block)
    (hd : ∀ d, r.target = some d → b ≠ d.block) :
    (BZ2_bzDecompressInit.resultMemory r s v st)[b]? = r.memory[b]? := by
  cases h : r.target with
  | none => simp [BZ2_bzDecompressInit.resultMemory, h]
  | some d =>
    cases st with
    | none => simp [BZ2_bzDecompressInit.resultMemory, h]
    | some x =>
      simpa [BZ2_bzDecompressInit.resultMemory, h] using
        initialized_get_other r.memory s d v x b hs (hd d h)

/-- The actual read in `bb27` sees the four bytes supplied by the allocator's returned
memory, through initialization and all three preceding stream stores. -/
theorem initialized_readLen (r : BZ2_bzDecompressInit.Allocation) (s : Address)
    (v : BitVec 32) (st : Option Bzip2.Oracle.Stream.Decompress.State)
    (dest source : Ptr) (sourceLen room : BitVec 32) (b : Nat) (o : Int) (obj : Obj)
    (hs : b ≠ s.block) (hd : ∀ d, r.target = some d → b ≠ d.block)
    (hm : r.memory[b]? = some obj) (hl : obj.live = true) (ho : 0 ≤ o)
    (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (hv : decode 32 (readBytes obj.bytes o.toNat 4) = some room) :
    let mr := BZ2_bzDecompressInit.resultMemory r s v st
    (load 32 (.mem b o) 4).run (windowInput mr s dest source sourceLen) =
      .ok (Bits.ofBitVec room, windowInput mr s dest source sourceLen) := by
  have hm' : (BZ2_bzDecompressInit.resultMemory r s v st)[b]? = some obj := by
    rw [resultMemory_get_other r s v st b hs hd]
    exact hm
  exact windowInput_readLen _ s dest source sourceLen room b o obj hs hm' hl ho hn ha hv

/-- At the actual successful Init call, the later `bb27` load of `*destLen` reads
the caller's original word. The fresh stream and DState have distinct blocks
from every caller object (`bzlib.c:1322-1328`). -/
theorem initialized_readLen_caller (E : Env) (m : Mem) (b x : Nat) (o : Int) (obj : Obj)
    (a : Bzip2.Oracle.Stream.Alloc) (v : BitVec 32)
    (st : Option Bzip2.Oracle.Stream.Decompress.State)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (hb : b < m.size) (hm : m[b]? = some obj) (hl : obj.live = true)
    (ho : 0 ≤ o) (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (hv : decode 32 (readBytes obj.bytes o.toNat 4) = some room) :
    let s : Address := ⟨m.size, 0⟩
    let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
    (load 32 (.mem b o) 4).run
      (windowInput (BZ2_bzDecompressInit.resultMemory r s v st) s dest source sourceLen) =
        .ok (Bits.ofBitVec room,
          windowInput (BZ2_bzDecompressInit.resultMemory r s v st) s dest source sourceLen) := by
  let s : Address := ⟨m.size, 0⟩
  let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
  have hs : b ≠ s.block := by dsimp [s]; omega
  have sz : (callbacks.installed (cleared (m.push (stream E m)) s) s).size =
      m.size + 1 := by
    simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write, cleared]
  have hd : ∀ d, r.target = some d → b ≠ d.block := by
    intro d h
    have eq : d = ⟨(callbacks.installed (cleared (m.push (stream E m)) s) s).size, 0⟩ := by
      exact Option.some.inj (by simpa [r, allocation] using h.symm)
    rw [eq]
    dsimp only
    omega
  have hm' : r.memory[b]? = some obj := by
    rw [show r.memory[b]? = m[b]? from allocation_get_caller E m b x a hb]
    exact hm
  exact initialized_readLen r s v st dest source sourceLen room b o obj hs hd hm' hl ho hn ha hv

/-- The complete initialization and all four window stores leave each original
caller object intact. This is the memory at the actual decompressor call
(`bzlib.c:1322-1330`), including the `avail_out` store after the length read. -/
theorem windows_get_caller (E : Env) (m : Mem) (b x : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) (v : BitVec 32)
    (st : Option Bzip2.Oracle.Stream.Decompress.State)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (hb : b < m.size) :
    let s : Address := ⟨m.size, 0⟩
    let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
    (windows (BZ2_bzDecompressInit.resultMemory r s v st) s dest source sourceLen room)[b]? =
      m[b]? := by
  let s : Address := ⟨m.size, 0⟩
  let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
  have hs : b ≠ s.block := by dsimp [s]; omega
  have sz : (callbacks.installed (cleared (m.push (stream E m)) s) s).size =
      m.size + 1 := by
    simp [callbacks, BZ2_bzDecompressInit.Callbacks.installed,
      BZ2_bzDecompressInit.Callbacks.withAlloc, BZ2_bzDecompressInit.write, cleared]
  have hd : ∀ d, r.target = some d → b ≠ d.block := by
    intro d h
    have eq : d = ⟨(callbacks.installed (cleared (m.push (stream E m)) s) s).size, 0⟩ := by
      exact Option.some.inj (by simpa [r, allocation] using h.symm)
    rw [eq]
    dsimp only
    omega
  have hinit : (BZ2_bzDecompressInit.resultMemory r s v st)[b]? = m[b]? := by
    rw [resultMemory_get_other r s v st b hs hd]
    exact allocation_get_caller E m b x a hb
  change (windows (BZ2_bzDecompressInit.resultMemory r s v st) s dest source
    sourceLen room)[b]? = m[b]?
  unfold windows windowInput windowPointers
  rw [get_write_other _ _ _ _ _ hs, get_write_other _ _ _ _ _ hs,
    get_write_other _ _ _ _ _ hs, get_write_other _ _ _ _ _ hs]
  exact hinit

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
