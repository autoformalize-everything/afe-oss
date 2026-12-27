import fn.BZ2_bzDecompressInit.Spec
import fn.BZ2_bzBuffToBuffDecompress.DecompressCall

/-!
# The caller's length at the decompression call

Initialization writes the local stream and the new decompressor state. The
lemmas here show that those writes and the window stores preserve a separate
`destLen` object. Connecting the allocator's memory back to the caller's
initial object is still required (`bzlib.c:1328`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address)

theorem get_write_other (m : Mem) (a : Address) (i : Nat) (bs : List Byte) (b : Nat)
    (h : b ≠ a.block) : (BZ2_bzDecompressInit.write m a i bs)[b]? = m[b]? := by
  simp [BZ2_bzDecompressInit.write, Array.getElem?_modify, Ne.symm h]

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

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
