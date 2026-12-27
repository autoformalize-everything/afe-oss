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

/-- The two parts of the local stream that the wrapper changes before its
decompression call (`bzlib.c:1325-1328`). The `total_in` word between them is
left intact. -/
def WindowWrites (s : BZ2_bzDecompressInit.Address) : Nat → Nat → Prop :=
  fun b k => BZ2_decompress.Bytes s.block s.offset 12 b k ∨
    BZ2_decompress.Bytes s.block (s.offset + 24) 12 b k

/-- Installing all four input and output fields changes only their bytes. -/
theorem windows_frame (m : Mem) (s : BZ2_bzDecompressInit.Address)
    (dest source : Ptr) (sourceLen room : BitVec 32) :
    BZ2_decompress.Frame (WindowWrites s) m (windows m s dest source sourceLen room) := by
  have one (m' : Mem) (i : Nat) (bs : List Byte)
      (hi : i + bs.length ≤ 12 ∨ (24 ≤ i ∧ i + bs.length ≤ 36)) :
      BZ2_decompress.Frame (WindowWrites s) m'
        (BZ2_bzDecompressInit.write m' s i bs) := by
    rw [BZ2_decompress.write_eq_putBytes]
    apply (BZ2_decompress.frame_put m' s.block (s.offset + i) bs).mono
    intro b k h
    rcases h with ⟨rfl, hl, hu⟩
    unfold WindowWrites BZ2_decompress.Bytes
    rcases hi with h | ⟨h1, h2⟩
    · exact Or.inl ⟨rfl, by omega, by omega⟩
    · exact Or.inr ⟨rfl, by omega, by omega⟩
  let m1 := BZ2_bzDecompressInit.write m s 0 (encodePtr source)
  let m2 := BZ2_bzDecompressInit.write m1 s 24 (encodePtr dest)
  let m3 := BZ2_bzDecompressInit.write m2 s 8 (encode 32 sourceLen)
  have f1 : BZ2_decompress.Frame (WindowWrites s) m m1 :=
    one m 0 (encodePtr source) (Or.inl (by simp))
  have f2 : BZ2_decompress.Frame (WindowWrites s) m1 m2 :=
    one m1 24 (encodePtr dest) (Or.inr ⟨by omega, by simp⟩)
  have f3 : BZ2_decompress.Frame (WindowWrites s) m2 m3 :=
    one m2 8 (encode 32 sourceLen) (Or.inl (by simp))
  have f4 : BZ2_decompress.Frame (WindowWrites s) m3
      (BZ2_bzDecompressInit.write m3 s 32 (encode 32 room)) :=
    one m3 32 (encode 32 room) (Or.inr ⟨by omega, by simp⟩)
  exact (show _ from (((f1.trans f2).trans f3).trans f4))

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
