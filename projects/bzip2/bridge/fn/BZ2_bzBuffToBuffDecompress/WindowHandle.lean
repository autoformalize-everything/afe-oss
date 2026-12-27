import fn.BZ2_bzBuffToBuffDecompress.DecompressCall
import fn.BZ2_bzDecompress.BetweenState
import fn.BZ2_decompress.StateInit

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Handle)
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

/-- The four window stores avoid every byte of the freshly initialized
decompressor. The stream and DState are separate allocations (`bzlib.c:1325-1328`). -/
theorem windowWrites_initial_free (L : Layout) (s : BZ2_bzDecompressInit.Address)
    (small : Bool) (hsb : L.sb = s.block) (hso : L.s = s.offset)
    (hds : L.db ≠ L.sb) :
    ∀ b k, WindowWrites s b k →
      ¬ BZ2_bzDecompress.Kept L (BZ2_bzDecompressInit.initialState small).parser b k := by
  intro b k hw hk
  cases small <;>
    simp [WindowWrites, BZ2_bzDecompress.Kept,
      BZ2_bzDecompress.Held, BZ2_decompress.Bytes,
      BZ2_bzDecompressInit.initialState,
      Bzip2.Oracle.Stream.Decompress.Machine.State.init] at hw hk
  all_goals omega

/-- Installing the caller's windows preserves the initialized handle. -/
theorem windows_handle_initial (L : Layout) (g : Ghost)
    (small : Bool) (m : Mem) (s : BZ2_bzDecompressInit.Address)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (hsb : L.sb = s.block) (hso : L.s = s.offset) (hds : L.db ≠ L.sb)
    (h : Handle L g (BZ2_bzDecompressInit.initialState small) m) :
    Handle L g (BZ2_bzDecompressInit.initialState small)
      (windows m s dest source sourceLen room) :=
  h.frame (windows_frame m s dest source sourceLen room).growing
    (windowWrites_initial_free L s small hsb hso hds)

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
