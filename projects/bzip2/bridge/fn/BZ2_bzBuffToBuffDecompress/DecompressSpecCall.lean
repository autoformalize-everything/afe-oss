import fn.BZ2_bzBuffToBuffDecompress.DecompressCall
import fn.BZ2_bzDecompress.Spec

/-!
# Calling the decompressor from the buffer wrapper

Once the wrapper's window stores establish `BZ2_bzDecompress.CallPre`, the
callee's `Spec` supplies the result of the one call at `bzlib.c:1330`. The
lifted `bb27` block then selects the matching terminal branch. This covers
error results as well as `BZ_OK` and `BZ_STREAM_END`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Region)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Call CallPre CallPost OState)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost)
open Bzip2.Oracle.Stream.Decompress (stepAt)

/-- The actual call in `bb27`, conditional only on the decompressor's public
`CallPre`. Its result and memory satisfy the callee's `CallPost`. -/
theorem decompress_block_spec (E : Env) (m : Mem) (s : Address)
    (dest destLen source : Ptr) (sourceLen room : BitVec 32)
    (region : Region m s 80)
    (readLen : (load 32 destLen 4).run (windowInput m s dest source sourceLen) =
      .ok (Bits.ofBitVec room, windowInput m s dest source sourceLen))
    (L : Layout) (g : Ghost) (state : OState) (c : Call)
    (hsp : L.sp = s.ptr)
    (hroom : StackRoom E (windows m s dest source sourceLen room) 16)
    (hpre : CallPre E L g state c (windows m s dest source sourceLen room))
    (hspec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress"))
    (fuel : Nat) :
    ∃ rb : BitVec 32, ∃ L' : Layout, ∃ g' : Ghost, ∃ m' : Mem,
      (Step.run (step E) (fuel + 1)
        (.bb27 dest destLen source (Bits.ofBitVec sourceLen) s.ptr)).run m =
        (Step.run (step E) fuel
          (if rb == (0 : BitVec 32) then .bb45 s.ptr
           else if rb == (4 : BitVec 32) then .bb39 destLen s.ptr
           else .bb53 s.ptr (Bits.ofBitVec rb))).run m' ∧
      CallPost L g state c (windows m s dest source sourceLen room)
        (stepAt state c.buf c.start c.avail c.room c.alloc) (Bits.ofBitVec rb) L' g' m' := by
  let mw := windows m s dest source sourceLen room
  have reads : BZ2_bzDecompress.Reads E [.ptr s.ptr] mw L g state c :=
    ⟨by simp [hsp], hpre⟩
  have pre : BZ2_bzDecompress.Pre E [.ptr s.ptr] mw := ⟨L, g, state, c, reads⟩
  obtain ⟨r, m', run, postAll⟩ := hspec.2 [.ptr s.ptr] mw hroom pre
  obtain ⟨rb, L', g', eqr, post⟩ := postAll L g state c reads
  have status := post.status
  rw [eqr, status] at run
  refine ⟨BitVec.ofInt 32 (stepAt state c.buf c.start c.avail c.room c.alloc).1.status.code,
    L', g', m', ?_, ?_⟩
  · exact decompress_block E m s dest destLen source sourceLen room region readLen _ m' run fuel
  · rw [status] at post
    exact post

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
