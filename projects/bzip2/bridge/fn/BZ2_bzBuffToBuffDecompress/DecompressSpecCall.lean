import fn.BZ2_bzBuffToBuffDecompress.Input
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
      CallPost E L g state c (windows m s dest source sourceLen room)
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

/-- The `bb27` call reads the caller's original `*destLen` through the
successful Init allocation and the wrapper's window stores, and then uses the
decompressor's public `Spec` (`bzlib.c:1322-1332`). -/
theorem decompress_block_spec_caller (E : Env) (m : Mem) (b x : Nat) (o : Int) (obj : Obj)
    (a : Bzip2.Oracle.Stream.Alloc) (verbosity : BitVec 32) (small : Bool)
    (dest source : Ptr) (sourceLen room : BitVec 32)
    (hb : b < m.size) (hm : m[b]? = some obj) (hl : obj.live = true)
    (ho : 0 ≤ o) (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (hv : decode 32 (readBytes obj.bytes o.toNat 4) = some room)
    (L : Layout) (g : Ghost) (state : OState) (c : Call)
    (hsp : L.sp = (.mem m.size 0))
    (hregion : Region
      (BZ2_bzDecompressInit.resultMemory
        (allocation (callbacks.installed
          (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a)
        ⟨m.size, 0⟩ verbosity (some (BZ2_bzDecompressInit.initialState small)))
      ⟨m.size, 0⟩ 80)
    (hroom : StackRoom E
      (windows (BZ2_bzDecompressInit.resultMemory
        (allocation (callbacks.installed
          (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a)
        ⟨m.size, 0⟩ verbosity (some (BZ2_bzDecompressInit.initialState small)))
        ⟨m.size, 0⟩ dest source sourceLen room) 16)
    (hpre : CallPre E L g state c
      (windows (BZ2_bzDecompressInit.resultMemory
        (allocation (callbacks.installed
          (cleared (m.push (stream E m)) ⟨m.size, 0⟩) ⟨m.size, 0⟩) 64144 x a)
        ⟨m.size, 0⟩ verbosity (some (BZ2_bzDecompressInit.initialState small)))
        ⟨m.size, 0⟩ dest source sourceLen room))
    (hspec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress"))
    (fuel : Nat) :
    let s : Address := ⟨m.size, 0⟩
    let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
    let mi := BZ2_bzDecompressInit.resultMemory r s verbosity
      (some (BZ2_bzDecompressInit.initialState small))
    ∃ rb : BitVec 32, ∃ L' : Layout, ∃ g' : Ghost, ∃ m' : Mem,
      (Step.run (step E) (fuel + 1)
        (.bb27 dest (.mem b o) source (Bits.ofBitVec sourceLen) s.ptr)).run mi =
        (Step.run (step E) fuel
          (if rb == (0 : BitVec 32) then .bb45 s.ptr
           else if rb == (4 : BitVec 32) then .bb39 (.mem b o) s.ptr
           else .bb53 s.ptr (Bits.ofBitVec rb))).run m' ∧
      CallPost E L g state c (windows mi s dest source sourceLen room)
        (stepAt state c.buf c.start c.avail c.room c.alloc) (Bits.ofBitVec rb) L' g' m' := by
  let s : Address := ⟨m.size, 0⟩
  let r := allocation (callbacks.installed (cleared (m.push (stream E m)) s) s) 64144 x a
  let mi := BZ2_bzDecompressInit.resultMemory r s verbosity
    (some (BZ2_bzDecompressInit.initialState small))
  have readLen := initialized_readLen_caller E m b x o obj a verbosity
    (some (BZ2_bzDecompressInit.initialState small)) dest source sourceLen room
    hb hm hl ho hn ha hv
  exact decompress_block_spec E mi s dest (.mem b o) source sourceLen room hregion
    readLen L g state c hsp hroom hpre hspec fuel

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
