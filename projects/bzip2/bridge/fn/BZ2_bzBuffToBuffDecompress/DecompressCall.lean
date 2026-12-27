import fn.BZ2_bzBuffToBuffDecompress.Lifted
import fn.BZ2_bzDecompressInit.Memory
import Bzip2.Bridge.Proofs.Ops

/-!
# The wrapper's one decompression call

The four assignments at `bzlib.c:1325-1328` install the input and output
windows. The call result selects one of the three terminal branches at
`bzlib.c:1331-1332`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Address Region)

/-- Memory after the wrapper installs the two window pointers. -/
def windowPointers (m : Mem) (s : Address) (dest source : Ptr) : Mem :=
  BZ2_bzDecompressInit.write
    (BZ2_bzDecompressInit.write m s 0 (encodePtr source)) s 24 (encodePtr dest)

/-- Memory after also installing the input length. -/
def windowInput (m : Mem) (s : Address) (dest source : Ptr)
    (sourceLen : BitVec 32) : Mem :=
  BZ2_bzDecompressInit.write (windowPointers m s dest source) s 8 (encode 32 sourceLen)

/-- Memory after the wrapper installs the two pointers and two window sizes. -/
def windows (m : Mem) (s : Address) (dest source : Ptr) (sourceLen : BitVec 32)
    (room : BitVec 32) : Mem :=
  BZ2_bzDecompressInit.write (windowInput m s dest source sourceLen) s 32 (encode 32 room)

/-- Stream-field stores cannot change a load from a different object. -/
theorem load_write_other (m : Mem) (s : Address) (b : Nat) (o : Int)
    (i : Nat) (bs : List Byte) (h : b ≠ s.block) (v : BitVec 32) (obj : Obj)
    (hm : m[b]? = some obj) (hl : obj.live = true) (ho : 0 ≤ o)
    (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (hv : decode 32 (readBytes obj.bytes o.toNat 4) = some v) :
    (load 32 (.mem b o) 4).run (BZ2_bzDecompressInit.write m s i bs) =
      .ok (Bits.ofBitVec v, BZ2_bzDecompressInit.write m s i bs) := by
  apply run_load (w := 32) (b := b) (o := o) (obj := obj) ?_ hl ho hn ha hv
  have he : s.block ≠ b := Ne.symm h
  simpa [BZ2_bzDecompressInit.write, Array.getElem?_modify, he] using hm

/-- The three stores before the `*destLen` read leave its four bytes intact when it belongs
to a caller object, distinct from the local stream. -/
theorem windowInput_readLen (m : Mem) (s : Address) (dest source : Ptr)
    (sourceLen room : BitVec 32) (b : Nat) (o : Int) (obj : Obj)
    (h : b ≠ s.block) (hm : m[b]? = some obj) (hl : obj.live = true) (ho : 0 ≤ o)
    (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (hv : decode 32 (readBytes obj.bytes o.toNat 4) = some room) :
    (load 32 (.mem b o) 4).run (windowInput m s dest source sourceLen) =
      .ok (Bits.ofBitVec room, windowInput m s dest source sourceLen) := by
  unfold windowInput windowPointers
  apply load_write_other _ _ _ _ _ _ h room obj ?_ hl ho hn ha hv
  have he : s.block ≠ b := Ne.symm h
  have h1 : (BZ2_bzDecompressInit.write m s 0 (encodePtr source))[b]? = some obj := by
    simpa [BZ2_bzDecompressInit.write, Array.getElem?_modify, he] using hm
  have h2 : (BZ2_bzDecompressInit.write
      (BZ2_bzDecompressInit.write m s 0 (encodePtr source)) s 24 (encodePtr dest))[b]? =
      some obj := by
    simpa [BZ2_bzDecompressInit.write, Array.getElem?_modify, he] using h1
  exact h2

/-- A stream-field store leaves the amount of live stack space unchanged. -/
theorem stackRoom_writeX {E : Env} {m : Mem} {X : Nat} (h : StackRoom E m X)
    (s : Address) (i : Nat) (bs : List Byte) :
    StackRoom E (BZ2_bzDecompressInit.write m s i bs) X := by
  apply h.of_same
  refine ⟨by simp [BZ2_bzDecompressInit.write], fun b => ?_⟩
  exact Mem.stackSize_modify m s.block
    (fun obj => { obj with bytes := writeBytes obj.bytes (s.offset + i) bs })
    (fun obj => ⟨rfl, rfl, Bzip2.Bridge.StackNeutral.writeBytes_size _ _ _⟩) b

/-- The wrapper's window stores keep the callee's 16-byte stack budget. -/
theorem windows_room {E : Env} {m : Mem} (h : StackRoom E m 16)
    (s : Address) (dest source : Ptr) (sourceLen room : BitVec 32) :
    StackRoom E (windows m s dest source sourceLen room) 16 := by
  unfold windows windowInput windowPointers
  exact stackRoom_writeX
    (stackRoom_writeX
      (stackRoom_writeX
        (stackRoom_writeX h s 0 (encodePtr source)) s 24 (encodePtr dest))
      s 8 (encode 32 sourceLen)) s 32 (encode 32 room)

/-- Run `bb27` from a result of the decompressor call. The next proof supplies
that result from `BZ2_bzDecompress.Spec` after establishing its `CallPre`.
This lemma covers every return status, including errors (`bzlib.c:1330-1332`). -/
theorem decompress_block (E : Env) (m : Mem) (s : Address)
    (dest destLen source : Ptr) (sourceLen room : BitVec 32)
    (region : Region m s 80)
    (readLen : (load 32 destLen 4).run (windowInput m s dest source sourceLen) =
      .ok (Bits.ofBitVec room, windowInput m s dest source sourceLen))
    (rb : BitVec 32) (m' : Mem)
    (hcall : (E.call "BZ2_bzDecompress" [.ptr s.ptr]).run
      (windows m s dest source sourceLen room) =
      .ok (.int 32 (Bits.ofBitVec rb), m')) (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
        (.bb27 dest destLen source (Bits.ofBitVec sourceLen) s.ptr)).run m =
        (Step.run (step E) fuel
          (if rb == (0 : BitVec 32) then .bb45 s.ptr
           else if rb == (4 : BitVec 32) then .bb39 destLen s.ptr
           else .bb53 s.ptr (Bits.ofBitVec rb))).run m' := by
  let m1 := BZ2_bzDecompressInit.write m s 0 (encodePtr source)
  let m2 := BZ2_bzDecompressInit.write m1 s 24 (encodePtr dest)
  let m3 := BZ2_bzDecompressInit.write m2 s 8 (encode 32 sourceLen)
  have halign := region.1
  have reg1 : Region m1 s 80 := region.after_write s 0 _
  have reg2 : Region m2 s 80 := reg1.after_write s 24 _
  have reg3 : Region m3 s 80 := reg2.after_write s 8 _
  have hg0 := BZ2_bzDecompressInit.run_gep_base region
  have hs0 := BZ2_bzDecompressInit.run_store_ptr_field region (i := 0)
    (by decide) (by decide) source
  have hg24 := BZ2_bzDecompressInit.run_gep_field reg1 (i := 24) (by decide)
  have hs24 := BZ2_bzDecompressInit.run_store_ptr_field reg1 (i := 24)
    (by decide) (by decide) dest
  have hg8 := BZ2_bzDecompressInit.run_gep_field reg2 (i := 8) (by decide)
  have hs8 := BZ2_bzDecompressInit.run_store_int_field reg2 (i := 8) (w := 32)
    (align := 8) (by decide) (by omega) sourceLen
  have hg32 := BZ2_bzDecompressInit.run_gep_field reg3 (i := 32) (by decide)
  have hs32 := BZ2_bzDecompressInit.run_store_int_field reg3 (i := 32) (w := 32)
    (align := 8) (by decide) (by omega) room
  simp only [Int.reduceToNat] at hs0 hs24 hs8 hs32
  have hs0' : (storePtr source s.ptr 8).run m = .ok ((), m1) := by
    simpa [Address.ptr] using hs0
  dsimp only [m1, m2, m3] at hg24 hs24 hg8 hs8 hg32 hs32 hs0'
  dsimp only [windowInput, windowPointers] at readLen
  dsimp only [windows, windowInput, windowPointers] at hcall
  rw [run_step_succ]
  simp only [step, bb27, run_bind, hg0, hs0', hg24, hs24, hg8, hs8,
    readLen, hg32, hs32, hcall, Val.asInt, ↓reduceDIte, Bits.run_switch, run_pure]
  by_cases h0 : rb = BitVec.ofNat 32 0
  · simp [h0]
    rfl
  · by_cases h4 : rb = BitVec.ofNat 32 4 <;>
      simp [h0, h4] <;> rfl

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
