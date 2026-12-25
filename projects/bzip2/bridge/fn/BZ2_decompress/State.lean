import fn.BZ2_decompress.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# The resumed decompressor's first bit-reader branch

`bb452` is the first `GET_BITS` loop head (`decompress.c:43-65`,
`decompress.c:195-198`). The lemma below steps this lifted block from a
concrete `DState` word containing `bsLive`. It preserves every live block
argument and the memory, and chooses the extraction or refill block using
the signed comparison performed by the C code. Later arm proofs can use the
same shape for the other expanded copies of `GET_BITS`.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge

/-- One step at the first expanded `GET_BITS` loop head. -/
theorem bb452_step (E : Env) (m : Mem) (b : Nat) (o : Int) (obj : Obj)
    (i i370 : Ptr)
    (i401 i403 i405 i407 i409 i411 i413 i415 i417 i419 i421 i423
      i425 i427 i429 i431 i433 i435 i437 i439 i441 : Bits 32)
    (i443 i445 i447 : Ptr) (v : BitVec 32) (fuel : Nat)
    (hobj : m[b]? = some obj) (hlive : obj.live = true)
    (hgep : inbounds obj.bytes.size o [36] = true)
    (h0 : 0 ≤ o + 36) (hsize : o + 36 + 4 ≤ obj.bytes.size)
    (halign : (o + 36) % 4 = 0)
    (hread : decode 32 (readBytes obj.bytes (o + 36).toNat 4) = some v) :
    (Step.run (step E) (fuel + 1)
      (.g0 (.bb452 (.mem b o) i i370 i401 i403 i405 i407 i409 i411 i413
        i415 i417 i419 i421 i423 i425 i427 i429 i431 i433 i435 i437
        i439 i441 i443 i445 i447))).run m =
      (Step.run (step E) fuel
        (if (8 : BitVec 32).sle v then
          .g0 (.bb456 (.mem b o) i i370 i401 i403 i405 i407 i409 i411 i413
            i415 i417 i419 i421 i423 i425 i427 i429 i431 i433 i435 i437
            i439 i441 i443 i445 i447)
        else
          .g0 (.bb468 (.mem b o) i i370 i401 i403 i405 i407 i409 i411 i413
            i415 i417 i419 i421 i423 i425 i427 i429 i431 i433 i435 i437
            i439 i441 i443 i445 i447))).run m := by
  have hg : (gep (.mem b o) [36]).run m = .ok (.mem b (o + 36), m) :=
    run_gep hobj hlive hgep
  have hr : (load 32 (.mem b (o + 36)) 4).run m =
      .ok (Bits.ofBitVec v, m) :=
    run_load hobj hlive h0 hsize halign hread
  simp only [run_step_succ, step, step0, bb452, run_bind, hg, hr,
    Bits.sle_ofBitVec, Bits.run_branch]
  cases h : (8 : BitVec 32).sle v <;> rfl

end Bzip2.Bridge.Fn.BZ2_decompress
