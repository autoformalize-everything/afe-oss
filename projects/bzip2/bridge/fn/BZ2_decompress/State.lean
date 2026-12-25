import fn.BZ2_decompress.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# The resumed decompressor's first bit-reader branches

`bb452` is the first `GET_BITS` loop head (`decompress.c:43-65`,
`decompress.c:195-198`). `bb452_step` reads `bsLive` and selects extraction
or refill. `bb468_step` reads `strm->avail_in` and selects the return path or
byte refill. Both preserve memory and live block arguments. Later arm proofs
can use the same shapes for the other expanded copies of `GET_BITS`.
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

/-- The refill arm tests `avail_in`; zero transfers to the common return path,
while a nonzero count enters the byte refill block (`decompress.c:54-56`). -/
theorem bb468_step (E : Env) (m : Mem) (b sb : Nat) (o so : Int)
    (obj streamObj : Obj) (i i370 : Ptr)
    (i401 i403 i405 i407 i409 i411 i413 i415 i417 i419 i421 i423
      i425 i427 i429 i431 i433 i435 i437 i439 i441 : Bits 32)
    (i443 i445 i447 : Ptr) (v : BitVec 32) (fuel : Nat)
    (hobj : m[b]? = some obj) (hlive : obj.live = true)
    (hgep0 : inbounds obj.bytes.size o [] = true)
    (hptr0 : 0 ≤ o) (hptrsize : o + 8 ≤ obj.bytes.size)
    (hptralign : o % 8 = 0)
    (hptr : decodePtr (readBytes obj.bytes o.toNat 8) = some (.mem sb so))
    (hstream : m[sb]? = some streamObj) (hstreamlive : streamObj.live = true)
    (hgep8 : inbounds streamObj.bytes.size so [8] = true)
    (h0 : 0 ≤ so + 8) (hsize : so + 8 + 4 ≤ streamObj.bytes.size)
    (halign : (so + 8) % 8 = 0)
    (hread : decode 32 (readBytes streamObj.bytes (so + 8).toNat 4) = some v) :
    (Step.run (step E) (fuel + 1)
      (.g0 (.bb468 (.mem b o) i i370 i401 i403 i405 i407 i409 i411 i413
        i415 i417 i419 i421 i423 i425 i427 i429 i431 i433 i435 i437
        i439 i441 i443 i445 i447))).run m =
      (Step.run (step E) fuel
        (if v == (0 : BitVec 32) then
          .g2 (.bb4782 i447 i445 i443 (Bits.phi i441) (Bits.phi i439)
            (Bits.phi i437) (Bits.phi i435) (Bits.phi i433) (Bits.phi i429)
            (Bits.phi i427) (Bits.phi i425) (Bits.phi i423) (Bits.phi i421)
            (Bits.phi i419) (Bits.phi i417) (Bits.phi i415) (Bits.phi i413)
            (Bits.phi i411) (Bits.phi i409) (Bits.phi i407) (Bits.phi i405)
            (Bits.phi i403) (Bits.phi i401) (Bits.ofBitVec (0 : BitVec 32))
            (.mem b o) i431)
        else
          .g0 (.bb475 (.mem b o) i i370 i401 i403 i405 i407 i409 i411 i413
            i415 i417 i419 i421 i423 i425 i427 i429 i431 i433 i435 i437
            i439 i441 i443 i445 i447))).run m := by
  have hg0 : (gep (.mem b o) []).run m = .ok (.mem b o, m) := by
    simpa using run_gep hobj hlive hgep0
  have hp : (loadPtr (.mem b o) 8).run m = .ok (.mem sb so, m) :=
    run_loadPtr hobj hlive hptr0 hptrsize hptralign hptr
  have hg8 : (gep (.mem sb so) [8]).run m = .ok (.mem sb (so + 8), m) :=
    run_gep hstream hstreamlive hgep8
  have hr : (load 32 (.mem sb (so + 8)) 8).run m =
      .ok (Bits.ofBitVec v, m) :=
    run_load hstream hstreamlive h0 hsize halign hread
  simp only [run_step_succ, step, step0, bb468, run_bind, hg0, hp, hg8, hr,
    Bits.eq_ofBitVec, Bits.run_branch]
  cases h : v == (0 : BitVec 32) <;> rfl

end Bzip2.Bridge.Fn.BZ2_decompress
