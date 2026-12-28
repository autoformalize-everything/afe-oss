import fn.BZ2_bzWriteClose64.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# First return of `BZ2_bzWriteClose64`

The null handle and null error pointer take the short return in `bzlib.c:1033-1034`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge

/-- A null handle with no error slot returns without changing memory, for every choice of
`abandon` and counter pointers. -/
theorem null_handle_null_error (E : Env) (m : Mem) (_hs : StackRoom E m 5312)
    (abandon : Bits 32) (inLo inHi outLo outHi : Ptr) (fuel : Nat) :
    (lifted E (fuel + 4) .null .null abandon inLo inHi outLo outHi).run m =
      .ok ((), m) := by
  simp only [lifted, run_step_succ, step, bb, bb8, bb11, bb178,
    run_bind, run_pure, run_ptrEq (usable_null m) (usable_null m),
    run_ptrNe (usable_null m) (usable_null m), BEq.rfl,
    bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte]

/-- With a null handle and a valid non-null error slot, the first `BZ_SETERR(BZ_OK)`
stores zero in that slot and returns without dereferencing the four counter pointers. -/
theorem null_handle_error (E : Env) (m : Mem) (_hs : StackRoom E m 5312)
    (b : Nat) (o : Int) (obj : Obj) (hobj : m[b]? = some obj)
    (hl : obj.live = true) (hw : obj.writable = true)
    (h0 : 0 ≤ o) (hn : o + 4 ≤ obj.bytes.size) (ha : o % 4 = 0)
    (abandon : Bits 32) (inLo inHi outLo outHi : Ptr) (fuel : Nat) :
    (lifted E (fuel + 5) (.mem b o) .null abandon inLo inHi outLo outHi).run m =
      .ok ((), m.set! b
        { obj with bytes := writeBytes obj.bytes o.toNat (encode 32 (0 : BitVec 32)) }) := by
  have hu : Usable m (.mem b o) := usable_mem hobj hl
  have hs := run_store (v := (0 : BitVec 32)) hobj hl hw h0 hn ha
  have hb : (Ptr.mem b o != Ptr.null) = true := rfl
  simp only [lifted, run_step_succ, step, bb, bb8, bb10, bb11, bb178,
    run_bind, run_pure, run_ptrEq (usable_null m) (usable_null m),
    run_ptrNe hu (usable_null m), hs,
    run_ptrNe (usable_null _) (usable_null _),
    Bits.run_branch, BEq.rfl, hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
