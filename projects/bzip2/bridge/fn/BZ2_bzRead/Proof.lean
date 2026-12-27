import fn.BZ2_bzRead.Lifted
import Bzip2.Bridge.Proofs.Ops

/-! The null-handle return of `BZ2_bzRead` (`bzlib.c:1175-1176`). -/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge

private theorem run_ptrtoint_null (E : Env) (m : Mem) :
    (ptrtoint E 64 .null).run m =
      .ok (⟨0, BitVec.allOnes 64, .nullAddr⟩, m) := by
  simp [ptrtoint, run_usable (usable_null m)]

/-- With no error pointer and no handle, the parameter-error branch returns zero.
There are no objects to write, so the memory is unchanged. -/
theorem null_handle_null_error (E : Env) (m : Mem) (buf : Ptr) (len : Bits 32)
    (_hs : StackRoom E m 16) (fuel : Nat) :
    (lifted E (fuel + 5) .null .null buf len).run m =
      .ok (Bits.ofBitVec (0 : BitVec 32), m) := by
  have hnull : (Ptr.null != Ptr.null) = false := by decide
  have hbb : (step E (.bb .null .null buf len)).run m =
      .ok (.jump (.bb6 .null buf len .null), m) := by
    simp only [step, bb, run_bind, run_ptrNe (usable_null m) (usable_null m),
      hnull, Bits.run_branch, run_pure, ↓reduceIte]
    rfl
  have hbb6 : (step E (.bb6 .null buf len .null)).run m =
      .ok (.jump (.bb16 .null .null), m) := by
    have heq : Bits.eq (⟨0, BitVec.allOnes 64, .nullAddr⟩ : Bits 64)
        (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool true := by decide
    simp only [step, bb6, run_bind, run_ptrtoint_null, Bits.run_branch,
      heq, run_pure, ↓reduceIte]
  have hbb16 : (step E (.bb16 .null .null)).run m =
      .ok (.jump (.bb19 .null), m) := by
    simp only [step, bb16, run_bind, run_ptrNe (usable_null m) (usable_null m),
      hnull, Bits.run_branch, run_pure, ↓reduceIte]
    rfl
  have hbb19 : (step E (.bb19 .null)).run m =
      .ok (.jump (.bb171 (Bits.ofBitVec (0 : BitVec 32))), m) := by
    simp only [step, bb19, run_bind, run_ptrNe (usable_null m) (usable_null m),
      hnull, Bits.run_branch, run_pure, ↓reduceIte]
    rfl
  have hbb171 : (step E (.bb171 (Bits.ofBitVec (0 : BitVec 32)))).run m =
      .ok (.ret (Bits.ofBitVec (0 : BitVec 32)), m) := rfl
  simp only [lifted, run_step_succ, hbb, hbb6, hbb16, hbb19, hbb171]

/-- The same branch through the library entry point. -/
theorem entry_null_handle_null_error (E : Env) (m : Mem) (buf : Ptr)
    (len : BitVec 32) (hs : StackRoom E m 16) (fuel : Nat) :
    (entry E (fuel + 5) [.ptr .null, .ptr .null, .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
      .ok (.int 32 (Bits.ofBitVec (0 : BitVec 32)), m) := by
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, run_bind, run_pure,
    null_handle_null_error E m buf (Bits.ofBitVec len) hs fuel]

end Bzip2.Bridge.Fn.BZ2_bzRead
