import fn.BZ2_bzDecompress.Lifted
import fn.BZ2_bzDecompressEnd.Spec
import Bzip2.Bridge.Proofs.Ops

/-! The three parameter checks at `bzlib.c:812-815`. -/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (BadParameter PtrSlot Slot)

private theorem run_loadPtr {m : Mem} {obj : Obj} {b off : Nat} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj off p) :
    (loadPtr (.mem b off) 8).run m = .ok (p, m) := by
  have hsize : (off : Int) + 8 ≤ obj.bytes.size := by exact_mod_cast h.fits
  have halign : (off : Int) % 8 = 0 := by exact_mod_cast h.aligned
  exact Bzip2.Bridge.run_loadPtr hobj h.live (by omega) hsize halign
    (by simpa only [Int.toNat_natCast] using h.value)

private theorem gep_field {m : Mem} {obj : Obj} {b off : Nat} {field : Int}
    (hobj : m[b]? = some obj) (h : Slot obj (off + field.toNat)) (hd : 0 ≤ field) :
    (gep (.mem b off) [field]).run m =
      .ok (.mem b ((off + field.toNat : Nat) : Int), m) := by
  have hs := h.fits
  rw [run_gep hobj h.live (by simp [inbounds]; omega)]
  simp [Int.toNat_of_nonneg hd]

private theorem gep_base {m : Mem} {obj : Obj} {b off : Nat} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj off p) :
    (gep (.mem b off) []).run m = .ok (.mem b off, m) := by
  have hs := h.fits
  rw [run_gep hobj h.live (by simp [inbounds]; omega)]
  simp

/-- Each failed parameter check returns `BZ_PARAM_ERROR`, without touching memory. -/
theorem BZ2_bzDecompress_param_error (E : Env) {m : Mem} {arg : Ptr}
    (_hs : StackRoom E m 16) (h : BadParameter m arg) (fuel : Nat) :
    (lifted E (fuel + 4) arg).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | nullStream =>
    simp only [lifted, run_step_succ, step, bb, bb125, run_bind,
      run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, bits_simp, Bits.run_branch, ↓reduceIte, run_pure]
  | nullState ho hp =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb3, bb125,
      run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m),
      run_ptrEq (usable_null m) (usable_null m),
      bits_simp, Bits.run_branch, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide), run_loadPtr ho hp, BEq.rfl]
  | wrongOwner ho hp hs hb hu hne =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb3, bb9, bb125,
      run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m),
      run_ptrEq (usable_mem hs hb.live) (usable_null m),
      run_ptrNe hu (usable_mem ho hp.live),
      bits_simp, Bits.run_branch, beq_iff_eq, bne_iff_ne, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_base hs hb, run_loadPtr hs hb, ite_eq_left hne]

end Bzip2.Bridge.Fn.BZ2_bzDecompress
