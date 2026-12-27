import fn.BZ2_bzCompress.Lifted
import fn.BZ2_bzCompressEnd.Spec
import Bzip2.Bridge.Proofs.Ops

/-! The checks at bzlib.c:411-414 read the same slots as teardown
(bzlib.c:471-474). Use its strict parameter predicate, including owner usability. -/

namespace Bzip2.Bridge.Fn.BZ2_bzCompress

open Bzip2.Bridge
open BZ2_bzCompressEnd (Address Slot PtrSlot ReadsPtr BadParameter)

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

/-- Each parameter error returns `BZ_PARAM_ERROR` and preserves memory. -/
theorem BZ2_bzCompress_param_error (E : Env) {m : Mem} {arg : Ptr}
    (h : BadParameter m arg) (_hs : StackRoom E m 5312) (act : Bits 32) (fuel : Nat) :
    (lifted E (fuel + 4) arg act).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | nullStream =>
    simp only [lifted, run_step_succ, step, bb, bb104, run_bind,
      run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, bits_simp, Bits.run_branch, ↓reduceIte, run_pure]
  | nullState ho hp =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb3, bb104, run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m), run_ptrEq (usable_null m) (usable_null m),
      bits_simp, Bits.run_branch, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, BEq.rfl]
  | wrongOwner ho hp hs hb hu hne =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb3, bb9, bb104,
      run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m),
      run_ptrEq (usable_mem hs hb.live) (usable_null m),
      run_ptrNe hu (usable_mem ho hp.live),
      bits_simp, Bits.run_branch, beq_iff_eq, bne_iff_ne, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_base hs hb, run_loadPtr hs hb, ite_eq_left hne]

/-- Block steps consumed by a guarded free. -/
theorem checked (E : Env) {m : Mem} {z s : Address}
    (state : ReadsPtr m z 48 s.ptr) (back : ReadsPtr m s 0 z.ptr)
    (act : Bits 32) (fuel : Nat) :
    (lifted E (fuel + 3) z.ptr act).run m =
      (Step.run (step E) fuel (.bb15 z.ptr act s.ptr)).run m := by
  obtain ⟨o, ho, hp⟩ := state
  obtain ⟨a, hs, hb⟩ := back
  change PtrSlot a s.offset z.ptr at hb
  simp only [Address.ptr] at hp hb ⊢
  simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb3, bb9,
    run_bind, run_pure, beq_iff_eq, reduceCtorEq, ↓reduceIte,
    gep_field (field := 48) ho hp.toSlot (by decide), run_loadPtr ho hp, gep_base hs hb,
    run_loadPtr hs hb, run_ptrEq (usable_mem ho hp.live) (usable_null m),
    run_ptrEq (usable_mem hs hb.live) (usable_null m),
    run_ptrNe (usable_mem ho hp.live) (usable_mem ho hp.live), bits_simp, Bits.run_branch,
    bne_self_eq_false]

end Bzip2.Bridge.Fn.BZ2_bzCompress
