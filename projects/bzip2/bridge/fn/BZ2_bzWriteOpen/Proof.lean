import fn.BZ2_bzWriteOpen.Stack
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge

private theorem or_ofBool (a b : Bool) :
    Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- The branch condition for the parameter checks at `bzlib.c:928-932`. -/
def badParams (file : Ptr) (level verbosity workFactor : BitVec 32) : Bool :=
  (file == .null) || level.slt 1 || (9 : BitVec 32).slt level ||
    workFactor.slt 0 || (250 : BitVec 32).slt workFactor ||
    verbosity.slt 0 || (4 : BitVec 32).slt verbosity

/-- The parameter-error path with no error slot makes no memory change and never
calls stdio or an allocator (`bzlib.c:926-932`). -/
theorem bad_params_null_error (E : Env) (m : Mem) (file : Ptr)
    (_hs : StackRoom E m 0) (hfile : Usable m file)
    (level verbosity workFactor : BitVec 32)
    (hbad : badParams file level verbosity workFactor = true) (fuel : Nat) :
    (lifted E (fuel + 6) .null file level verbosity workFactor).run m =
      .ok (.null, m) := by
  simp only [badParams] at hbad
  simp only [lifted, run_step_succ, step, bb, bb7, bb11, bb25, bb28, bb94,
    run_bind, run_pure, run_ptrNe (usable_null m) (usable_null m),
    run_ptrEq hfile (usable_null m), bits_simp, or_ofBool,
    Bits.run_branch, hbad, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

/-- A null file is rejected before any stdio or allocation call. With a null error
pointer there is no store either (`bzlib.c:926-932`). -/
theorem null_file_null_error (E : Env) (m : Mem) (_hs : StackRoom E m 0)
    (level verbosity workFactor : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 6) .null .null level verbosity workFactor).run m =
      .ok (.null, m) := by
  simp only [lifted, run_step_succ, step, bb, bb7, bb11, bb25, bb28, bb94,
    run_bind, run_pure, run_ptrNe (usable_null m) (usable_null m),
    run_ptrEq (usable_null m) (usable_null m), bits_simp, or_ofBool,
    Bits.run_branch, BEq.rfl, bne_self_eq_false, Bool.false_eq_true,
    Bool.true_or, ↓reduceIte]

/-- A zero block size is rejected for any live file, before the stdio or allocator
calls (`bzlib.c:928-932`). The null error pointer leaves memory unchanged. -/
theorem zero_block_null_error (E : Env) (m : Mem) (b : Nat) (o : Int) (obj : Obj)
    (_hs : StackRoom E m 0) (hobj : m[b]? = some obj) (hlive : obj.live = true)
    (verbosity workFactor : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 6) .null (.mem b o) (0 : BitVec 32) verbosity workFactor).run m =
      .ok (.null, m) := by
  have hzero : BitVec.slt (0 : BitVec 32) 1 = true := by decide
  have hnonnull : (Ptr.mem b o == Ptr.null) = false := rfl
  simp only [lifted, run_step_succ, step, bb, bb7, bb11, bb25, bb28, bb94,
    run_bind, run_pure, run_ptrNe (usable_null m) (usable_null m),
    run_ptrEq (usable_mem hobj hlive) (usable_null m), bits_simp, or_ofBool,
    Bits.run_branch, hzero, hnonnull, bne_self_eq_false, Bool.false_eq_true,
    Bool.false_or, Bool.true_or, ↓reduceIte]

private def errorObj (obj : Obj) (o : Int) (v : BitVec 32) : Obj :=
  { obj with bytes := writeBytes obj.bytes o.toNat (encode 32 v) }

/-- A null file with a writable error slot returns a parameter error after writing
`BZ_OK` and then `BZ_PARAM_ERROR` to the slot (`bzlib.c:926-932`). -/
theorem null_file_error_slot (E : Env) (m : Mem) (b : Nat) (o : Int) (obj : Obj)
    (hs : StackRoom E m 0) (hobj : m[b]? = some obj)
    (hlive : obj.live = true) (hwrite : obj.writable = true)
    (h0 : 0 ≤ o) (hsize : o + 4 ≤ obj.bytes.size) (halign : o % 4 = 0)
    (level verbosity workFactor : BitVec 32) (fuel : Nat) :
    (lifted E (fuel + 8) (.mem b o) .null level verbosity workFactor).run m =
      .ok (.null, (m.set! b (errorObj obj o 0)).set! b
        (errorObj (errorObj obj o 0) o (BitVec.ofInt 32 (-2)))) := by
  let obj0 : Obj := errorObj obj o 0
  let m0 : Mem := m.set! b obj0
  have hobj0 : m0[b]? = some obj0 := by
    have hb : b < m.size := by
      by_contra hn
      have hge : m.size ≤ b := by omega
      simp [Array.getElem?_eq_none hge] at hobj
    simp [m0, Array.set!, hb]
  have hsize0 : o + 4 ≤ obj0.bytes.size := by
    simpa [obj0, errorObj, StackNeutral.writeBytes_size] using hsize
  have hrun0 := run_store hobj hlive hwrite h0 hsize halign
      (v := (0 : BitVec 32))
  have hrun1 := run_store hobj0 hlive hwrite h0 hsize0 halign
      (v := BitVec.ofInt 32 (-2))
  change (store (Bits.ofBitVec (0 : BitVec 32)) (.mem b o) 4).run m = .ok ((), m0) at hrun0
  let m1 : Mem := m0.set! b (errorObj obj0 o (BitVec.ofInt 32 (-2)))
  change (store (Bits.ofBitVec (BitVec.ofInt 32 (-2))) (.mem b o) 4).run m0 =
    .ok ((), m1) at hrun1
  have hnonnull : (Ptr.mem b o != Ptr.null) = true := rfl
  rw [show fuel + 8 = fuel + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb6, bb7, bb11, bb25, bb27,
    bb28, bb94, run_bind, run_pure,
    run_ptrNe (usable_mem hobj hlive) (usable_null m),
    run_ptrNe (usable_null m0) (usable_null m0),
    run_ptrEq (usable_null m0) (usable_null m0),
    run_ptrNe (usable_mem hobj0 hlive) (usable_null m0),
    run_ptrNe (usable_null m1) (usable_null m1),
    bits_simp, or_ofBool, Bits.run_branch, BEq.rfl, bne_self_eq_false,
    Bool.false_eq_true, hnonnull, Bool.true_or, ↓reduceIte, hrun0, hrun1]
  rfl

/-- The full parameter-error branch with a writable `bzerror` slot. The file must
remain usable after the initial `BZ_OK` store, as it does for a separate FILE
object (`bzlib.c:926-932`). -/
theorem bad_params_error_slot (E : Env) (m : Mem) (b : Nat) (o : Int) (obj : Obj)
    (file : Ptr) (_hs : StackRoom E m 0)
    (hobj : m[b]? = some obj) (hlive : obj.live = true)
    (hwrite : obj.writable = true) (h0 : 0 ≤ o)
    (hsize : o + 4 ≤ obj.bytes.size) (halign : o % 4 = 0)
    (hfile : Usable (m.set! b (errorObj obj o 0)) file)
    (level verbosity workFactor : BitVec 32)
    (hbad : badParams file level verbosity workFactor = true) (fuel : Nat) :
    (lifted E (fuel + 8) (.mem b o) file level verbosity workFactor).run m =
      .ok (.null, (m.set! b (errorObj obj o 0)).set! b
        (errorObj (errorObj obj o 0) o (BitVec.ofInt 32 (-2)))) := by
  let obj0 : Obj := errorObj obj o 0
  let m0 : Mem := m.set! b obj0
  have hobj0 : m0[b]? = some obj0 := by
    have hb : b < m.size := by
      by_contra hn
      have hge : m.size ≤ b := by omega
      simp [Array.getElem?_eq_none hge] at hobj
    simp [m0, Array.set!, hb]
  have hsize0 : o + 4 ≤ obj0.bytes.size := by
    simpa [obj0, errorObj, StackNeutral.writeBytes_size] using hsize
  have hrun0 := run_store hobj hlive hwrite h0 hsize halign
      (v := (0 : BitVec 32))
  have hrun1 := run_store hobj0 hlive hwrite h0 hsize0 halign
      (v := BitVec.ofInt 32 (-2))
  change (store (Bits.ofBitVec (0 : BitVec 32)) (.mem b o) 4).run m = .ok ((), m0) at hrun0
  let m1 : Mem := m0.set! b (errorObj obj0 o (BitVec.ofInt 32 (-2)))
  change (store (Bits.ofBitVec (BitVec.ofInt 32 (-2))) (.mem b o) 4).run m0 =
    .ok ((), m1) at hrun1
  have hnonnull : (Ptr.mem b o != Ptr.null) = true := rfl
  simp only [badParams] at hbad
  change Usable m0 file at hfile
  rw [show fuel + 8 = fuel + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [lifted, run_step_succ, step, bb, bb6, bb7, bb11, bb25, bb27,
    bb28, bb94, run_bind, run_pure,
    run_ptrNe (usable_mem hobj hlive) (usable_null m),
    run_ptrNe (usable_null m0) (usable_null m0),
    run_ptrEq hfile (usable_null m0),
    run_ptrNe (usable_mem hobj0 hlive) (usable_null m0),
    run_ptrNe (usable_null m1) (usable_null m1),
    bits_simp, or_ofBool, Bits.run_branch, hbad, bne_self_eq_false,
    Bool.false_eq_true, hnonnull, ↓reduceIte, hrun0, hrun1]
  rfl

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
