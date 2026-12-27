import fn.BZ2_bzerror.Lifted
import Bzip2.Bridge.Proofs.Ops
import Bzip2.Oracle.Stdio

/-!
# The one block of `BZ2_bzerror`, run

`BZ2_bzerror` (`bzlib.c:1562-1569`) is one block. `Inputs` is what its three accesses need, and
`BZ2_bzerror_returns` gives the pointer and the memory it leaves for each of the library's codes.
What the handle and the table are is in `Contract.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (Code)

/-- The value written by `BZ2_bzerror`: positive status codes count as success. -/
def selected (c : Code) : BitVec 32 :=
  let v := BitVec.ofInt 32 c.value
  if (0 : BitVec 32).slt v then 0 else v

/-- The table subscript computed by the lifted multiplication and sign extension. -/
def subscript (c : Code) : Int :=
  ((selected c * BitVec.ofInt 32 (-1)).signExtend 64).toInt

/-- Exactly the memory after the `*errnum` store. -/
def after (m : Mem) (eb eo : Nat) (errObj : Obj) (c : Code) : Mem :=
  m.set! eb { errObj with bytes := writeBytes errObj.bytes eo (encode 32 (selected c)) }

/-- What the three accesses need: the load of `lastErr` (`bzlib.c:1564`), the store to `*errnum`
(`bzlib.c:1567`) and the load of the table's entry `p` (`bzlib.c:1568`), which comes after the
store. `errnum` may share an object with the handle or the table. -/
structure Inputs (E : Env) (m : Mem) (hb ho eb eo : Nat) (c : Code) (p : Ptr) where
  handleObj : Obj
  errObj : Obj
  tableObj : Obj
  handle_at : m[hb]? = some handleObj
  handle_live : handleObj.live = true
  handle_fits : ho + 5100 ≤ handleObj.bytes.size
  handle_align : (ho + 5096) % 8 = 0
  lastErr : decode 32 (readBytes handleObj.bytes (ho + 5096) 4) =
    some (BitVec.ofInt 32 c.value)
  err_at : m[eb]? = some errObj
  err_live : errObj.live = true
  err_writable : errObj.writable = true
  err_fits : eo + 4 ≤ errObj.bytes.size
  err_align : eo % 4 = 0
  tableBlock : Nat
  tableOffset : Nat
  table_at : E.glob "bzlib.c:bzerrorstrings" = .mem tableBlock tableOffset
  table_obj : (after m eb eo errObj c)[tableBlock]? = some tableObj
  table_live : tableObj.live = true
  table_fits : tableOffset + 128 ≤ tableObj.bytes.size
  table_align : tableOffset % 8 = 0
  table_entry : decodePtr (readBytes tableObj.bytes
    (tableOffset + (subscript c).toNat * 8) 8) = some p

variable {E : Env} {m : Mem} {hb ho eb eo : Nat} {c : Code} {p : Ptr}

/-- Every code of the library gives a valid index in the sixteen-entry table. -/
theorem subscript_bounds (c : Code) : 0 ≤ subscript c ∧ subscript c < 16 := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- Multiplication by negative one cannot overflow for a library error code. -/
theorem selected_mul_safe (c : Code) :
    ¬ BitVec.smulOverflow (selected c) (BitVec.ofInt 32 (-1)) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

private theorem handle_gep (h : Inputs E m hb ho eb eo c p) :
    (gep (.mem hb ho) [5096]).run m = .ok (.mem hb (ho + 5096), m) := by
  rw [run_gep h.handle_at h.handle_live (by have := h.handle_fits; simp [inbounds]; omega)]
  simp

private theorem handle_load (h : Inputs E m hb ho eb eo c p) :
    (load 32 (.mem hb (ho + 5096)) 8).run m =
      .ok (BitVec.ofInt 32 c.value, m) :=
  run_load h.handle_at h.handle_live (by omega) (by exact_mod_cast h.handle_fits)
    (by exact_mod_cast h.handle_align) (by
      have e : ((ho : Int) + 5096).toNat = ho + 5096 := by omega
      simpa only [e] using h.lastErr)

private theorem select_code (m : Mem) (c : Code) :
    (Bits.select (Bits.slt (Bits.ofBitVec (0 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofInt 32 c.value))) (Bits.ofBitVec (0 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofInt 32 c.value))).run m =
      .ok (Bits.ofBitVec (selected c), m) := by
  simp only [bits_simp, Bits.run_select, selected]

private theorem err_store (h : Inputs E m hb ho eb eo c p) :
    (store (Bits.ofBitVec (selected c)) (.mem eb eo) 4).run m =
      .ok ((), after m eb eo h.errObj c) :=
  run_store h.err_at h.err_live h.err_writable (by omega)
    (by exact_mod_cast h.err_fits) (by exact_mod_cast h.err_align)

private theorem negate_code (h : Inputs E m hb ho eb eo c p) :
    (mul true false (Bits.ofBitVec (selected c))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run (after m eb eo h.errObj c) =
      .ok (Bits.ofBitVec (selected c * BitVec.ofInt 32 (-1)), after m eb eo h.errObj c) :=
  run_mul (nsw := true) (nuw := false) (by intro _; exact selected_mul_safe c) (by simp)

private theorem index_code (h : Inputs E m hb ho eb eo c p) :
    ((Bits.ofBitVec (selected c * BitVec.ofInt 32 (-1))).signExtend 64).index.run
      (after m eb eo h.errObj c) = .ok (subscript c, after m eb eo h.errObj c) := by
  simpa only [bits_simp, subscript] using
    Bits.run_index ((selected c * BitVec.ofInt 32 (-1)).signExtend 64)
      (after m eb eo h.errObj c)

private theorem table_inbounds (o n : Nat) (i : Int) (h0 : 0 ≤ i) (h16 : i < 16)
    (hn : o + 128 ≤ n) : inbounds n o [i * 8] = true := by
  simp [inbounds]
  omega

private theorem table_gep_generic (M : Mem) (g : Ptr) (b o : Nat) (obj : Obj) (i : Int)
    (hg : g = .mem b o) (hobj : M[b]? = some obj) (hl : obj.live = true)
    (hn : o + 128 ≤ obj.bytes.size) (h0 : 0 ≤ i) (h16 : i < 16) :
    (gep g [i * 8]).run M = .ok (.mem b (o + i * 8), M) := by
  subst g
  have e := run_gep hobj hl (table_inbounds o obj.bytes.size i h0 h16 hn)
  simpa using e

private theorem table_gep (h : Inputs E m hb ho eb eo c p) :
    (gep (E.glob "bzlib.c:bzerrorstrings") [subscript c * 8]).run
      (after m eb eo h.errObj c) =
      .ok (.mem h.tableBlock (h.tableOffset + subscript c * 8),
        after m eb eo h.errObj c) :=
  table_gep_generic _ _ _ _ _ _ h.table_at h.table_obj h.table_live h.table_fits
    (subscript_bounds c).1 (subscript_bounds c).2

private theorem table_load (h : Inputs E m hb ho eb eo c p) :
    (loadPtr (.mem h.tableBlock (h.tableOffset + subscript c * 8)) 8).run
      (after m eb eo h.errObj c) = .ok (p, after m eb eo h.errObj c) := by
  have hn := subscript_bounds c
  apply run_loadPtr h.table_obj h.table_live
  · omega
  · have := h.table_fits; omega
  · have := h.table_align; omega
  · have e : (h.tableOffset + subscript c * 8).toNat =
        h.tableOffset + (subscript c).toNat * 8 := by omega
    simpa only [e] using h.table_entry

/-- The one lifted block reads `lastErr`, writes the selected code, then reads its table entry.
The result and the entire final memory are determined. -/
theorem BZ2_bzerror_returns (E : Env) (m : Mem) (hb ho eb eo : Nat) (c : Code) (p : Ptr)
    (h : Inputs E m hb ho eb eo c p) (_hs : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 1) (.mem hb ho) (.mem eb eo)).run m =
      .ok (p, after m eb eo h.errObj c) := by
  simp only [lifted, run_step_succ, step, bb, run_bind,
    handle_gep h, handle_load h, select_code m c, err_store h,
    negate_code h, index_code h, table_gep h, table_load h, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzerror
