import fn.BZ2_bzerror.Spec
import Bzip2.Bridge.Proofs.Ops

namespace Bzip2.Bridge.Fn.BZ2_bzerror

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (Code)

variable {E : Env} {m : Mem} {hb ho eb eo : Nat} {c : Code} {p : Ptr}

/-- Every library error code gives a valid index in the sixteen-entry table. -/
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
theorem bzerror_returns (E : Env) (m : Mem) (hb ho eb eo : Nat) (c : Code) (p : Ptr)
    (h : Inputs E m hb ho eb eo c p) (_hs : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 1) (.mem hb ho) (.mem eb eo)).run m =
      .ok (p, after m eb eo h.errObj c) := by
  simp only [lifted, run_step_succ, step, bb, run_bind,
    handle_gep h, handle_load h, select_code m c, err_store h,
    negate_code h, index_code h, table_gep h, table_load h, run_pure]

/-- L1: for every represented library error code, the lifted function terminates without UB. -/
theorem bzerror_safe (E : Env) (m : Mem) (hb ho eb eo : Nat) (c : Code) (p : Ptr)
    (h : Inputs E m hb ho eb eo c p) (hs : StackRoom E m 0) :
    ∃ k, ∀ fuel, ∃ r m',
      (lifted E (fuel + k) (.mem hb ho) (.mem eb eo)).run m = .ok (r, m') :=
  ⟨1, fun fuel => ⟨p, after m eb eo h.errObj c, bzerror_returns E m hb ho eb eo c p h hs fuel⟩⟩

/-- With one block of fuel the entry meets the contract exported to callers. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  intro args m hs pre
  obtain ⟨hb, ho, eb, eo, c, p, rfl, ⟨h⟩⟩ := pre
  refine ⟨.ptr p, after m eb eo h.errObj c, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
    simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, run_pure,
      bzerror_returns E m hb ho eb eo c p h hs n]
  · exact ⟨hb, ho, eb, eo, c, p, rfl, h, rfl, rfl⟩

end Bzip2.Bridge.Fn.BZ2_bzerror
