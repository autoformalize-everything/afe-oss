import fn.BZ2_bzwrite.Lifted
import fn.BZ2_bzwrite.Frame

/-! # From the local error code to the return value (bzlib.c:1499-1504) -/

namespace Bzip2.Bridge.Fn.BZ2_bzwrite

open Bzip2.Bridge
open Bzip2.Oracle.Stdio (Code)

/-- Testing the stored word for zero and testing the Oracle's code for success agree. -/
theorem code_tests (c : Code) :
    (BitVec.ofInt 32 c.value == 0) = decide (c = .ok) ∧
    (some c == some Code.ok) = decide (c = .ok) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError | unexpectedEof => decide

/-- Execute the one lifted block with the callee's return and the load from its out parameter. -/
theorem run_block {E : Env} {m t : Mem} {b buf : Ptr} {len : BitVec 32} {c : Code}
    (hs : StackRoom E m 5328)
    (call : (E.call "BZ2_bzWrite" [.ptr (.mem m.size 0), .ptr b, .ptr buf, .int 32 len]).run
      (inside E m) = .ok (.void, t))
    (read : (load 32 (.mem m.size 0) 4).run t = .ok (BitVec.ofInt 32 c.value, t))
    (fuel : Nat) :
    (lifted E (fuel + 1) b buf len).run m =
      .ok (BitVec.ofInt 32 (if c = .ok then len.toInt else -1), killStack m.size t) := by
  have room : Mem.stackUse m + Mem.reserve 4 ≤ E.stack := by
    unfold StackRoom at hs
    change Mem.stackUse m + 16 ≤ E.stack
    omega
  have alloc : (alloca E 4).run m = .ok (.mem m.size 0, inside E m) := run_alloca E 4 m room
  unfold lifted
  apply run_frame
  simp only [run_step_succ, step, bb, run_bind, alloc, call, read, Bits.eq_ofBitVec,
    Bits.run_select, run_pure, (code_tests c).1, decide_eq_true_eq]
  split <;> simp

end Bzip2.Bridge.Fn.BZ2_bzwrite
