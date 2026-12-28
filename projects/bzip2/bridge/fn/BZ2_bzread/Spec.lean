import fn.BZ2_bzread.Called

/-!
# `BZ2_bzread`: proved branches

This module exposes the proved stream-ended case to callers. `Called.lean`
proves the full lifted path after a callee result, including count and error
returns. A full `Spec` will relate every return to `Bzip2.Oracle.Stdio.bzread`
and use `BZ2_bzRead.Spec` at the call.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge

/-- `entry`, as the linked library calls it, returns zero on a stream-ended
handle without consulting the buffer, length, or callee (`bzlib.c:1484`). -/
theorem entry_ended (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : BitVec 32) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some (4 : BitVec 32)) :
    ∀ fuel, (entry E (fuel + 2)
      [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
        .ok (.int 32 (Bits.ofBitVec (0 : BitVec 32)),
          killStack m.size (m.push (slot E m))) := by
  intro fuel
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind,
    ended_run E m b o buf (Bits.ofBitVec len) hm hl hz hs hd fuel, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzread
