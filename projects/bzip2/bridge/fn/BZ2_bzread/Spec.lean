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

/-- The linked entry point returns the count for `BZ_OK` or `BZ_STREAM_END`,
and -1 for any other defined code, after the call at `bzlib.c:1485-1490`. -/
theorem entry_called (E : Env) (m m' : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : BitVec 32) (before n c : BitVec 32)
    (errObj : Obj) (hm : m[b]? = some o) (hl : o.live = true)
    (hz : 5100 ≤ o.bytes.size) (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some before)
    (hne : before ≠ 4)
    (hc : (E.call "BZ2_bzRead" [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
      .int 32 (Bits.ofBitVec len)]).run (m.push (slot E m)) =
        .ok (.int 32 (Bits.ofBitVec n), m'))
    (hm' : m'[m.size]? = some errObj) (hl' : errObj.live = true)
    (hz' : 4 ≤ errObj.bytes.size)
    (hd' : decode 32 (readBytes errObj.bytes 0 4) = some c) :
    ∀ fuel, (entry E (fuel + 3)
      [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
        .ok (.int 32 (Bits.ofBitVec
          (if c == 0 || c == 4 then n else BitVec.ofInt 32 (-1))),
          killStack m.size m') := by
  intro fuel
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind,
    called_run E m m' b o buf len before n c errObj hm hl hz hs hd hne hc hm' hl' hz' hd'
      fuel, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzread
