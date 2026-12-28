import fn.BZ2_bzread.Called
import Bzip2.Oracle.Stdio

/-!
# `BZ2_bzread`: proved branches

This module exposes the proved stream-ended case and combines both return
paths under an explicit callee result. `Called.lean` proves the lifted path
after that result, including count and error returns. A full `Spec` will
relate every return to `Bzip2.Oracle.Stdio.bzread` and use `BZ2_bzRead.Spec`.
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

/-- On the stream-end path the linked entry returns the Oracle wrapper's
count. This is the path at `bzlib.c:1484`; it never calls `BZ2_bzRead`. -/
theorem entry_ended_oracle (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len : BitVec 32) (h : Bzip2.Oracle.Stdio.Handle)
    (a : Bzip2.Oracle.Stream.Alloc) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some (4 : BitVec 32))
    (he : h.lastErr = .streamEnd) :
    ∀ fuel, (entry E (fuel + 2)
      [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofInt 32
          (Bzip2.Oracle.Stdio.bzread h (buf != .null) len.toInt a).value.1)),
          killStack m.size (m.push (slot E m))) := by
  have hbe : (Bzip2.Oracle.Stdio.Code.streamEnd ==
      Bzip2.Oracle.Stdio.Code.streamEnd) = true := by decide
  simpa [Bzip2.Oracle.Stdio.bzread, he, hbe] using
    entry_ended E m b o buf len hm hl hz hs hd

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

/-- The two returns of the wrapper, combined. Once the callee supplies a defined
count and writes a defined error code to the live local slot, every defined
`lastErr` leads to a return. The stream-end branch needs no callee result. -/
theorem entry_returns_given_call (E : Env) (m : Mem) (b : Nat) (o : Obj)
    (buf : Ptr) (len before : BitVec 32) (hm : m[b]? = some o)
    (hl : o.live = true) (hz : 5100 ≤ o.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes o.bytes 5096 4) = some before)
    (hcall : before ≠ 4 → ∃ (m' : Mem) (n c : BitVec 32) (errObj : Obj),
      (E.call "BZ2_bzRead" [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
        .int 32 (Bits.ofBitVec len)]).run (m.push (slot E m)) =
          .ok (.int 32 (Bits.ofBitVec n), m') ∧
      m'[m.size]? = some errObj ∧ errObj.live = true ∧
      4 ≤ errObj.bytes.size ∧
      decode 32 (readBytes errObj.bytes 0 4) = some c) :
    ∃ (r : BitVec 32) (m' : Mem), ∀ fuel,
      (entry E (fuel + 3)
        [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
          .ok (.int 32 (Bits.ofBitVec r), m') := by
  by_cases h : before = 4
  · subst before
    refine ⟨0, killStack m.size (m.push (slot E m)), fun fuel => ?_⟩
    convert entry_ended E m b o buf len hm hl hz hs hd (fuel + 1) using 1
  · obtain ⟨m', n, c, errObj, hc, hm', hl', hz', hd'⟩ := hcall h
    refine ⟨if c == 0 || c == 4 then n else BitVec.ofInt 32 (-1),
      killStack m.size m', fun fuel => ?_⟩
    exact entry_called E m m' b o buf len before n c errObj hm hl hz hs hd h
      hc hm' hl' hz' hd' fuel

end Bzip2.Bridge.Fn.BZ2_bzread
