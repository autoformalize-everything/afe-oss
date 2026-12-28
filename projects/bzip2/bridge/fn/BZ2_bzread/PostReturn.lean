import fn.BZ2_bzread.Spec
import fn.BZ2_bzread.CallBridge
import fn.BZ2_bzread.Local
import fn.BZ2_bzRead.Spec

/-!
# The wrapper's called return from `BZ2_bzRead.Post`

The callee's postcondition supplies the defined count and error code used at
`bzlib.c:1486-1490`. The remaining caller proof must construct `Pre` for the
fresh local slot and apply `BZ2_bzRead.Spec`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge

/-- The integer codes tested by the C wrapper are exactly the two Oracle
codes on which `bzread` returns the count (`bzlib.c:1486-1490`). -/
theorem code_count (c : Bzip2.Oracle.Stdio.Code) :
    (BZ2_bzReadOpen.codeBits c == 0 || BZ2_bzReadOpen.codeBits c == 4) =
      ((some c == some Bzip2.Oracle.Stdio.Code.ok) ||
        (some c == some Bzip2.Oracle.Stdio.Code.streamEnd)) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- Once `BZ2_bzRead` meets its postcondition, the wrapper returns the count
on codes 0 and 4, and -1 on every other code. -/
theorem entry_called_post (E : Env) (L : Bzip2.Bridge.Stdio.Lib)
    (m m' : Mem) (b : Nat) (obj : Obj) (buf : Ptr) (len before : BitVec 32)
    (a : BZ2_bzRead.Args) (R : Bzip2.Oracle.Stdio.Reply ByteArray) (r : Bits 32)
    (hm : m[b]? = some obj) (hl : obj.live = true) (hz : 5100 ≤ obj.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes obj.bytes 5096 4) = some before)
    (hne : before ≠ 4)
    (herr : a.err = some (m.size, 0))
    (hargs : a.vals = [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
      .int 32 (Bits.ofBitVec len)])
    (pre : BZ2_bzRead.Pre E L (m.push (slot E m)) a)
    (hcall : (E.call "BZ2_bzRead" a.vals).run (m.push (slot E m)) =
      .ok (.int 32 r, m'))
    (post : BZ2_bzRead.Post L (m.push (slot E m)) a R r m') :
    ∃ c : Bzip2.Oracle.Stdio.Code, R.code = some c ∧
      ∀ fuel, (entry E (fuel + 3)
        [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
          .ok (.int 32 (Bits.ofBitVec
            (if BZ2_bzReadOpen.codeBits c == 0 || BZ2_bzReadOpen.codeBits c == 4 then
              BitVec.ofNat 32 R.value.size else BitVec.ofInt 32 (-1))),
            killStack m.size m') := by
  obtain ⟨c, errObj, hcode, hm', hl', hz', hd'⟩ :=
    read_error_slot pre post herr
  have hc : (E.call "BZ2_bzRead" [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
      .int 32 (Bits.ofBitVec len)]).run (m.push (slot E m)) =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofNat 32 R.value.size)), m') := by
    rw [hargs] at hcall
    simpa only [post.value] using hcall
  refine ⟨c, hcode, ?_⟩
  exact entry_called E m m' b obj buf len before (BitVec.ofNat 32 R.value.size)
    (BZ2_bzReadOpen.codeBits c) errObj hm hl hz hs hd hne hc hm' hl'
    (by simpa using hz') hd'

/-- The called path using exactly `BZ2_bzRead.Spec`; the caller still has to
establish its `Pre` for the newly allocated local error slot. -/
theorem entry_called_spec (E : Env) (L : Bzip2.Bridge.Stdio.Lib)
    (m : Mem) (b : Nat) (obj : Obj) (buf : Ptr) (len before : BitVec 32)
    (a : BZ2_bzRead.Args)
    (hm : m[b]? = some obj) (hl : obj.live = true) (hz : 5100 ≤ obj.bytes.size)
    (hs : StackRoom E m 32)
    (hd : decode 32 (readBytes obj.bytes 5096 4) = some before)
    (hne : before ≠ 4)
    (herr : a.err = some (m.size, 0))
    (hargs : a.vals = [.ptr (.mem m.size 0), .ptr (.mem b 0), .ptr buf,
      .int 32 (Bits.ofBitVec len)])
    (hcallees : BZ2_bzRead.Callees E L)
    (pre : BZ2_bzRead.Pre E L (m.push (slot E m)) a)
    (hread : BZ2_bzRead.Spec E (E.call "BZ2_bzRead")) :
    ∃ (m' : Mem) (c : Bzip2.Oracle.Stdio.Code),
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc).code = some c ∧
      ∀ fuel, (entry E (fuel + 3)
        [.ptr (.mem b 0), .ptr buf, .int 32 (Bits.ofBitVec len)]).run m =
          .ok (.int 32 (Bits.ofBitVec
            (if BZ2_bzReadOpen.codeBits c == 0 || BZ2_bzReadOpen.codeBits c == 4 then
              BitVec.ofNat 32
                (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc).value.size
            else BitVec.ofInt 32 (-1))), killStack m.size m') := by
  have hroom : StackRoom E (m.push (slot E m)) 16 := by
    unfold StackRoom at *
    rw [Mem.stackUse_push_stack m (slot E m) rfl rfl]
    have hreserve : Mem.reserve (slot E m).bytes.size = 16 := by norm_num [slot, Mem.reserve]
    rw [hreserve]
    omega
  obtain ⟨r, m', hcall, post⟩ := hread L hcallees (m.push (slot E m)) a hroom pre
  obtain ⟨c, hc, hr⟩ := entry_called_post E L m m' b obj buf len before a
    (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r
    hm hl hz hs hd hne herr hargs pre hcall post
  exact ⟨m', c, hc, hr⟩

end Bzip2.Bridge.Fn.BZ2_bzread
