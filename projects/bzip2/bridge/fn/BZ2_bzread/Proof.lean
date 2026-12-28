import fn.BZ2_bzread.Called
import fn.BZ2_bzread.CallBridge
import fn.BZ2_bzread.PostReturn
import fn.BZ2_bzRead.Spec

/-! # All three returns of BZ2_bzread (bzlib.c:1481-1491) -/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (bzread read)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (codeBits)

variable {E : Env} {L : Lib} {m : Mem} {a : Args}

theorem callee_room (hs : StackRoom E m 32) : StackRoom E (m.push (slot E m)) 16 := by
  unfold StackRoom at *
  rw [Mem.stackUse_push_stack m (slot E m) rfl rfl]
  have reserve : Mem.reserve (slot E m).bytes.size = 16 := by norm_num [slot, Mem.reserve]
  rw [reserve]
  omega

/-- Three blocks suffice on every path. The only library call is discharged
by bzRead's Spec after constructing its arguments and proving its Pre. -/
theorem refines (hc : BZ2_bzRead.Callees E L)
    (spec : BZ2_bzRead.Spec E (E.call "BZ2_bzRead"))
    (hs : StackRoom E m 32) (pre : Pre E L m a) :
    ∃ r out, (∀ fuel, (lifted E (fuel + 3) (.mem a.hb 0) a.buf
        (Bits.ofBitVec a.len)).run m = .ok (r, out)) ∧
      Post E L m a (bzread a.handle (a.buf != .null) a.len.toInt a.alloc) r out := by
  obtain ⟨o, get, live, size, last⟩ := pre.last
  obtain ⟨bits, test⟩ := code_end a.handle.lastErr
  by_cases he : a.handle.lastErr = .streamEnd
  · rw [bits.mpr he] at last
    rw [bzread, ite_eq_left (test.mpr he)]
    refine ⟨Bits.ofBitVec (0 : BitVec 32), killStack m.size (m.push (slot E m)),
      fun fuel => ended_run E m a.hb o a.buf _ get live size hs last (fuel + 1),
      ⟨rfl, ?_, ?_, ?_, fun _ => rfl, fun ne => absurd he ne⟩⟩
    · exact fun pos => absurd pos (Nat.lt_irrefl 0)
    · exact fun ready => (ended_step hc ready).1.mono fun _ _ w => False.elim w
    · exact fun d f F _ holds => (ended_step hc (hc.holds_ready holds)).2 d f F holds
  · rw [bzread, ite_eq_right (mt test.mp he)]
    have p := pushed_pre hc pre he
    obtain ⟨n, mid, call, post⟩ := spec L hc _ _ (callee_room hs) p
    obtain ⟨c, x, code, gx, lx, sx, dx⟩ :=
      read_error_slot (b := m.size) (o := 0) p post rfl
    rw [post.value] at call
    let q := read (some a.handle) (a.buf != .null) a.len.toInt a.alloc
    have run := called_run E m mid a.hb o a.buf a.len (codeBits a.handle.lastErr)
      (BitVec.ofNat 32 q.value.size) (codeBits c) x get live size hs last (mt bits.mp he)
      call gx lx sx dx
    rw [wrap_value (q := q) code] at run
    exact ⟨_, _, run, called_post hc (pre.given he).ready he post⟩

end Bzip2.Bridge.Fn.BZ2_bzread
