import fn.BZ2_bzread.Output

/-!
# The two code tests and the memory after the call

The code in the wrapper's private word selects the count or -1
(bzlib.c:1486-1490). The Oracle pair also selects the bytes to report.
On error the inner read already reports no bytes, even if the caller's
buffer was modified during decompression.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Code Reply)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (codeBits)

theorem code_end (c : Code) :
    (codeBits c = 4 ↔ c = .streamEnd) ∧ ((c == .streamEnd) = true ↔ c = .streamEnd) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

theorem code_count (c : Code) :
    (codeBits c == 0 || codeBits c == 4) =
      ((some c == some Code.ok) || (some c == some Code.streamEnd)) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- The non-ended branch of the Oracle's bzread. -/
def wrap (q : Reply ByteArray) : Reply (Int × ByteArray) :=
  { code := none
    value := if q.code == some .ok || q.code == some .streamEnd then (q.value.size, q.value)
      else (-1, .empty)
    handle := q.handle
    file := q.file
    alloc := q.alloc }

theorem wrap_value {q : Reply ByteArray} {c : Code} (hc : q.code = some c) :
    (if codeBits c == 0 || codeBits c == 4 then BitVec.ofNat 32 q.value.size
      else BitVec.ofInt 32 (-1)) = BitVec.ofInt 32 (wrap q).value.1 := by
  simp only [wrap, hc, code_count]
  split
  · exact (BitVec.ofInt_natCast ..).symm
  · rfl

variable {E : Env} {L : Lib} {a : Args} {m mid : Mem} {q : Reply ByteArray} {n : Bits 32}

theorem wrap_bytes
    (p : BZ2_bzRead.Post L (m.push (slot E m)) (a.callArgs m) q n mid) :
    (wrap q).value.2 = q.value := by
  simp only [wrap]
  split
  · rfl
  · rename_i fail
    exact (p.value_error (fun e => fail (by rw [e]; decide))
      (fun e => fail (by rw [e]; decide))).symm

theorem called_post (hc : BZ2_bzRead.Callees E L) (ready : L.Ready m)
    (ne : a.handle.lastErr ≠ .streamEnd)
    (p : BZ2_bzRead.Post L (m.push (slot E m)) (a.callArgs m) q n mid) :
    Post E L m a (wrap q) (Bits.ofBitVec (BitVec.ofInt 32 (wrap q).value.1))
      (killStack m.size mid) := by
  obtain ⟨ret, step, holds⟩ := return_step (V := a.input.writes) hc ready p.step
    (fun _ _ lt w => by
      rcases w with err | buf | mine
      · exact absurd err.1 (Nat.ne_of_lt lt)
      · obtain ⟨⟨h, s, reads⟩, region⟩ := buf
        exact Or.inr (Or.inl ⟨⟨h, s, reads.handle, reads.strm, reads.buf, reads.len⟩, region⟩)
      · exact Or.inr (Or.inr mine.2))
  have bytes := wrap_bytes p
  refine ⟨rfl, ?_, fun _ => step, ?_, fun e => absurd e ne, ?_⟩
  · rw [bytes]
    intro pos
    obtain ⟨ptr, data⟩ := p.bytes pos
    exact ⟨ptr, data.killStack _⟩
  · exact fun d f F nf hf => ret.holds d f F (p.others d f F nf (holds d f F hf))
  · intro _
    obtain ⟨c, code, _⟩ := p.code
    have eq : inner (wrap q) c = q := by
      unfold inner
      rw [bytes, ← code]
      rfl
    exact ⟨mid, c, n, ret, by rw [eq]; exact p⟩

end Bzip2.Bridge.Fn.BZ2_bzread
