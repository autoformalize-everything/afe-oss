import fn.BZ2_bzread.Input
import fn.BZ2_bzread.Frame

/-!
# The result and memory of bzread

The wrapper hides the error code. Keep the full postcondition of bzRead
with that code as a witness, and relate its memory to the caller's memory
by the exact frame exit. In particular the bytes in the returned pair are
in the caller's buffer, and the handle's file survives the frame exit.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region)
open Bzip2.Oracle.Stdio (Reply Handle Code)
open Bzip2.Bridge.Fn.BZ2_decompress (At)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (bytesOf Carried Object)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseIn ReadIn Mine)

/-- Restore the private error code to the Oracle's public reply. -/
def inner (R : Reply (Int × ByteArray)) (c : Code) : Reply ByteArray :=
  ⟨some c, R.value.2, R.handle, R.file, R.alloc⟩

structure Post (E : Env) (L : Lib) (m : Mem) (a : Args) (R : Reply (Int × ByteArray))
    (r : Bits 32) (out : Mem) : Prop where
  value : r = Bits.ofBitVec (BitVec.ofInt 32 R.value.1)
  bytes : 0 < R.value.2.size →
    a.buf = .mem a.ob (a.oo : Int) ∧ At out a.ob a.oo (bytesOf R.value.2)
  step : L.Ready m → L.Step a.input.writes m out
  others : L.Others a.f m out
  ended : a.handle.lastErr = .streamEnd → out = killStack m.size (m.push (slot E m))
  called : a.handle.lastErr ≠ .streamEnd → ∃ mid c n, Returned L m.size mid out ∧
    BZ2_bzRead.Post L (m.push (slot E m)) (a.callArgs m) (inner R c) n mid

variable {E : Env} {L : Lib} {m mid out : Mem} {a : Args}
  {R : Reply (Int × ByteArray)} {r : Bits 32}

/-- Exiting the frame carries every object of the returned read handle.
The input bound excluded the local word, and new handle objects start
strictly after that word. -/
theorem carry_handle (ret : Returned L m.size mid out)
    {Y : BZ2_decompress.Layout} {s : BZ2_decompress.PState}
    {F : Bzip2.Oracle.Stdio.File} {c : Code}
    (h : BZ2_bzReadOpen.CloseAt L a.hb a.f Y s F c mid)
    (bound : ∀ b k, Mine a.hb Y s b k → (a.callArgs m).mine' (m.push (slot E m)) b k) :
    Carried (Object Y s) Region.none mid out := by
  intro b x obj get
  obtain ⟨k, mine⟩ := BZ2_bzRead.mine_of_object h obj
  have ne : b ≠ m.size := by
    rcases bound b k mine with ⟨lt, -⟩ | ge
    · exact Nat.ne_of_lt lt
    · rw [Array.size_push] at ge
      omega
  exact ⟨x, (ret.other b ne).trans get, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- After an actual read, the returning caller can close the handle even
on a decoding error. -/
theorem Post.closes (p : Post E L m a R r out) (ne : a.handle.lastErr ≠ .streamEnd)
    {h : Handle} (e : R.handle = some h) (w : h.writing = false) :
    CloseIn L a.hb a.f (a.input.mine' m) h out := by
  obtain ⟨mid, c, n, ret, post⟩ := p.called ne
  obtain ⟨Y, s, st, close, bound⟩ := post.close h e w
  refine ⟨Y, s, st, close.carry (carry_handle (a := a) ret close bound)
    (fun _ _ f => False.elim f) (fun _ _ ho => Or.inl (ret.own ▸ ho))
    (ret.holds _ _ _ close.file) close.opened, ?_⟩
  intro b k mine
  rcases bound b k mine with ⟨-, old⟩ | new
  · exact Or.inl old
  · rw [Array.size_push] at new
    exact Or.inr (by omega)

/-- If the decompressor has not halted, the returned handle is ready for
another read. This includes the file and the unread bytes. -/
theorem Post.next (p : Post E L m a R r out) (ne : a.handle.lastErr ≠ .streamEnd)
    {h : Handle} {s : BZ2_bzDecompress.OState} (e : R.handle = some h)
    (st : h.strm = .decompress s) (live : ∀ status, s.stage ≠ .halted status) :
    ReadIn L a.hb a.f a.verbosity (a.input.mine' m) h out := by
  obtain ⟨mid, c, n, ret, post⟩ := p.called ne
  obtain ⟨Y, g, state, read, bound⟩ := post.live h s e st live
  refine ⟨Y, g, state, read.carry (F' := h.file) (carry_handle (a := a) ret read.close bound)
    (fun _ _ f => False.elim f) (fun _ _ ho => Or.inl (ret.own ▸ ho))
    (ret.holds _ _ _ read.close.file) read.close.opened le_rfl, ?_⟩
  intro b k mine
  rcases bound b k mine with ⟨-, old⟩ | new
  · exact Or.inl old
  · rw [Array.size_push] at new
    exact Or.inr (by omega)

end Bzip2.Bridge.Fn.BZ2_bzread
