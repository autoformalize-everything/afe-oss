import fn.BZ2_bzread.Local

/-!
# From the caller's memory to the call at bzlib.c:1485

The wrapper reads lastErr before it knows whether to call BZ2_bzRead. Only
on the second path does it need the handle, buffer and tables described by
BZ2_bzRead.Given. The caller describes those in its own memory, with no
error word. The wrapper supplies that word and proves its separation here.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzread

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region AgreeOn)
open Bzip2.Oracle.Stdio (Handle)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (codeBits)
open Bzip2.Bridge.Fn.BZ2_bzRead (Given Reached InHeader Mallocs Table)

/-- A non-null handle, the C arguments, and their interpretation for the Oracle. -/
structure Args where
  handle : Handle
  hb : Nat
  f : Ptr
  verbosity : BitVec 32
  buf : Ptr
  ob : Nat
  oo : Nat
  len : BitVec 32
  alloc : Bzip2.Oracle.Stream.Alloc
  mine : Region

def Args.vals (a : Args) : List Val :=
  [.ptr (.mem a.hb 0), .ptr a.buf, .int 32 (Bits.ofBitVec a.len)]

/-- The handle and buffer as seen by the caller. -/
def Args.input (a : Args) : BZ2_bzRead.Args :=
  ⟨none, some a.handle, a.hb, a.f, a.verbosity, a.buf, a.ob, a.oo, a.len, a.alloc, a.mine⟩

/-- The caller's bound on the handle may include all future objects. Only
objects already present can belong to the handle when the wrapper starts. -/
def Args.callArgs (a : Args) (m : Mem) : BZ2_bzRead.Args :=
  { a.input with err := some (m.size, 0), mine := fun b k => b < m.size ∧ a.mine b k }

/-- On stream end only the live lastErr word is needed. The allocator
contract concerns the actual header reads, with the local word in scope. -/
structure Pre (E : Env) (L : Lib) (m : Mem) (a : Args) : Prop where
  last : ∃ o, m[a.hb]? = some o ∧ o.live = true ∧ 5100 ≤ o.bytes.size ∧
    decode 32 (readBytes o.bytes 5096 4) = some (codeBits a.handle.lastErr)
  given : a.handle.lastErr ≠ .streamEnd → Given E L m a.input
  heap : a.handle.lastErr ≠ .streamEnd → (∃ h s, a.input.Reads h s) →
    ∀ m1 db, Reached E (a.callArgs m) (m.push (slot E m)) m1 → InHeader a.hb db m1 →
      Mallocs E db m1 a.alloc

variable {E : Env} {L : Lib} {m : Mem} {a : Args}

/-- The fresh word cannot overlap a global table. -/
theorem pushed_table {ptr : Ptr} {n : Nat} {entry : Nat → BitVec 32}
    (t : Table m a.input ptr n entry) :
    Table (m.push (slot E m)) (a.callArgs m) ptr n entry := by
  obtain ⟨b, o, e, al, ⟨x, hx, hl, hs, ent⟩, nb, apart, -⟩ := t
  have lt := (Array.getElem?_eq_some_iff.mp hx).1
  exact ⟨b, o, e, al, ⟨x, BZ2_decompress.get_push hx _, hl, hs, ent⟩,
    nb, fun k h => apart k h.2, fun _ h => Nat.ne_of_lt lt h.1⟩

/-- Discharge every non-allocator premise of the call in the extended memory. -/
theorem pushed_given (hc : BZ2_bzRead.Callees E L) (g : Given E L m a.input) :
    Given E L (m.push (slot E m)) (a.callArgs m) := by
  obtain ⟨ready, own, holds, -⟩ :=
    hc.frame g.ready (AgreeOn.push (R := L.Own m) m (slot E m))
  refine
    { ready := ready
      err := pushed_error_pre E L m (a.callArgs m) hc g.ready rfl
        (fun _ _ h => Nat.lt_irrefl _ h.1)
      usable := pushed_usable E m _ g.usable
      placed := fun ne => pushed_placed E m _ (g.placed ne)
      read := ?_
      write := ?_
      loop := ?_ }
  · intro h s eh es
    obtain ⟨⟨Y, ghost, state, r, mine⟩, v⟩ := g.read h s eh es
    refine ⟨⟨Y, ghost, state, ?_, fun b k hk =>
      ⟨BZ2_bzRead.lt_of_object r.close (BZ2_bzRead.object_of_mine r.close hk), mine b k hk⟩⟩, v⟩
    refine r.carry (W := Region.none) (F' := h.file) ?_ (fun _ _ w => False.elim w)
      (fun _ _ ho => Or.inl (own ▸ ho)) (holds _ _ _ r.close.file) r.close.opened le_rfl
    exact fun b x _ hx => BZ2_decompress.preserves_push Region.none m (slot E m) b x hx
  · intro h w eh ew
    have wr := g.write h w eh ew
    exact ⟨pushed_reg E m _ _ _ wr.reg, wr.writing.push _,
      fun k => ⟨BZ2_bzDecompress.lt_of_reg wr.reg, wr.mine k⟩,
      fun k => by rw [own]; exact wr.apart k, holds _ _ _ wr.file⟩
  · intro h s reads
    have p := g.loop h s ⟨reads.handle, reads.strm, reads.buf, reads.len⟩
    have lt := BZ2_bzDecompress.lt_of_reg p.buf.2
    refine ⟨⟨p.buf.1, pushed_reg E m _ _ _ p.buf.2⟩, ?_, pushed_table p.crc,
      pushed_table p.rnums, p.size⟩
    intro k lo hi
    obtain ⟨lib, mine, -⟩ := p.buf_apart k lo hi
    exact ⟨by rw [own]; exact lib, fun c => mine c.2, fun c => Nat.ne_of_lt lt c.1⟩

/-- The wrapper establishes the callee's complete precondition. -/
theorem pushed_pre (hc : BZ2_bzRead.Callees E L) (p : Pre E L m a)
    (ne : a.handle.lastErr ≠ .streamEnd) :
    BZ2_bzRead.Pre E L (m.push (slot E m)) (a.callArgs m) := by
  refine ⟨pushed_given hc (p.given ne), ?_⟩
  rintro ⟨h, s, r⟩
  exact p.heap ne ⟨h, s, r.handle, r.strm, r.buf, r.len⟩

end Bzip2.Bridge.Fn.BZ2_bzread
