import fn.BZ2_bzRead.Blocks
import fn.BZ2_bzRead.Heap
import fn.BZ2_bzRead.OracleLoop
import fn.myfeof.Spec

/-!
# `BZ2_bzRead`: what the loop keeps

`Inv σ m`: the memory `m` holds the Oracle's `ReadState` `σ`, at the head of a pass. `Rest` is the
part that does not need a decompressor that can go on: the output, and what has changed since the
call began, from the caller's memory `m0`. `Fixed` is what holds for the whole call.

* `Inv.lib`: a call of the C library, or a store into the input fields, keeps it.
* `Inv.quiet`: the same for a call that writes nothing (`ferror`, `myfeof`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle.Stdio (File Code Handle ReadState maxUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Frame GrowingFrame idx enc32_length
  encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState allocated bytesOf bytesOf_length advance)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr codeBits ErrOk ReadIn CloseIn CloseAt
  ReadAt Mine Unread)

/-- What holds for the whole call: the contracts of the callees, room for them on the stack, and
the precondition, for a call that comes to the loop with the handle `h0` on `s0`. -/
structure Fixed (E : Env) (L : Lib) (m0 : Mem) (a : Args) (h0 : Handle) (s0 : OState) : Prop where
  hc : Callees E L
  feof : myfeof.Spec E (E.call "myfeof")
  dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")
  room : StackRoom E m0 16
  pre : Given E L m0 a
  reads : a.Reads h0 s0

/-- The handle in the state `σ`, with the last code `c`. -/
def held (h0 : Handle) (σ : ReadState) (c : Code) : Handle :=
  { h0 with file := σ.file, strm := .decompress σ.state, unused := σ.unused, lastErr := c }

/-- The bytes that may have changed since the call began: the caller's of `Args.writes`, and new
objects. -/
def Args.changed (a : Args) (m0 : Mem) : Region := fun b k => a.writes b k ∨ m0.size ≤ b

/-- What the memory `m` holds of `σ` beside the decompressor. -/
structure Rest (L : Lib) (m0 : Mem) (a : Args) (h0 : Handle) (s0 : OState) (σ : ReadState)
    (m : Mem) : Prop where
  nextOut : At m a.hb 5040 (encodePtr (advance a.buf a.ob a.oo σ.out.size))
  availOut : At m a.hb 5048 (encode 32 (BitVec.ofNat 32 (a.len.toNat - σ.out.size)))
  outLe : σ.out.size ≤ a.len.toNat
  /-- The bytes delivered so far. -/
  bytes : 0 < σ.out.size → At m a.ob a.oo (bytesOf σ.out)
  step : L.Step (a.changed m0) m0 m
  others : L.Others a.f m0 m
  data : σ.file.data = h0.file.data
  pos : σ.file.pos ≤ max h0.file.pos h0.file.data.size
  allocs : σ.alloc.live + allocated s0.parser = a.alloc.live + allocated σ.state.parser

/-- **The invariant of the loop.** -/
structure Inv (L : Lib) (m0 : Mem) (a : Args) (h0 : Handle) (s0 : OState) (σ : ReadState)
    (m : Mem) : Prop extends Rest L m0 a h0 s0 σ m where
  /-- The handle is ready for the next call of `BZ2_bzDecompress`. -/
  handle : ReadIn L a.hb a.f a.verbosity (a.mine' m0) (held h0 σ .ok) m
  /-- In the header nothing has been allocated. -/
  header : σ.state.stage = .parsing → idx σ.state.parser.pc ≤ 3 → σ.alloc = a.alloc

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {h0 : Handle} {s0 : OState}

theorem Args.Reads.len_pos {h : Handle} {s : OState} (r : a.Reads h s) : 0 < a.len.toNat := by
  have := r.len
  rw [BitVec.toInt_eq_toNat_cond] at this
  have := a.len.isLt
  split at * <;> omega

/-! ## What `Fixed` gives -/

theorem Fixed.mine_hb (F : Fixed E L m0 a h0 s0) (k : Nat) : a.mine a.hb k := by
  obtain ⟨⟨Y, g, s, -, i⟩, -⟩ := F.pre.read h0 s0 F.reads.handle F.reads.strm
  exact i _ _ (Or.inl rfl)

/-- The bytes at `buf` are apart from everything else. -/
theorem Fixed.out_apart (F : Fixed E L m0 a h0 s0) {k : Nat} (h1 : a.oo ≤ k)
    (h2 : k < a.oo + a.len.toNat) :
    ¬ L.Own m0 a.ob k ∧ ¬ a.mine' m0 a.ob k ∧ ¬ errBytes a.err a.ob k := by
  obtain ⟨o1, o2, o3⟩ := (F.pre.loop h0 s0 F.reads).buf_apart k h1 h2
  have lt : a.ob < m0.size := BZ2_bzDecompress.lt_of_reg (F.pre.loop h0 s0 F.reads).buf.2
  exact ⟨o1, fun c => c.elim o2 fun c => by omega, o3⟩

theorem Fixed.ob_ne (F : Fixed E L m0 a h0 s0) : a.ob ≠ a.hb := fun e => by
  have := F.reads.len_pos
  exact (F.out_apart (Nat.le_refl _) (by omega)).2.1 (Or.inl (e ▸ F.mine_hb _))

theorem err_ok (pre : Given E L m0 a) : ErrOk a.err m0.size m0 := fun b o e =>
  let ⟨r, al, _⟩ := pre.err b o e
  ⟨r, al, BZ2_bzDecompress.lt_of_reg r⟩

/-- `bzerror`'s bytes are apart from the C library's and the handle's. -/
theorem err_apart (pre : Given E L m0 a) {b k : Nat} (h : errBytes a.err b k) :
    b < m0.size ∧ ¬ L.Own m0 b k ∧ ¬ a.mine b k := by
  rcases e : a.err with _ | ⟨b', o⟩
  · rw [e] at h; exact h.elim
  · rw [e] at h
    obtain ⟨rfl, h1, h2⟩ := h
    obtain ⟨r, -, i⟩ := pre.err _ _ e
    exact ⟨BZ2_bzDecompress.lt_of_reg r, i k h1 h2⟩

/-- `bzerror` still points to an `int` after a step. -/
theorem err_step (pre : Given E L m0 a) {W : Region} {m : Mem} (S : L.Step W m0 m) :
    ErrOk a.err m0.size m := fun b o e =>
  let ⟨r, al, i⟩ := pre.err b o e
  ⟨step_reg' S r (by omega) fun k h1 h2 => (i k h1 h2).1, al, BZ2_bzDecompress.lt_of_reg r⟩

/-! ## What `Inv` gives -/

variable {σ : ReadState} {m m' : Mem}

theorem CloseIn.reg {P : Nat → Nat → Prop} {hb : Nat} {f : Ptr} {h : Handle}
    (c : CloseIn L hb f P h m) : Reg m hb 0 5104 ∧ At m hb 0 (encodePtr f) ∧
      ∀ k, ¬ L.Own m hb k := by
  obtain ⟨Y, s, -, c, -⟩ := c
  obtain ⟨x, hx, l, w, -, s⟩ := c.object
  exact ⟨⟨x, hx, l, w, by omega⟩, c.handle, fun k => c.apart _ _ (Or.inl rfl)⟩

theorem Rest.stackRoom (r : Rest L m0 a h0 s0 σ m) (F : Fixed E L m0 a h0 s0) :
    StackRoom E m 16 := F.room.of_same r.step.stack

theorem Rest.out_reg (r : Rest L m0 a h0 s0 σ m) (F : Fixed E L m0 a h0 s0) :
    Reg m a.ob a.oo a.len.toNat :=
  step_reg' r.step (F.pre.loop h0 s0 F.reads).buf.2 F.reads.len_pos fun _ h1 h2 =>
    (F.out_apart h1 h2).1

theorem Rest.out_own (r : Rest L m0 a h0 s0 σ m) (F : Fixed E L m0 a h0 s0) {k : Nat}
    (h1 : a.oo ≤ k) (h2 : k < a.oo + a.len.toNat) : ¬ L.Own m a.ob k :=
  r.step.apart (BZ2_bzDecompress.lt_of_reg (F.pre.loop h0 s0 F.reads).buf.2) (F.out_apart h1 h2).1

/-- One more step, within what may change. -/
theorem changed_trans {W : Region} (S : L.Step (a.changed m0) m0 m) (S' : L.Step W m m')
    (hW : ∀ b k, W b k → a.changed m0 b k) : L.Step (a.changed m0) m0 m' :=
  (S.trans S').mono fun b k c => c.elim id (hW b k)

/-- The fields of the `bzFile` for the input: `buf`, `bufN`, `next_in` and `avail_in`. -/
def InFields (hb : Nat) : Region := fun b k =>
  b = hb ∧ (8 ≤ k ∧ k < 5012 ∨ 5016 ≤ k ∧ k < 5028)

/-- **A step into the input fields**, which may leave other input `u` and another state `F'` of the
file. -/
theorem Inv.lib (I : Inv L m0 a h0 s0 σ m) (F : Fixed E L m0 a h0 s0) {W : Region}
    (S : L.Step W m m') (hW : ∀ b k, W b k → InFields a.hb b k) (O : L.Others a.f m m')
    {F' : File} {u : ByteArray} (file : L.Holds .read a.f F' m') (opened : F'.closed = false)
    (data : F'.data = σ.file.data) (pos : F'.pos ≤ max h0.file.pos h0.file.data.size)
    (unread : Unread a.hb u m') (cr : u.size + σ.file.pos ≤ σ.unused.size + F'.pos) :
    Inv L m0 a h0 s0 { σ with file := F', unused := u } m' := by
  obtain ⟨Y, g, s, r, i⟩ := I.handle
  have own : ∀ k, ¬ L.Own m a.hb k := fun k => r.close.apart _ _ (Or.inl rfl)
  have keep : ∀ {o : Nat} {bs : List Byte}, At m a.hb o bs → 0 < bs.length → 5028 ≤ o →
      At m' a.hb o bs := fun ha hne h1 =>
    step_at' S ha hne (fun k _ _ => own k) fun k k1 k2 w => by
      have := (hW _ _ w).2
      omega
  have cred := r.credit
  have r' := read_update (F' := F') (c' := .ok) (u := u) r S
    (fun b k w _ => by
      obtain ⟨e, c⟩ := hW b k w
      exact ⟨e, by omega⟩) file opened
    (keep r.close.lastErr (by rw [enc32_length]; omega) (by omega)) unread
    (by simp only [held] at cred; omega)
  exact
    { nextOut := keep I.nextOut (by rw [encodePtr_length]; omega) (by omega)
      availOut := keep I.availOut (by rw [enc32_length]; omega) (by omega)
      outLe := I.outLe
      bytes := fun h => step_at' S (I.bytes h) (by rw [bytesOf_length]; exact h)
        (fun k k1 k2 => by
          rw [bytesOf_length] at k2
          have := I.outLe
          exact I.out_own F k1 (by dsimp only at k2; omega))
        (fun k _ _ w => F.ob_ne (hW _ _ w).1)
      step := changed_trans I.step S fun b k w =>
        Or.inl (Or.inr (Or.inr ((hW b k w).1 ▸ F.mine_hb k)))
      others := I.others.trans O
      data := data.trans I.data
      pos := pos
      allocs := I.allocs
      handle := ⟨Y, g, s, r', i⟩
      header := I.header }

/-- **`ferror` and `myfeof`** write nothing, and leave another state of the file. -/
theorem Inv.quiet (I : Inv L m0 a h0 s0 σ m) (F : Fixed E L m0 a h0 s0)
    (S : L.Step .none m m') (O : L.Others a.f m m') {F' : File}
    (file : L.Holds .read a.f F' m') (same : F'.data = σ.file.data ∧ F'.pos = σ.file.pos ∧
      F'.closed = σ.file.closed) : Inv L m0 a h0 s0 { σ with file := F' } m' := by
  obtain ⟨Y, g, s, r, i⟩ := id I.handle
  exact I.lib F S (fun _ _ w => w.elim) O file (same.2.2.trans r.close.opened) same.1
    (same.2.1 ▸ I.pos)
    (unread_step r.unread S (fun k => r.close.apart _ _ (Or.inl rfl)) fun _ _ _ w => w)
    (by rw [same.2.1])

/-- The file. -/
theorem Inv.file (I : Inv L m0 a h0 s0 σ m) :
    L.Holds .read a.f σ.file m ∧ σ.file.closed = false := by
  obtain ⟨Y, g, s, r, i⟩ := I.handle
  exact ⟨r.close.file, r.close.opened⟩

theorem Inv.unread (I : Inv L m0 a h0 s0 σ m) : Unread a.hb σ.unused m := by
  obtain ⟨Y, g, s, r, i⟩ := I.handle
  exact r.unread

theorem Inv.live (I : Inv L m0 a h0 s0 σ m) (status) : σ.state.stage ≠ .halted status := by
  obtain ⟨Y, g, s, r, i⟩ := I.handle
  have : s = σ.state := by
    have := r.strm
    simp only [held, Bzip2.Oracle.Stdio.Strm.decompress.injEq] at this
    exact this.symm
  exact this ▸ r.live status

theorem Inv.reg (I : Inv L m0 a h0 s0 σ m) : Reg m a.hb 0 5104 ∧
    At m a.hb 0 (encodePtr a.f) ∧ ∀ k, ¬ L.Own m a.hb k := CloseIn.reg I.handle.close

end

end Bzip2.Bridge.Fn.BZ2_bzRead
