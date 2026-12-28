import fn.BZ2_bzReadClose.Contract

/-!
# A footprint made of whole objects

`Stdio.Contract` lets the C library own any set of bytes `(b, k)`, also past the end of an object of
somebody else's (`Bzip2/Bridge/Stdio.lean`, "The footprint is a set of bytes"). `free` ends a whole
object, so what `BZ2_bzReadClose` asks of the handle's objects is that no `(b, k)` is the library's
(`Pre.apart`), and the contracts of `BZ2_bzReadOpen` and `BZ2_bzRead` say this only of the handle's
bytes.

`whole L` is the C library `L` with its footprint rounded up to whole objects: the same streams, the
same calls. **It meets the contract if `L` does** (`contract_whole`), and those functions' `Spec`s
hold for every C library that does. So a caller uses them for `whole L`, for which what they say of
bytes is about objects (`Pre.of_whole`), and gets `Pre L`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract AgreeOn)

/-- `L` with its footprint rounded up to whole objects. -/
def whole (L : Lib) : Lib := { L with Own := fun m b _ => ∃ k, L.Own m b k }

variable {E : Env} {L : Lib} {m m' : Mem}

theorem own_whole {b k : Nat} (h : L.Own m b k) : (whole L).Own m b k := ⟨k, h⟩

theorem buf_whole {b o n : Nat} {x : Obj} (h : (whole L).Buf m b o n x) : L.Buf m b o n x :=
  ⟨h.object_at, h.live, h.fits, fun i h1 h2 q => h.apart i h1 h2 (own_whole q)⟩

theorem cstr_whole {b o : Nat} {x : Obj} {s : List (BitVec 8)} (h : (whole L).CStr m b o x s) :
    L.CStr m b o x s := ⟨buf_whole h.buf, h.bytes, h.nonzero⟩

theorem step_whole {W : Region} (h : L.Step W m m') : (whole L).Step W m m' :=
  { ready := h.ready
    size_le := h.size_le
    keeps := fun b i o ho q => h.keeps b i o ho fun c => q (own_whole c)
    own := fun b _ ⟨k, hk⟩ => (h.own b k hk).imp_left fun c => ⟨k, c⟩
    stack := h.stack
    std := h.std }

theorem quiet_whole (h : L.Quiet m m') : (whole L).Quiet m m' := ⟨h.holds, h.opens⟩

theorem opened_whole {d : Stdio.Dir} {p : Ptr} {r : Option Bzip2.Oracle.Stdio.File}
    (h : L.Opened d p m m' r) : (whole L).Opened d p m m' r := by
  cases r <;> exact h

/-- To agree on whole objects is to agree on the bytes that the library has in them. -/
theorem agree_whole (h : AgreeOn ((whole L).Own m) m m') : AgreeOn (L.Own m) m m' :=
  ⟨h.size_le, fun b i o ho q => h.bytes b i o ho (own_whole q)⟩

/-- **The contract holds for whole objects too.** A caller is asked for more, that its buffers share
no object with the C library's bytes, and each call does what it did. -/
theorem contract_whole (h : Contract E L) : Contract E (whole L) where
  holds_ready := h.holds_ready
  opens_ready := h.opens_ready
  holds_usable := h.holds_usable
  opens_open := h.opens_open
  std_iff := h.std_iff
  std_load := h.std_load
  own_lt := fun r ⟨_, q⟩ => h.own_lt r q
  own_globals := fun r g hg e _ ⟨k, q⟩ => h.own_globals r g hg e k q
  frame := fun {m m'} r a => by
    obtain ⟨r', o, hs, st⟩ := h.frame r (agree_whole a)
    exact ⟨r', by funext b _; exact congrArg (fun O : Region => ∃ k, O b k) o, hs, st⟩
  frame_opens := fun r a => h.frame_opens r (agree_whole a)
  ferror := fun d f F m hh hc =>
    let ⟨r, m', e, z, hh', s, o⟩ := h.ferror d f F m hh hc
    ⟨r, m', e, z, hh', step_whole s, o⟩
  fgetc := fun f F m hh hc =>
    let ⟨m', e, hh', s, o⟩ := h.fgetc f F m hh hc
    ⟨m', e, hh', step_whole s, o⟩
  ungetc := fun f F c m m1 hh hc g e1 =>
    let ⟨r, m', e, hh', s, o⟩ := h.ungetc f F c m m1 hh hc g e1
    ⟨r, m', e, hh', step_whole s, o⟩
  fread := fun f F b o x n m hh hc hb w =>
    let ⟨m', x', e, hx, by_, hh', s, ot⟩ := h.fread f F b o x n m hh hc (buf_whole hb) w
    ⟨m', x', e, hx, by_, hh', step_whole s, ot⟩
  fwrite := fun f F b o x n bs m hh hc hb hn hd =>
    let ⟨m', e, hh', s, ot⟩ := h.fwrite f F b o x n bs m hh hc (buf_whole hb) hn hd
    ⟨m', e, hh', step_whole s, ot⟩
  fflush := fun f F m hh hc =>
    let ⟨r, m', e, hh', s, o⟩ := h.fflush f F m hh hc
    ⟨r, m', e, hh', step_whole s, o⟩
  fclose := fun d f F m hh hc hs =>
    let ⟨r, m', e, hh', s, o⟩ := h.fclose d f F m hh hc hs
    ⟨r, m', e, hh', step_whole s, o⟩
  fopen := fun b o x name b1 o1 x1 d r m c c1 op =>
    let ⟨p, m', e, q, s⟩ :=
      h.fopen b o x name b1 o1 x1 d r m (cstr_whole c) (cstr_whole c1) op
    ⟨p, m', e, opened_whole q, step_whole s⟩
  fdopen := fun fd b1 o1 x1 d r m c1 op =>
    let ⟨p, m', e, q, s⟩ := h.fdopen fd b1 o1 x1 d r m (cstr_whole c1) op
    ⟨p, m', e, opened_whole q, step_whole s⟩
  strcat := fun b o x s b1 o1 x1 t m r c c1 hb w ap =>
    let ⟨m', x', e, hx, by_, q, st⟩ :=
      h.strcat b o x s b1 o1 x1 t m r (cstr_whole c) (cstr_whole c1) (buf_whole hb) w ap
    ⟨m', x', e, hx, by_, quiet_whole q, step_whole st⟩
  strcmp := fun b o x s b1 o1 x1 t m r c c1 =>
    let ⟨v, m', e, z, q, st⟩ := h.strcmp b o x s b1 o1 x1 t m r (cstr_whole c) (cstr_whole c1)
    ⟨v, m', e, z, quiet_whole q, step_whole st⟩
  ctypeB := fun m r =>
    let ⟨q, t, m', e, l, tb, qu, st⟩ := h.ctypeB m r
    ⟨q, t, m', e, l, tb, quiet_whole qu, step_whole st⟩

end Bzip2.Bridge.Fn.BZ2_bzReadClose
