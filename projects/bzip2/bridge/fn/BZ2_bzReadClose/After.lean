import fn.BZ2_bzReadClose.Spec
import fn.BZ2_bzReadClose.Whole
import fn.BZ2_bzRead.Spec

/-!
# `BZ2_bzReadClose`: its callers can meet the precondition

`Pre L` asks that the C library `L` owns nothing of the handle's objects. `BZ2_bzReadOpen` and
`BZ2_bzRead` say that of the handle's bytes, for every C library that meets the contract. So a
caller takes their `Spec`s for `whole L` (`Whole.lean`), which meets it if `L` does:

* `pre_after_read`: **after any call of `BZ2_bzRead`**, with any arguments and whatever it returned,
  decoding errors and a failed allocation included, `Pre` holds of the handle.
* `pre_after_open`: so it does after `BZ2_bzReadOpen`, for a handle that was never read.
* `BZ2_bzReadClose_after_read`, `BZ2_bzReadClose_after_open`: the call itself, made then.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Contract)
open Bzip2.Oracle.Stdio (Reply Handle)
open Bzip2.Bridge.Fn.BZ2_decompress (Reg)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Object)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt CloseIn errPtr)
open Bzip2.Bridge.Fn.BZ2_bzRead (Placed step_reg')

variable {E : Env} {L : Lib} {m m' : Mem}

/-! ## From whole objects to `Pre` -/

/-- A read handle apart from whole objects is one apart from the bytes in them. -/
theorem closeAt_whole {hb : Nat} {f : Ptr} {Y : BZ2_decompress.Layout}
    {p : BZ2_decompress.PState} {F : Bzip2.Oracle.Stdio.File} {c : Bzip2.Oracle.Stdio.Code}
    (h : CloseAt (whole L) hb f Y p F c m) : CloseAt L hb f Y p F c m :=
  { h with apart := fun b k i q => h.apart b k i (own_whole q) }

/-- **`Pre`, from what is known for `whole L`**: its last clause follows, because each object of a
handle has a byte of the handle's (`base_mine`). -/
theorem Pre.of_whole {a : Args} (ready : L.Ready m)
    (err : ∀ b o, a.err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
      ∀ k, o ≤ k → k < o + 4 → ¬ (whole L).Own m b k ∧ ¬ a.mine b k)
    (placed : a.handle ≠ none → Placed a.hb m)
    (read : ∀ h s, a.handle = some h → h.strm = .decompress s →
      CloseIn (whole L) a.hb a.f a.mine h m)
    (write : ∀ h w, a.handle = some h → h.strm = .compress w → WriteAt (whole L) a h m) :
    Pre L m a where
  ready := ready
  err b o e :=
    let ⟨r, al, ap⟩ := err b o e
    ⟨r, al, fun k k1 k2 => ⟨fun q => (ap k k1 k2).1 (own_whole q), (ap k k1 k2).2⟩⟩
  placed := placed
  read h s e hs :=
    let ⟨Y, s', hs', c, i⟩ := read h s e hs
    ⟨Y, s', hs', closeAt_whole c, i⟩
  write h w e hs :=
    let W := write h w e hs
    ⟨W.reg, W.writing, W.mine, fun k q => W.apart k (own_whole q), W.file⟩
  apart h s Y e hs c b o k q := by
    obtain ⟨Y', s', hs', c', -⟩ := read h s e hs
    rw [hs] at hs'
    obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs'
    exact c'.apart b 0 (base_mine c' (object_unique (a := a) c (closeAt_whole c') o)) ⟨k, q⟩

/-! ## After `BZ2_bzRead` -/

/-- The arguments of a call on the handle that the call `a` of `BZ2_bzRead`, made in `m` and
answered with `R`, has left. -/
def afterRead (m : Mem) (a : BZ2_bzRead.Args) (R : Reply ByteArray) (err : Option (Nat × Nat)) :
    Args where
  err := err
  handle := R.handle
  hb := a.hb
  f := a.f
  alloc := R.alloc
  mine := a.mine' m

/-- `BZ2_bzRead` never makes a handle, and never turns one for reading into one
for writing. -/
theorem read_handle (h : Option Handle) (buf : Bool) (len : Int)
    (al : Bzip2.Oracle.Stream.Alloc) (h' : Handle)
    (e : (Bzip2.Oracle.Stdio.read h buf len al).handle = some h') :
    ∃ h0, h = some h0 ∧ h0.writing = h'.writing := by
  rcases h with _ | h
  · cases e
  · refine ⟨h, rfl, ?_⟩
    unfold Bzip2.Oracle.Stdio.read at e
    dsimp only at e
    split at e
    · obtain rfl := Option.some.inj e; rfl
    · split at e
      · obtain rfl := Option.some.inj e; rfl
      · rename_i s hs
        split at e
        · obtain rfl := Option.some.inj e; rfl
        · obtain rfl := Option.some.inj e
          simp only [Handle.writing, hs]

/-- **After any call of `BZ2_bzRead` the handle can be closed.** `err` is the `bzerror` of the new
call: that of the old one, or another `int` that the caller had before it. -/
theorem pre_after_read {a : BZ2_bzRead.Args} {r : Bits 32} (pre : BZ2_bzRead.Pre E (whole L) m a)
    (post : BZ2_bzRead.Post (whole L) m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r m')
    (err : Option (Nat × Nat))
    (herr : ∀ b o, err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
      ∀ k, o ≤ k → k < o + 4 → ¬ (whole L).Own m b k ∧ ¬ a.mine b k) :
    Pre L m' (afterRead m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) err) := by
  have S := post.step
  have old := fun h' e => read_handle a.handle (a.buf != .null) a.len.toInt a.alloc h' e
  refine Pre.of_whole S.ready (fun b o e => ?_) (fun ne => ?_)
    (fun h s e hs => post.close h e (by simp only [Handle.writing, hs])) fun h w e hs => ?_
  · obtain ⟨r, al, own⟩ := herr b o e
    have lt := BZ2_bzDecompress.lt_of_reg r
    exact ⟨step_reg' S r (by omega) fun k k1 k2 => (own k k1 k2).1, al, fun k k1 k2 =>
      ⟨S.apart lt (own k k1 k2).1, fun c => c.elim (own k k1 k2).2 (Nat.not_le.mpr lt)⟩⟩
  · obtain ⟨h', e⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨h0, e0, -⟩ := old h' e
    obtain ⟨x, ad, hx, ha, pos, fits⟩ := pre.placed (by rw [e0]; nofun)
    obtain ⟨y, hy, sh, -⟩ := S.keeps a.hb 0 x hx ((BZ2_bzRead.handle_reg pre.toGiven e0).2.1 0)
    exact ⟨y, ad, hy, sh.addr.trans ha, pos, by rw [sh.size]; exact fits⟩
  · obtain ⟨h0, e0, w0⟩ := old h e
    cases hs0 : h0.strm with
    | decompress s => simp only [Handle.writing, hs, hs0] at w0; cases w0
    | compress w' =>
      obtain ⟨c, e1, W, -⟩ := post.write h0 w' e0 hs0
      have e : (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc).handle =
        some h := e
      rw [e1] at e
      obtain rfl := Option.some.inj e
      exact ⟨W.reg, W.writing, fun k => Or.inl (W.mine k), W.apart, W.file⟩

/-! ## After `BZ2_bzReadOpen` -/

/-- The arguments of a call on the handle `h` that a call `a` of `BZ2_bzReadOpen`, made in `m`, has
opened at `hb`. -/
def afterOpen (m : Mem) (a : BZ2_bzReadOpen.Args) (h : Handle) (hb : Nat)
    (al : Bzip2.Oracle.Stream.Alloc) : Args where
  err := a.err
  handle := some h
  hb := hb
  f := a.file
  alloc := al
  mine := fun b _ => m.size ≤ b

/-- **A handle that was never read can be closed.** `placed` is what C says of the address that
`malloc` gives. -/
theorem pre_after_open {a : BZ2_bzReadOpen.Args} {R : Reply Unit} {p : Ptr}
    (open_ : BZ2_bzReadOpen.Pre E (whole L) m a)
    (post : BZ2_bzReadOpen.Post E (whole L) m a R p m') {h : Handle}
    (e : R.handle = some h) (placed : ∀ hb, p = .mem hb 0 → Placed hb m') :
    ∃ hb, p = .mem hb 0 ∧ Pre L m' (afterOpen m a h hb R.alloc) := by
  obtain ⟨hb, _, _, ep, r, _⟩ := post.handleIn h e
  have S := post.step
  refine ⟨hb, ep, Pre.of_whole S.ready (fun b o e => ?_) (fun _ => placed hb ep) ?_ ?_⟩
  · obtain ⟨r, al, own⟩ := open_.err b o e
    have lt := BZ2_bzDecompress.lt_of_reg r
    exact ⟨step_reg' S r (by omega) own, al, fun k k1 k2 =>
      ⟨S.apart lt (own k k1 k2), Nat.not_le.mpr lt⟩⟩
  · rintro _ s ⟨⟩ -
    exact r.close
  · rintro _ w ⟨⟩ hs
    obtain ⟨Y, g, s, r, -⟩ := r
    rw [r.strm] at hs
    cases hs

/-! ## The call, made then -/

/-- **After any call of `BZ2_bzRead`, a failed one included, `BZ2_bzReadClose` refines the Oracle's
`readClose`**: `*bzerror`, everything freed, and every stream as it was. `err` is as in
`pre_after_read`. -/
theorem BZ2_bzReadClose_after_read (E : Env) (L : Lib) (hc : Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m m' : Mem) (a : BZ2_bzRead.Args) (r : Bits 32) (err : Option (Nat × Nat))
    (pre : BZ2_bzRead.Pre E (whole L) m a)
    (post : BZ2_bzRead.Post (whole L) m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r m')
    (herr : ∀ b o, err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
      ∀ k, o ≤ k → k < o + 4 → ¬ (whole L).Own m b k ∧ ¬ a.mine b k)
    (hs : StackRoom E m' 0) :
    let R := Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc
    ∃ m'', (∃ k ≤ fuelBound, ∀ fuel,
        (lifted E (fuel + k) (errPtr err) (afterRead m a R err).ptr).run m' = .ok ((), m'')) ∧
      Post L m' (afterRead m a R err) (Bzip2.Oracle.Stdio.readClose R.handle R.alloc) m'' :=
  BZ2_bzReadClose_refines E L hc dend dfree free m' _ hs (pre_after_read pre post err herr)

/-- **And after a `BZ2_bzReadOpen` that gave a handle.** -/
theorem BZ2_bzReadClose_after_open (E : Env) (L : Lib) (hc : Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m m' : Mem) (a : BZ2_bzReadOpen.Args) (R : Reply Unit) (p : Ptr)
    (open_ : BZ2_bzReadOpen.Pre E (whole L) m a)
    (post : BZ2_bzReadOpen.Post E (whole L) m a R p m') {h : Handle} (e : R.handle = some h)
    (placed : ∀ hb, p = .mem hb 0 → Placed hb m') (hs : StackRoom E m' 0) :
    ∃ hb m'', p = .mem hb 0 ∧
      (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) p).run m' = .ok ((), m'')) ∧
      Post L m' (afterOpen m a h hb R.alloc)
        (Bzip2.Oracle.Stdio.readClose (some h) R.alloc) m'' := by
  obtain ⟨hb, rfl, pre⟩ := pre_after_open open_ post e placed
  obtain ⟨m'', run, q⟩ := BZ2_bzReadClose_refines E L hc dend dfree free m' _ hs pre
  exact ⟨hb, m'', rfl, run, q⟩

end Bzip2.Bridge.Fn.BZ2_bzReadClose
