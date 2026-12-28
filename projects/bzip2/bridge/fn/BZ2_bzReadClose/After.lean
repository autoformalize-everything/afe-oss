import fn.BZ2_bzReadClose.Spec
import fn.BZ2_bzRead.Spec
import Bzip2.Bridge.Stdio.Model

/-!
# `BZ2_bzReadClose`: its callers can meet the precondition

* `pre_after_read`: **after any call of `BZ2_bzRead`**, with any arguments and whatever it returned,
  decoding errors and a failed allocation included, `Pre` holds of the handle.
* `pre_after_open`: so it does after `BZ2_bzReadOpen`, for a handle that was never read.
* `Closed.untouched_whole`, `Closed.untouched_header`: `Closed.streams` without its condition, for a
  C library whose footprint is made of whole objects, as `Model.lib`'s is (`model_whole`), and for a
  handle that has no block array yet, as after `BZ2_bzReadOpen` (`open_no_arrays`).
* `BZ2_bzReadClose_whole`: the complete lifted run and Oracle `Post` preserve every stream for
  any such whole-object C library, including after failed reads and allocated block arrays.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Reply Handle)
open Bzip2.Bridge.Fn.BZ2_decompress (Reg Layout)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState Object allocated)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (CloseAt)
open Bzip2.Bridge.Fn.BZ2_bzRead (Placed step_reg')

variable {E : Env} {L : Lib} {m m' : Mem}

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
theorem pre_after_read {a : BZ2_bzRead.Args} {r : Bits 32} (pre : BZ2_bzRead.Pre E L m a)
    (post : BZ2_bzRead.Post L m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r m')
    (err : Option (Nat × Nat))
    (herr : ∀ b o, err = some (b, o) → Reg m b o 4 ∧ o % 4 = 0 ∧
      ∀ k, o ≤ k → k < o + 4 → ¬ L.Own m b k ∧ ¬ a.mine b k) :
    Pre L m' (afterRead m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) err) := by
  have S := post.step
  have old := fun h' e => read_handle a.handle (a.buf != .null) a.len.toInt a.alloc h' e
  refine
    { ready := S.ready
      err := fun b o e => ?_
      placed := fun ne => ?_
      read := fun h s e hs => post.close h e (by simp only [Handle.writing, hs])
      write := fun h w e hs => ?_ }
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
    (open_ : BZ2_bzReadOpen.Pre E L m a) (post : BZ2_bzReadOpen.Post E L m a R p m') {h : Handle}
    (e : R.handle = some h) (placed : ∀ hb, p = .mem hb 0 → Placed hb m') :
    ∃ hb, p = .mem hb 0 ∧ Pre L m' (afterOpen m a h hb R.alloc) := by
  obtain ⟨hb, _, _, ep, r, _⟩ := post.handleIn h e
  have S := post.step
  refine ⟨hb, ep,
    { ready := S.ready
      err := fun b o e => ?_
      placed := fun _ => placed hb ep
      read := ?_
      write := ?_ }⟩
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

/-! ## The streams after the call -/

/-- The footprint is made of whole objects. -/
def Whole (L : Lib) : Prop := ∀ m b k, L.Own m b k → L.Own m b 0

/-- It is, for the C library of `Bzip2/Bridge/Stdio/Model.lean`. -/
theorem model_whole : Whole Stdio.Model.lib := fun _ _ _ h => h

variable {a : Args} {h : Handle} {s : OState} {live : Nat} {blocks : List Nat}

/-- **Every stream holds what it held**, for such a footprint. -/
theorem Closed.untouched_whole (c : Closed L m a h s live blocks m') (w : Whole L) :
    Untouched L m m' := c.streams fun b _ k => w m b k

/-- The exact object-level separation needed when closing a read handle. This places no
restriction on the footprint of objects outside that handle. -/
def HandleApart (L : Lib) (m : Mem) (a : Args) : Prop :=
  ∀ h s Y, a.handle = some h → h.strm = .decompress s →
    CloseAt L a.hb a.f Y s.parser h.file h.lastErr m →
    ∀ b, Object Y s.parser b → ∀ k, ¬ L.Own m b k

/-- The `Closed` result preserves every stream when the library owns no byte of any object
that the handle owns. -/
theorem Closed.untouched_apart (c : Closed L m a h s live blocks m')
    (apart : ∀ b ∈ blocks, ∀ k, ¬ L.Own m b k) : Untouched L m m' :=
  c.streams fun b hb k own => False.elim ((apart b hb k) own)

/-- With a whole-object stdio footprint, every successful close preserves the state of every
stream, including after a read that allocated block arrays. The result also retains the exact
`Post` relation to the Oracle and the bound on the lifted run. -/
theorem BZ2_bzReadClose_whole (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (whole : Whole L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m : Mem) (a : Args) (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (BZ2_bzReadOpen.errPtr a.err) a.ptr).run m = .ok ((), m')) ∧
      Post L m a (Bzip2.Oracle.Stdio.readClose a.handle a.alloc) m' ∧ Untouched L m m' := by
  obtain ⟨m', run, post⟩ := BZ2_bzReadClose_partial E L hc dend dfree free m a hs pre
  refine ⟨m', run, post, ?_⟩
  cases e : a.handle with
  | none =>
    exact (post.frame (fun h _ eh _ => by rw [e] at eh; cases eh)).2.1
  | some h =>
    cases sh : h.strm with
    | compress w =>
      exact (post.frame (fun h' s eh es => by
        rw [e] at eh
        obtain rfl := Option.some.inj eh
        rw [sh] at es
        cases es)).2.1
    | decompress s =>
      obtain ⟨_, _, blocks, closed⟩ := post.read h s e sh
      exact closed.untouched_whole whole

/-- The lifted close returns the Oracle's answer and preserves every stream if the C library
owns no byte of any of this handle's objects. The premise concerns this handle only, including
its allocated block arrays after an unsuccessful read. -/
theorem BZ2_bzReadClose_apart (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (apart : HandleApart L m a)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (hs : StackRoom E m 0) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (BZ2_bzReadOpen.errPtr a.err) a.ptr).run m = .ok ((), m')) ∧
      Post L m a (Bzip2.Oracle.Stdio.readClose a.handle a.alloc) m' ∧ Untouched L m m' := by
  obtain ⟨m', run, post⟩ := BZ2_bzReadClose_partial E L hc dend dfree free m a hs pre
  refine ⟨m', run, post, ?_⟩
  cases e : a.handle with
  | none =>
    exact (post.frame (fun h _ eh _ => by rw [e] at eh; cases eh)).2.1
  | some h =>
    cases sh : h.strm with
    | compress w =>
      exact (post.frame (fun h' s eh es => by
        rw [e] at eh
        obtain rfl := Option.some.inj eh
        rw [sh] at es
        cases es)).2.1
    | decompress s =>
      obtain ⟨_, _, blocks, closed⟩ := post.read h s e sh
      obtain ⟨Y, at_, _⟩ := closed.memory
      exact closed.untouched_apart fun b hb k =>
        apart h s Y e sh at_ b ((closed.all Y at_ b).mp hb) k

/-- The call interface exports full Oracle close behavior when every object owned by the read
handle is separate from the stdio footprint. This includes handles whose read allocated block
arrays, regardless of the read's return code. -/
theorem entry_apart (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) (m : Mem) (a : Args)
    (hs : StackRoom E m 0) (pre : Pre L m a) (apart : HandleApart L m a) :
    ∃ m', (entry E fuel a.vals).run m = .ok (.void, m') ∧
      Post L m a (Bzip2.Oracle.Stdio.readClose a.handle a.alloc) m' ∧
      Untouched L m m' := by
  obtain ⟨m', ⟨k, hk, run⟩, post, untouched⟩ :=
    BZ2_bzReadClose_apart E L hc apart dend dfree free hs pre
  have e := run (fuel - k)
  rw [Nat.sub_add_cancel (Nat.le_trans hk hfuel)] at e
  refine ⟨m', ?_, post, untouched⟩
  simp only [entry, Args.vals, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **And for a handle without block arrays**: its two objects are apart from the C library's
bytes as a whole (`CloseAt.apart`). -/
theorem Closed.untouched_header (c : Closed L m a h s live blocks m') {Y : Layout}
    (at_ : CloseAt L a.hb a.f Y s.parser h.file h.lastErr m) (none_ : allocated s.parser = 0) :
    Untouched L m m' := by
  refine c.streams fun b hb k o => absurd o (at_.apart b k ?_)
  unfold allocated at none_
  have t : s.parser.hasTt = false := by cases e : s.parser.hasTt <;> simp_all
  have l : s.parser.hasLl16 = false := by cases e : s.parser.hasLl16 <;> simp_all
  have l4 : s.parser.hasLl4 = false := by cases e : s.parser.hasLl4 <;> simp_all
  rcases (c.all Y at_ b).mp hb with rfl | rfl | ⟨q | q, -⟩ | ⟨q, -⟩
  · exact Or.inl at_.place.sb
  · exact Or.inr (Or.inl rfl)
  · rw [t] at q; cases q
  · rw [l] at q; cases q
  · rw [l4] at q; cases q

/-- The handle that `BZ2_bzReadOpen` gives has none. -/
theorem open_no_arrays (f : Option Bzip2.Oracle.Stdio.File) (v sm : Int) (u : Option ByteArray)
    (n : Int) (al : Bzip2.Oracle.Stream.Alloc) {h : Handle} {s : OState}
    (e : (Bzip2.Oracle.Stdio.readOpen f v sm u n al).handle = some h)
    (hs : h.strm = .decompress s) : allocated s.parser = 0 := by
  unfold Bzip2.Oracle.Stdio.readOpen Bzip2.Oracle.Stream.Decompress.init at e
  repeat' split at e
  all_goals cases e
  rename_i init
  obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs
  split at init
  · cases init
  · cases init
    rfl

/-- Closing a read handle before it has allocated block arrays preserves every stdio stream,
for every library satisfying `Stdio.Contract`. This also covers the null and writing cases. -/
theorem BZ2_bzReadClose_no_arrays (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m : Mem) (a : Args) (hs : StackRoom E m 0) (pre : Pre L m a)
    (empty : ∀ h s, a.handle = some h → h.strm = .decompress s → allocated s.parser = 0) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (BZ2_bzReadOpen.errPtr a.err) a.ptr).run m = .ok ((), m')) ∧
      Post L m a (Bzip2.Oracle.Stdio.readClose a.handle a.alloc) m' ∧ Untouched L m m' := by
  obtain ⟨m', run, post⟩ := BZ2_bzReadClose_partial E L hc dend dfree free m a hs pre
  refine ⟨m', run, post, ?_⟩
  cases e : a.handle with
  | none =>
    exact (post.frame (fun h _ eh _ => by rw [e] at eh; cases eh)).2.1
  | some h =>
    cases sh : h.strm with
    | compress w =>
      exact (post.frame (fun h' s eh es => by
        rw [e] at eh
        obtain rfl := Option.some.inj eh
        rw [sh] at es
        cases es)).2.1
    | decompress s =>
      obtain ⟨_, _, blocks, closed⟩ := post.read h s e sh
      obtain ⟨Y, at_, _⟩ := closed.memory
      exact closed.untouched_header at_ (empty h s e sh)

/-- A successful `BZ2_bzReadOpen` can be followed immediately by a close. The new handle has
no block arrays, so every stream is preserved under the general stdio contract. -/
theorem BZ2_bzReadClose_after_open (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m m' : Mem) (a : BZ2_bzReadOpen.Args) (R : Reply Unit) (p : Ptr)
    (open_ : BZ2_bzReadOpen.Pre E L m a)
    (hR : R = Bzip2.Oracle.Stdio.readOpen a.oracleFile a.verbosity.toInt a.small.toInt
      a.bytes a.nUnused.toInt a.alloc)
    (post : BZ2_bzReadOpen.Post E L m a R p m') {h : Handle}
    (e : R.handle = some h) (placed : ∀ hb, p = .mem hb 0 → Placed hb m')
    (hs : StackRoom E m' 0) :
    ∃ hb, p = .mem hb 0 ∧
      ∃ m'', (∃ k ≤ fuelBound, ∀ fuel,
        (lifted E (fuel + k) (BZ2_bzReadOpen.errPtr a.err)
          (afterOpen m a h hb R.alloc).ptr).run m' = .ok ((), m'')) ∧
        Post L m' (afterOpen m a h hb R.alloc)
          (Bzip2.Oracle.Stdio.readClose (some h) R.alloc) m'' ∧ Untouched L m' m'' := by
  obtain ⟨hb, hp, next⟩ := pre_after_open open_ post e placed
  refine ⟨hb, hp, ?_⟩
  exact BZ2_bzReadClose_no_arrays E L hc dend dfree free m'
    (afterOpen m a h hb R.alloc) hs next (fun h' s eh sh => by
      change some h = some h' at eh
      obtain rfl := Option.some.inj eh
      apply open_no_arrays a.oracleFile a.verbosity.toInt a.small.toInt a.bytes
        a.nUnused.toInt a.alloc
      · rw [← hR]
        exact e
      · exact sh)

/-- After any completed read, including a decoding error or a failed allocation, closing the
remaining handle returns the Oracle's answer and preserves every stream when the C library's
footprint is made of whole objects. The close run has bounded fuel. -/
theorem BZ2_bzReadClose_after_read_whole (E : Env) (L : Lib) (hc : Stdio.Contract E L)
    (whole : Whole L)
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) (free : Frees E)
    (m m' : Mem) (a : BZ2_bzRead.Args) (r : Bits 32)
    (pre : BZ2_bzRead.Pre E L m a)
    (post : BZ2_bzRead.Post L m a
      (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r m')
    (hs : StackRoom E m' 0) :
    ∃ m'', (∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (BZ2_bzReadOpen.errPtr a.err)
        (afterRead m a (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null)
          a.len.toInt a.alloc) a.err).ptr).run m' = .ok ((), m'')) ∧
      Post L m' (afterRead m a (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null)
        a.len.toInt a.alloc) a.err)
        (Bzip2.Oracle.Stdio.readClose
          (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc).handle
          (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc).alloc) m'' ∧
      Untouched L m' m'' := by
  have next := pre_after_read (E := E) pre post a.err pre.err
  exact BZ2_bzReadClose_whole E L hc whole dend dfree free m'
    (afterRead m a (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null)
      a.len.toInt a.alloc) a.err) hs next

end Bzip2.Bridge.Fn.BZ2_bzReadClose
