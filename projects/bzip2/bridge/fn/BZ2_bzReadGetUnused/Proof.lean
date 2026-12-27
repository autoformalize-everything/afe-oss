import fn.BZ2_bzReadGetUnused.Blocks
import fn.BZ2_bzReadGetUnused.Contract
import fn.BZ2_bzReadGetUnused.Handle

/-!
# `BZ2_bzReadGetUnused` refines the Oracle (`bzlib.c:1224-1241`)

`runs`: from `Pre`, the call returns within `fuelBound` blocks, with `Post` of the Oracle's
`Stdio.readGetUnused`. One case for each return: `null_case` (`bzlib.c:1231-1232`) and
`handle_case`, which takes the sequence error (`bzlib.c:1233-1234`), the parameter error
(`bzlib.c:1235-1236`) and success (`bzlib.c:1238-1240`) from the memory each leaves.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib AgreeOn)
open Bzip2.Oracle.Stdio (Code Handle Reply maxUnused readGetUnused)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Disj Bytes Frame frame_put at_put)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes ErrOk setErr setErr_frame setErr_at codeBits
  CloseAt ReadAt Mine)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- Enough blocks for every return. -/
def fuelBound : Nat := 9

/-- The C's test of `lastErr` (`bzlib.c:1233`) is the Oracle's. -/
theorem codeBits_end (c : Code) : (codeBits c != (4 : BitVec 32)) = (c != .streamEnd) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- The Oracle's test, as a proposition. -/
theorem bne_end (c : Code) : (c != .streamEnd) = decide (c ≠ .streamEnd) := by
  cases c with
  | stream s => cases s <;> decide
  | ioError => decide
  | unexpectedEof => decide

/-- The Oracle's answers for a handle: `lastErr` is not `BZ_STREAM_END`, -/
theorem oracle_sequence {h : Handle} (atEnd : h.lastErr ≠ .streamEnd) (p : Bool)
    (al : Bzip2.Oracle.Stream.Alloc) : readGetUnused (some h) p al =
      Bzip2.Oracle.Stdio.setErr (some h) .sequenceError none al := by
  simp only [readGetUnused, bne_end, atEnd, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

/-- it is, and a pointer is null, -/
theorem oracle_param {h : Handle} (atEnd : h.lastErr = .streamEnd)
    (al : Bzip2.Oracle.Stream.Alloc) : readGetUnused (some h) false al =
      Bzip2.Oracle.Stdio.setErr (some h) .paramError none al := by
  simp only [readGetUnused, bne_end, atEnd, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, Bool.not_false, ↓reduceIte]

/-- or it is and neither is. -/
theorem oracle_ok {h : Handle} (atEnd : h.lastErr = .streamEnd)
    (al : Bzip2.Oracle.Stream.Alloc) : readGetUnused (some h) true al =
      Bzip2.Oracle.Stdio.setErr (some h) .ok (some h.unused) al := by
  simp only [readGetUnused, bne_end, atEnd, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte]

/-- A frame outside the C library's bytes is unnoticed by it. -/
theorem library_frame {L : Lib} (hc : Unnoticed L) {W : Nat → Nat → Prop} {m m' : Mem}
    (ready : L.Ready m) (G : Frame W m m') (apart : ∀ b k, W b k → ¬ L.Own m b k) :
    L.Ready m' ∧ L.Own m' = L.Own m ∧ (∀ d f F, L.Holds d f F m → L.Holds d f F m') ∧
      ∀ d f, L.Std d f m → L.Std d f m' :=
  hc ready ⟨le_of_eq G.size.symm, fun b i o hb ho =>
    let ⟨o', h2, l2, w2, k2, s2, a2, e2⟩ := G.obj b o hb
    ⟨o', h2, ⟨s2, k2, l2, w2, a2⟩, e2 i fun w => apart b i w ho⟩⟩

/-- A frame ends no object and makes none. -/
theorem alive_frame {W : Nat → Nat → Prop} {m m' : Mem} (G : Frame W m m') (b : Nat) :
    Alive m' b ↔ Alive m b := by
  constructor
  · rintro ⟨o', h', l'⟩
    have lt := (Array.getElem?_eq_some_iff.mp h').1
    rw [G.size] at lt
    obtain ⟨o2, h2, l2, _⟩ := G.obj b _ (Array.getElem?_eq_getElem lt)
    rw [h'] at h2
    cases h2
    exact ⟨_, Array.getElem?_eq_getElem lt, l2 ▸ l'⟩
  · rintro ⟨o, h, l⟩
    obtain ⟨o2, h2, l2, _⟩ := G.obj b o h
    exact ⟨o2, h2, l2.trans l⟩

theorem Pre.errOk {L : Lib} {m : Mem} {a : Args} (pre : Pre L m a) : ErrOk a.err m.size m :=
  fun b o e =>
    let ⟨r, al⟩ := pre.err b o e
    ⟨r, al, by obtain ⟨x, hx, _⟩ := r; exact (Array.getElem?_eq_some_iff.mp hx).1⟩

/-- The first return: a null handle (`bzlib.c:1231-1232`). -/
theorem null_case (E : Env) (L : Lib) (hc : Unnoticed L) (m : Mem) (a : Args) (pre : Pre L m a)
    (hn : a.handle = none) :
    ∃ m', Goes E 8 (.bb (errPtr a.err) a.ptr a.unused a.nUnused) m .bb51 m' ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m' := by
  have er := pre.errOk
  have G := setErr_frame m a.err (BitVec.ofInt 32 (-2))
  refine ⟨setErr m a.err (BitVec.ofInt 32 (-2)), ?_, ?_⟩
  · rw [show a.ptr = .null by simp [Args.ptr, hn]]
    exact ((null_handle_check E m _ _ _).trans (null_handle_error E m a.err _ er)).mono (by omega)
  · rw [hn]
    exact
      { code := ⟨.paramError, rfl, fun b o e => setErr_at er _ b o e⟩
        value := by rintro _ ⟨⟩
        handle := by rw [hn]; rintro _ ⟨⟩
        file := by rintro _ ⟨⟩
        frame := G.mono fun _ _ => Or.inl
        library := library_frame hc pre.ready G fun b k w => (pre.apart b k (Or.inl w)).1
        allocs := ⟨rfl, alive_frame G⟩ }

/-- `BZ_SETERR` of a handle: `*bzerror`, then `lastErr`. -/
def setErrs (m : Mem) (a : Args) (v : BitVec 32) : Mem :=
  putBytes (setErr m a.err v) a.hb 5096 (encode 32 v)

theorem setErrs_frame (m : Mem) (a : Args) (v : BitVec 32) :
    Frame (fun b k => errBytes a.err b k ∨ Bytes a.hb 5096 4 b k) m (setErrs m a v) := by
  refine ((setErr_frame m a.err v).mono fun _ _ => Or.inl).trans
    ((frame_put _ _ _ _).mono fun b k w => Or.inr ?_)
  rwa [BZ2_decompress.enc32_length] at w

/-- What is common to the three returns with a handle: `m'` has the Oracle's code in both places,
and differs from `m` in the bytes of `Post.frame` only. -/
theorem handle_post (L : Lib) (hc : Unnoticed L) (m m' : Mem) (a : Args) (pre : Pre L m a)
    (h : Handle) (hh : a.handle = some h) (c : Code) (value : Option ByteArray)
    (stores : value.isSome = true → a.AtEnd ∧ a.hasPtrs = true)
    (G : Frame (fun b k => errBytes a.err b k ∨ Bytes a.hb 5096 4 b k ∨
      (value.isSome = true ∧ (Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k))) m m')
    (code : ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c)))
    (last : At m' a.hb 5096 (encode 32 (codeBits c)))
    (val : ∀ u, value = some u → ∃ off, off + u.size ≤ maxUnused ∧
      a.unused = .mem a.ub (a.uo : Int) ∧
      At m' a.ub a.uo (encodePtr (.mem a.hb ((8 + off : Nat) : Int))) ∧
      a.nUnused = .mem a.nb (a.no : Int) ∧
      At m' a.nb a.no (encode 32 (BitVec.ofNat 32 u.size)) ∧
      ∀ k < u.size, At m' a.hb (8 + off + k) [.val (u.get! k).toBitVec]) :
    Post L m a (Bzip2.Oracle.Stdio.setErr (some h) c value a.alloc) m' := by
  have some' : a.handle.isSome = true := by rw [hh]; rfl
  have close : CloseAt L a.hb a.f a.Y a.s.parser h.file h.lastErr m :=
    (pre.handle h hh).elim (·.close) (·.1)
  have slot : ∀ {b k}, errBytes a.err b k ∨
      (value.isSome = true ∧ (Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k)) → a.Slots b k :=
    fun w => w.imp_right fun ⟨v, w⟩ => ⟨stores v, w⟩
  have lib := library_frame hc pre.ready G fun b k w => by
    rcases w with w | w | w
    · exact (pre.apart b k (slot (Or.inl w))).1
    · obtain ⟨rfl, _⟩ := w
      exact close.apart _ _ (Or.inl rfl)
    · exact (pre.apart b k (slot (Or.inr w))).1
  have hW : ∀ b k, (errBytes a.err b k ∨ Bytes a.hb 5096 4 b k ∨
      (value.isSome = true ∧ (Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k))) →
      ¬ Mine a.hb a.Y a.s.parser b k ∨ (b = a.hb ∧ 5096 ≤ k ∧ k < 5100) := fun b k w => by
    rcases w with w | w | w
    · exact Or.inl ((pre.apart b k (slot (Or.inl w))).2 some')
    · exact Or.inr w
    · exact Or.inl ((pre.apart b k (slot (Or.inr w))).2 some')
  have file := lib.2.2.1 _ _ _ close.file
  exact
    { code := ⟨c, rfl, code⟩
      value := val
      handle := fun h0 e => by
        rw [hh] at e
        cases e
        exact ⟨{ h with lastErr := c }, rfl, closeAt_lastErr close G hW lib.2.1 file last,
          fun r => readAt_lastErr r G hW lib.2.1 file last⟩
      file := by rintro _ ⟨⟩; exact file
      frame := G.mono fun b k w => w.imp_right (Or.imp_left fun w => ⟨rfl, w⟩)
      library := lib
      allocs := ⟨rfl, alive_frame G⟩ }

/-- The three returns with a handle. -/
theorem handle_case (E : Env) (L : Lib) (hc : Unnoticed L) (m : Mem) (a : Args) (pre : Pre L m a)
    (h : Handle) (hh : a.handle = some h) :
    ∃ m', Goes E 8 (.bb (errPtr a.err) a.ptr a.unused a.nUnused) m .bb51 m' ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m' := by
  have some' : a.handle.isSome = true := by rw [hh]; rfl
  have er := pre.errOk
  have close : CloseAt L a.hb a.f a.Y a.s.parser h.file h.lastErr m :=
    (pre.handle h hh).elim (·.close) (·.1)
  have reg : Reg m a.hb 0 5104 := by
    obtain ⟨o, ho, hl, hw, _, hs⟩ := close.object
    exact ⟨o, ho, hl, hw, by omega⟩
  have start := handle_check E m a.hb (errPtr a.err) a.unused a.nUnused reg _ close.lastErr
  rw [codeBits_end] at start
  rw [show a.ptr = .mem a.hb 0 by simp [Args.ptr, some'], hh]
  -- `*bzerror` is none of the handle's bytes, so the store to `lastErr` keeps it.
  have errFar : ∀ b k, errBytes a.err b k → ¬ Bytes a.hb 5096 4 b k := fun b k w c =>
    (pre.apart b k (Or.inl w)).2 some' (Or.inl c.1)
  have code1 : ∀ v b o, a.err = some (b, o) → At (setErrs m a v) b o (encode 32 v) :=
    fun v b o e => (frame_put _ _ _ _).at_ (setErr_at er v b o e) fun k k1 k2 c => by
      rw [BZ2_decompress.enc32_length] at k2 c
      refine errFar b k ?_ c
      rw [e]
      exact ⟨rfl, k1, k2⟩
  have last1 : ∀ v, At (setErrs m a v) a.hb 5096 (encode 32 v) := fun v => by
    have r1 := (setErr_frame m a.err v).reg reg
    obtain ⟨o, ho, hl, hw, hs⟩ := r1
    exact at_put (n := 8) ⟨o, ho, hl, hw, by omega⟩ (by rw [BZ2_decompress.enc32_length]; omega)
  have errs (c : Code) := handle_post L hc m (setErrs m a (codeBits c)) a pre h hh c none
    (by rintro ⟨⟩) ((setErrs_frame m a _).mono fun _ _ w => w.imp_right Or.inl)
    (code1 _) (last1 _) (by rintro _ ⟨⟩)
  by_cases atEnd : h.lastErr = .streamEnd
  · have ae : a.AtEnd := ⟨h, hh, atEnd⟩
    obtain ⟨hu, hn⟩ := pre.usable ae
    rw [ite_eq_right (by simp [bne_end, atEnd])] at start
    have two := outputs_check E m a.hb (errPtr a.err) a.unused a.nUnused hu hn
    by_cases ptrs : a.hasPtrs = true
    · -- Success (`bzlib.c:1238-1240`).
      obtain ⟨⟨eu, ru, au⟩, ⟨en, rn, an⟩, disj, errOut⟩ := pre.slots ae ptrs
      have r : ReadAt L a.hb a.f a.v a.Y a.g a.s h m :=
        (pre.handle h hh).elim id fun c => absurd atEnd c.2
      obtain ⟨off, n, h1, h2, -, next, count, data⟩ := r.unread
      have np : (a.unused == .null || a.nUnused == .null) = false := by
        cases c : (a.unused == .null || a.nUnused == .null) with
        | false => rfl
        | true => rw [Args.hasPtrs, c] at ptrs; cases ptrs
      rw [ite_eq_right (by rw [np]; decide)] at two
      have G1 := setErrs_frame m a (0 : BitVec 32)
      have outFar : ∀ b k, Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k → b ≠ a.hb :=
        fun b k w e => (pre.apart b k (Or.inr ⟨⟨ae, ptrs⟩, w⟩)).2 some' (Or.inl e)
      have nbhb : a.nb ≠ a.hb := outFar a.nb a.no (Or.inl ⟨rfl, by omega, by omega⟩)
      have ubhb : a.ub ≠ a.hb := outFar a.ub a.uo (Or.inr ⟨rfl, by omega, by omega⟩)
      have keep1 : ∀ {o bs}, At m a.hb o bs → o + bs.length ≤ 5096 →
          At (setErrs m a 0) a.hb o bs := fun ha far => G1.at_ ha fun k k1 k2 w => by
        rcases w with w | w
        · exact (pre.apart _ _ (Or.inl w)).2 some' (Or.inl rfl)
        · have := w.2.1; omega
      have next1 := keep1 next (by simp)
      have count1 := keep1 count (by simp)
      have out := success_outputs E (setErrs m a 0) a.hb a.nb a.no a.ub a.uo _ _ (G1.reg reg)
        (G1.reg rn) (G1.reg ru) count1 next1 (Or.inl nbhb) an au
      have G2 := frame_put (setErrs m a 0) a.nb a.no (encode 32 (BitVec.ofNat 32 h.unused.size))
      have G3 := frame_put (putBytes (setErrs m a 0) a.nb a.no
        (encode 32 (BitVec.ofNat 32 h.unused.size))) a.ub a.uo
        (encodePtr (.mem a.hb ((8 + off : Nat) : Int)))
      rw [BZ2_decompress.enc32_length] at G2
      rw [BZ2_decompress.encodePtr_length] at G3
      have G23 := (G2.mono (W' := fun b k => Bytes a.nb a.no 4 b k ∨ Bytes a.ub a.uo 8 b k)
        fun _ _ => Or.inl).trans (G3.mono fun _ _ => Or.inr)
      have keep23 : ∀ {o bs}, At (setErrs m a 0) a.hb o bs → _ := fun {o bs} ha =>
        G23.at_ (b := a.hb) (o := o) (bs := bs) ha fun k _ _ w => outFar _ _ w rfl
      have sc := success_code E m a.hb a.err _ a.unused a.nUnused er reg
      rw [← eu, ← en] at out
      refine ⟨_, ((start.trans two).trans (sc.trans out)).mono (by omega), ?_⟩
      · have post := handle_post L hc m _ a pre h hh .ok (some h.unused) (fun _ => ⟨ae, ptrs⟩)
          ((G1.mono fun _ _ w => w.imp_right Or.inl).trans
            (G23.mono fun _ _ w => Or.inr (Or.inr ⟨rfl, w⟩)))
          (fun b o e => G23.at_ (code1 0 b o e) fun k k1 k2 w => by
            rw [BZ2_decompress.enc32_length] at k2
            have := errOut b k (by rw [e]; exact ⟨rfl, k1, k2⟩)
            tauto)
          (keep23 (last1 0))
          (by
            rintro _ ⟨⟩
            refine ⟨off, by omega, eu, at_put (G2.reg (G1.reg ru))
              (by rw [BZ2_decompress.encodePtr_length]), en,
              G3.at_ (at_put (G1.reg rn) (by rw [BZ2_decompress.enc32_length])) ?_, fun k hk => ?_⟩
            · intro k k1 k2 w
              rw [BZ2_decompress.enc32_length] at k2
              obtain ⟨e, w1, w2⟩ := w
              rcases disj with d | d | d
              · exact d e
              · omega
              · omega
            · unfold maxUnused at h2
              exact keep23 (keep1 (data k hk) (by simp only [List.length_singleton]; omega)))
        rw [ptrs, oracle_ok atEnd]
        exact post
    · -- A null `unused` or `nUnused` (`bzlib.c:1235-1236`).
      have np : (a.unused == .null || a.nUnused == .null) = true := by
        cases c : (a.unused == .null || a.nUnused == .null) with
        | true => rfl
        | false => exact absurd (by rw [Args.hasPtrs, c]; rfl) ptrs
      rw [ite_eq_left np] at two
      refine ⟨_, ((start.trans two).trans (param_return E m a.hb a.err _ er reg)).mono (by omega),
        ?_⟩
      rw [Bool.eq_false_of_not_eq_true ptrs, oracle_param atEnd]
      exact errs .paramError
  · -- `lastErr` is not `BZ_STREAM_END` (`bzlib.c:1233-1234`).
    rw [ite_eq_left (by simp [bne_end, atEnd])] at start
    refine ⟨_, (start.trans (sequence_return E m a.hb a.err _ er reg)).mono (by omega), ?_⟩
    rw [oracle_sequence atEnd]
    exact errs .sequenceError

/-- **Every return**: from `Pre`, the call ends within `fuelBound` blocks, with `Post`. -/
theorem runs (E : Env) (L : Lib) (hc : Unnoticed L) (m : Mem) (a : Args) (pre : Pre L m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel,
        (lifted E (fuel + k) (errPtr a.err) a.ptr a.unused a.nUnused).run m = .ok ((), m')) ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m' := by
  have all : ∃ m', Goes E 8 (.bb (errPtr a.err) a.ptr a.unused a.nUnused) m .bb51 m' ∧
      Post L m a (readGetUnused a.handle a.hasPtrs a.alloc) m' := by
    cases hh : a.handle with
    | none => rw [← hh]; exact null_case E L hc m a pre hh
    | some h => rw [← hh]; exact handle_case E L hc m a pre h hh
  obtain ⟨m', goes, post⟩ := all
  exact ⟨m', goes.ret, post⟩

/-- **The sequence error on any handle**, also one opened for writing or one of which nothing is
known but its `lastErr` (`bzlib.c:1233-1234`): the two codes are stored and nothing else. -/
theorem sequence_error_any (E : Env) (m : Mem) (e : Option (Nat × Nat)) (n hb : Nat)
    (er : ErrOk e n m) (r : Reg m hb 0 5104) (v : BitVec 32) (field : At m hb 5096 (encode 32 v))
    (hv : v ≠ 4) (unused nUnused : Ptr) (_hs : StackRoom E m 0) :
    ∃ k ≤ fuelBound, ∀ fuel,
      (lifted E (fuel + k) (errPtr e) (.mem hb 0) unused nUnused).run m =
        .ok ((), putBytes (setErr m e (BitVec.ofInt 32 (-1))) hb 5096
          (encode 32 (BitVec.ofInt 32 (-1)))) := by
  have start := handle_check E m hb (errPtr e) unused nUnused r v field
  rw [ite_eq_left (by simpa using hv)] at start
  exact ((start.trans (sequence_return E m hb e n er r)).mono (n' := 8) (by omega)).ret

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
