import fn.BZ2_bzRead.Loop

/-!
# `BZ2_bzRead`: the whole call (`bzlib.c:1164-1220`)

`refines`: from `Pre`, on every path, the lifted function returns within `fuelBound` of its own
blocks, with what `Post` says of the Oracle's `Stdio.read`. The returns before the loop are `none_`
(a null handle) and `early` (with a handle: a parameter error, a handle opened for writing, `len`
0); `begun_inv` gives the loop's invariant, and `loop_run` does the rest.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Contract)
open Bzip2.Oracle.Stdio (File Code Reply ReadState readLoop)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Frame GrowingFrame frame_put at_put
  enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (OState)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr setErr_frame setErr_at codeBits ErrOk
  ReadIn CloseIn Mine)

section
variable {E : Env} {L : Lib} {m0 : Mem} {a : Args} {m : Mem}

/-- Nothing happened. -/
theorem step_refl (ready : L.Ready m) : L.Step .none m m where
  ready := ready
  size_le := Nat.le_refl _
  keeps _ _ o h _ := ⟨o, h, Stdio.Shape.refl o, fun _ => rfl⟩
  own _ _ h := Or.inl h
  stack := Mem.Same.refl m
  std _ _ h := h

/-- What `BZ_SETERR` may change. -/
def Seterr (a : Args) : Region := fun b k => errBytes a.err b k ∨ Bytes a.hb 5096 4 b k

/-! ## A null handle -/

/-- **`BZ_PARAM_ERROR` for a null handle.** -/
theorem none_ (hc : Callees E L) (pre : Given E L m a) (h : a.handle = none) :
    let m' := setErr (setErr m a.err 0) a.err (codeBits .paramError)
    Post L m a (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc)
      (Bits.ofBitVec 0) m' := by
  intro m'
  have ok1 : ErrOk a.err m.size (setErr m a.err 0) := (err_ok pre).frame (setErr_frame ..).growing
  have Fr : Frame (errBytes a.err) m m' := (setErr_frame m a.err 0).trans (setErr_frame ..)
  obtain ⟨S, -, H⟩ := step_of_growing hc pre.ready (fun b k _ w => (err_apart pre w).2.1)
    Fr.growing
  rw [h]
  exact
    { code := ⟨.paramError, rfl, setErr_at ok1 _⟩
      value := rfl
      value_le := Nat.zero_le _
      value_error := fun _ _ => rfl
      bytes := fun c => absurd c (Nat.lt_irrefl _)
      ok := fun _ c => nomatch c
      live := fun _ _ c => nomatch c
      close := fun _ c => nomatch c
      write := fun _ _ c => by rw [h] at c; cases c
      others := fun d g G _ c => H d g G c
      frame := fun _ => Fr.mono fun _ _ => Or.inl
      quiet := fun _ => H
      step := S.mono fun _ _ => Or.inl
      allocs := fun _ _ _ _ c => by rw [h] at c; cases c }

/-! ## With a handle -/

/-- What every handle has: the `bzFile`, apart from the C library's bytes, with `writing`. -/
theorem handle_reg (pre : Given E L m a) {h : Bzip2.Oracle.Stdio.Handle} (e : a.handle = some h) :
    Reg m a.hb 0 5104 ∧ (∀ k, ¬ L.Own m a.hb k) ∧ (∀ k, a.mine a.hb k) ∧
      At m a.hb 5012 [.val (if h.writing then 1 else 0)] := by
  cases hs : h.strm with
  | decompress s =>
    obtain ⟨Y, g, s', r, i⟩ := (pre.read h s e hs).1
    obtain ⟨r0, -, own⟩ := CloseIn.reg (⟨Y, s', r.strm, r.close, i⟩ :
      CloseIn L a.hb a.f a.mine h m)
    refine ⟨r0, own, fun k => i _ _ (Or.inl rfl), ?_⟩
    simp only [Bzip2.Oracle.Stdio.Handle.writing, hs, Bool.false_eq_true, ↓reduceIte]
    exact r.close.writing
  | compress w =>
    have W := pre.write h w e hs
    refine ⟨W.reg, W.apart, W.mine, ?_⟩
    simp only [Bzip2.Oracle.Stdio.Handle.writing, hs, ↓reduceIte]
    exact W.writing

/-- **A return before the loop, with a handle**: only the code changes. -/
theorem early (pre : Given E L m a) {h : Bzip2.Oracle.Stdio.Handle} (e : a.handle = some h)
    (c : Code) {m' : Mem} (S : L.Step (Seterr a) m m') (Fr : Frame (Seterr a) m m')
    (H : ∀ d f F, L.Holds d f F m → L.Holds d f F m')
    (last : At m' a.hb 5096 (encode 32 (codeBits c)))
    (code : ∀ b o, a.err = some (b, o) → At m' b o (encode 32 (codeBits c))) :
    Post L m a (Bzip2.Oracle.Stdio.setErr (some h) c .empty a.alloc) (Bits.ofBitVec 0) m' := by
  obtain ⟨r0, own0, mine, -⟩ := handle_reg pre e
  have free : ∀ {Y s}, (∀ b k, Mine a.hb Y s b k → a.mine b k) → ∀ b k,
      Seterr a b k → Mine a.hb Y s b k → Free a.hb b k := by
    intro Y s i b k w mi
    rcases w with w | ⟨rfl, w1, w2⟩
    · exact absurd (i b k mi) (err_apart pre w).2.2
    · exact ⟨rfl, by omega⟩
  have ready : ∀ s, h.strm = .decompress s → ReadIn L a.hb a.f a.verbosity (a.mine' m)
      { h with lastErr := c } m' := fun s hs => by
    obtain ⟨Y, g, s', r, i⟩ := (pre.read h s e hs).1
    exact ⟨Y, g, s', read_update r S (free i) (H _ _ _ r.close.file) r.close.opened last
      (unread_step r.unread S own0 fun k k1 k2 w => by
        rcases w with w | ⟨-, w1, w2⟩
        · exact (err_apart pre w).2.2 (mine k)
        · omega) r.credit, fun b k c => Or.inl (i b k c)⟩
  have reads : ∀ h', some { h with lastErr := c } = some h' → h'.writing = false →
      ReadIn L a.hb a.f a.verbosity (a.mine' m) h' m' := by
    rintro h' ⟨⟩ w
    cases hs : h.strm with
    | decompress s =>
      have := ready s hs
      rwa [hs] at this
    | compress z =>
      simp only [Bzip2.Oracle.Stdio.Handle.writing, hs] at w
      cases w
  exact
    { code := ⟨c, rfl, code⟩
      value := rfl
      value_le := Nat.zero_le _
      value_error := fun _ _ => rfl
      bytes := fun c => absurd c (Nat.lt_irrefl _)
      ok := fun h' e' w _ => reads h' e' w
      live := fun h' s e' hs _ => reads h' e' (by
        simp only [Bzip2.Oracle.Stdio.Handle.writing, hs])
      close := fun h' e' w => (reads h' e' w).close
      write := fun h' w e' hs => by
        rw [e] at e'
        obtain rfl := Option.some.inj e'
        have W := pre.write h w e hs
        have ne : ∀ k, k < 5096 → ¬ Seterr a a.hb k := fun k lt w => by
          rcases w with w | ⟨-, w1, -⟩
          · exact (err_apart pre w).2.2 (mine k)
          · omega
        exact ⟨c, rfl,
          { reg := step_reg' S W.reg (by omega) fun k _ _ => own0 k
            writing := step_at' S W.writing (by simp) (fun k _ _ => own0 k) fun k k1 k2 =>
              ne k (by simp only [List.length_singleton] at k2; omega)
            mine := W.mine
            apart := fun k => S.apart (BZ2_bzDecompress.lt_of_reg W.reg) (own0 k)
            file := H _ _ _ W.file }, last⟩
      others := fun d g G _ c => H d g G c
      frame := fun _ => Fr.mono fun _ _ => Or.imp_right fun w => ⟨by rw [e]; nofun, w⟩
      quiet := fun _ => H
      step := S.mono fun b k w => by
        rcases w with w | ⟨rfl, -⟩
        · exact Or.inl w
        · exact Or.inr (Or.inr (mine k))
      allocs := fun h1 s1 h2 s2 e1 hs1 e2 hs2 => by
        rw [e] at e1
        obtain rfl := Option.some.inj e1
        obtain rfl := Option.some.inj e2
        rw [show ({ h with lastErr := c } : Bzip2.Oracle.Stdio.Handle).strm = h.strm from rfl,
          hs1] at hs2
        obtain rfl := Bzip2.Oracle.Stdio.Strm.decompress.inj hs2
        rfl }

/-- `early`, for the memory that a first `BZ_SETERR(BZ_OK)` and one with the code leave. -/
theorem early_twice (hc : Callees E L) (pre : Given E L m a) {h : Bzip2.Oracle.Stdio.Handle}
    (e : a.handle = some h) (c : Code) :
    Post L m a (Bzip2.Oracle.Stdio.setErr (some h) c .empty a.alloc) (Bits.ofBitVec 0)
      (setBoth (setBoth m a.err a.hb 0) a.err a.hb (codeBits c)) := by
  obtain ⟨r0, own0, mine, -⟩ := handle_reg pre e
  obtain ⟨S1, H1⟩ := setBoth_step hc pre (step_refl pre.ready) own0 0
  have r1 := (setBoth_frame m a.err a.hb 0).reg r0
  have own1 : ∀ k, ¬ L.Own (setBoth m a.err a.hb 0) a.hb k := fun k =>
    S1.apart (BZ2_bzDecompress.lt_of_reg r0) (own0 k)
  obtain ⟨S2, H2⟩ := setBoth_step hc pre S1 own1 (codeBits c)
  exact early pre e c ((S1.trans S2).mono fun _ _ w => w.elim id id)
    ((setBoth_frame m a.err a.hb 0).trans (setBoth_frame ..))
    (fun d f F x => H2 d f F (H1 d f F x)) (setBoth_last r1 _)
    (setBoth_code (err_step pre S1) _ fun k w => (err_apart pre w).2.2 (mine k))

/-! ## The loop begins -/

/-- The Oracle's state when its loop begins. -/
def start (a : Args) (h : Bzip2.Oracle.Stdio.Handle) (s : OState) : ReadState :=
  { code := .ok, state := s, unused := h.unused, file := h.file, out := .empty, alloc := a.alloc }

/-- **The invariant holds at the head of the first pass.** -/
theorem begun_inv {h : Bzip2.Oracle.Stdio.Handle} {s : OState} (F : Fixed E L m a h s) :
    Inv L m a h s (start a h s) (begun a m) := by
  have pre := F.pre
  obtain ⟨r0, own0, mine, -⟩ := handle_reg pre F.reads.handle
  obtain ⟨S1, H1⟩ := setBoth_step F.hc pre (step_refl pre.ready) own0 0
  have r1 := (setBoth_frame m a.err a.hb 0).reg r0
  have own1 : ∀ k, ¬ L.Own (setBoth m a.err a.hb 0) a.hb k := fun k =>
    S1.apart (BZ2_bzDecompress.lt_of_reg r0) (own0 k)
  have last := setBoth_last (a := a) r0 0
  have eb : begun a m = putBytes (putBytes (setBoth m a.err a.hb 0) a.hb 5048 (encode 32 a.len))
    a.hb 5040 (encodePtr a.buf) := rfl
  rw [eb]
  generalize setBoth m a.err a.hb 0 = m1 at *
  have r2 : Reg (putBytes m1 a.hb 5048 (encode 32 a.len)) a.hb 0 5104 := r1.put
  have w1 : At (putBytes m1 a.hb 5048 (encode 32 a.len)) a.hb 5048 (encode 32 a.len) :=
    at_put (r1.sub (o' := 5048) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have w2 : At (putBytes (putBytes m1 a.hb 5048 (encode 32 a.len)) a.hb 5040 (encodePtr a.buf))
      a.hb 5040 (encodePtr a.buf) :=
    at_put (r2.sub (o' := 5040) (n' := 8) (by omega) (by omega)) (by rw [encodePtr_length])
  have w1' := w1.put (b' := a.hb) (o' := 5040) (bs' := encodePtr a.buf)
    (Or.inr (Or.inr (by rw [encodePtr_length])))
  have Fr : Frame (fun b k => b = a.hb ∧ 5040 ≤ k ∧ k < 5052) m1
      (putBytes (putBytes m1 a.hb 5048 (encode 32 a.len)) a.hb 5040 (encodePtr a.buf)) := by
    refine ((frame_put ..).mono ?_).trans ((frame_put ..).mono ?_)
    · rintro b k ⟨rfl, k1, k2⟩
      rw [enc32_length] at k2
      exact ⟨rfl, by omega, by omega⟩
    · rintro b k ⟨rfl, k1, k2⟩
      rw [encodePtr_length] at k2
      exact ⟨rfl, by omega, by omega⟩
  obtain ⟨S2, -, H2⟩ := step_of_growing F.hc S1.ready
    (by rintro b k - ⟨rfl, -⟩; exact own1 k) Fr.growing
  have last2 := Fr.at_ last fun k k1 _ w => by have := w.2.2; omega
  generalize putBytes (putBytes m1 a.hb 5048 (encode 32 a.len)) a.hb 5040 (encodePtr a.buf) = m2
    at *
  have S := S1.trans S2
  obtain ⟨Y, g, s', r, i⟩ := (pre.read h s F.reads.handle F.reads.strm).1
  have eh : held h (start a h s) .ok = { h with file := h.file, unused := h.unused
                                                lastErr := .ok } := by
    have := F.reads.strm
    cases h
    dsimp only at this
    subst this
    rfl
  have z : (start a h s).out.size = 0 := rfl
  exact
    { nextOut := by
        rw [z]
        exact w2
      availOut := by
        rw [z, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact w1'
      outLe := by rw [z]; exact Nat.zero_le _
      bytes := fun c => absurd c (Nat.lt_irrefl _)
      step := S.mono fun b k w => by
        rcases w with (w | ⟨rfl, -⟩) | ⟨rfl, -⟩
        · exact Or.inl (Or.inl w)
        · exact Or.inl (Or.inr (Or.inr (mine k)))
        · exact Or.inl (Or.inr (Or.inr (mine k)))
      others := fun d g G _ c => H2 d g G (H1 d g G c)
      data := rfl
      pos := Nat.le_max_left _ _
      allocs := rfl
      handle := by
        rw [eh]
        refine ⟨Y, g, s', read_update r S (fun b k w mi => ?_)
          (H2 _ _ _ (H1 _ _ _ r.close.file)) r.close.opened last2
          (unread_step r.unread S own0 fun k k1 k2 w => ?_) r.credit,
          fun b k c => Or.inl (i b k c)⟩
        · rcases w with (w | ⟨rfl, w1, w2⟩) | ⟨rfl, w1, w2⟩
          · exact absurd (i b k mi) (err_apart pre w).2.2
          · exact ⟨rfl, by omega⟩
          · exact ⟨rfl, by omega⟩
        · rcases w with (w | ⟨-, w1, w2⟩) | ⟨-, w1, w2⟩
          · exact (err_apart pre w).2.2 (mine k)
          · omega
          · omega
      header := fun _ _ => rfl }

/-! ## The whole call -/

/-- Enough fuel for any call: `2 ^ 38`. A pass that goes on is at most 11 blocks, the one
that returns at most 16, and every
pass but the first reads a byte or more of the file, of which `PreRead.size` allows fewer than
`2 ^ 35`. -/
def fuelBound : Nat := 274877906944

theorem refused_iff (buf : Ptr) (len : BitVec 32) :
    refused buf len = (!(buf != .null) || decide (len.toInt < 0)) := by
  unfold refused
  rw [bne, Bool.not_not]
  congr 1

/-- **Every path.** -/
theorem refines (hc : Callees E L) (feof : myfeof.Spec E (E.call "myfeof"))
    (dec : BZ2_bzDecompress.Spec E (E.call "BZ2_bzDecompress")) (hs : StackRoom E m 16)
    (pre' : Pre E L m a) :
    ∃ r m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.ptr a.buf
        (Bits.ofBitVec a.len)).run m = .ok (r, m')) ∧
      Post L m a (Bzip2.Oracle.Stdio.read a.handle (a.buf != .null) a.len.toInt a.alloc) r m' := by
  have pre := pre'.toGiven
  have enter := goes_enter (E := E) (err_ok pre) a.ptr a.buf (Bits.ofBitVec a.len)
  have done : ∀ {n r m'}, n + 1 ≤ fuelBound →
      Goes E n (.bb (errPtr a.err) a.ptr a.buf (Bits.ofBitVec a.len)) m (.bb171 r) m' →
      ∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.ptr a.buf
        (Bits.ofBitVec a.len)).run m = .ok (r, m') := fun hn g =>
    let ⟨k, hk, e⟩ := g.ret
    ⟨k, Nat.le_trans hk hn, e⟩
  have ok1 : ErrOk a.err m.size (setErr m a.err 0) := (err_ok pre).frame (setErr_frame ..).growing
  cases e : a.handle with
  | none =>
    have ep : a.ptr = .null := by unfold Args.ptr; rw [e]
    have g := goes_null (E := E) ok1 a.buf (Bits.ofBitVec a.len)
    rw [← ep] at g
    exact ⟨_, _, done (by unfold fuelBound; omega) (enter.trans g), e ▸ none_ hc pre e⟩
  | some h =>
    have ep : a.ptr = .mem a.hb 0 := by unfold Args.ptr; rw [e]
    obtain ⟨r0, own0, mine, wr⟩ := handle_reg pre e
    obtain ⟨S1, H1⟩ := setBoth_step hc pre (step_refl pre.ready) own0 0
    have Fr := setBoth_frame m a.err a.hb 0
    have r1 := Fr.reg r0
    have ok2 : ErrOk a.err m.size (setBoth m a.err a.hb 0) := err_step pre S1
    have wr1 := Fr.at_ wr fun k k1 k2 w => by
      simp only [List.length_singleton] at k2
      rcases w with w | ⟨-, w1, -⟩
      · exact (err_apart pre w).2.2 (mine k)
      · omega
    have g1 := goes_param (E := E) ((setErr_frame m a.err 0).reg r0)
      ((pre.placed (by rw [e]; exact fun c => nomatch c)).frame (setErr_frame m a.err 0).growing)
      (errPtr a.err) a.buf a.len ((setErr_frame m a.err 0).growing.usable pre.usable)
    rw [← ep] at g1
    have g01 := enter.trans g1
    have twice := early_twice hc pre e
    change Goes E _ _ m _ (setBoth m a.err a.hb 0) at g01
    unfold Bzip2.Oracle.Stdio.read
    dsimp only
    have rf := refused_iff a.buf a.len
    by_cases bad : refused a.buf a.len = true
    · -- `BZ_PARAM_ERROR`
      rw [ite_eq_left bad, ep] at g01
      rw [ite_eq_left (rf ▸ bad)]
      have g2 := goes_exit (E := E) ok2 r1 (codeBits .paramError)
        (l := .bb16 (errPtr a.err) (.mem a.hb 0)) (t := .bb18 (errPtr a.err) (.mem a.hb 0))
        (l1 := .bb19 (.mem a.hb 0)) (t1 := .bb21 (.mem a.hb 0)) (l2 := .bb171 (Bits.ofBitVec 0))
        rfl rfl rfl rfl
      exact ⟨_, _, done (by unfold fuelBound; omega) (ep ▸ g01.trans g2), twice .paramError⟩
    rw [ite_eq_right bad, ep] at g01
    rw [ite_eq_right (rf ▸ bad)]
    have g2 := goes_writing (E := E) r1 _ wr1 (errPtr a.err) a.buf (Bits.ofBitVec a.len)
    cases hst : h.strm with
    | compress w =>
      -- `BZ_SEQUENCE_ERROR`
      have ew : h.writing = true := by simp only [Bzip2.Oracle.Stdio.Handle.writing, hst]
      rw [ew, ite_eq_left rfl, ite_eq_left (by decide)] at g2
      have g3 := goes_exit (E := E) ok2 r1 (codeBits .sequenceError)
        (l := .bb28 (errPtr a.err) (.mem a.hb 0)) (t := .bb30 (errPtr a.err) (.mem a.hb 0))
        (l1 := .bb31 (.mem a.hb 0)) (t1 := .bb33 (.mem a.hb 0)) (l2 := .bb171 (Bits.ofBitVec 0))
        rfl rfl rfl rfl
      exact ⟨_, _, done (by unfold fuelBound; omega) (ep ▸ (g01.trans g2).trans g3),
        twice .sequenceError⟩
    | decompress s =>
      have ew : h.writing = false := by simp only [Bzip2.Oracle.Stdio.Handle.writing, hst]
      rw [ew, ite_eq_right Bool.false_ne_true, ite_eq_right (by decide)] at g2
      have g3 := goes_empty (E := E) (m := setBoth m a.err a.hb 0) (errPtr a.err) a.buf
        (.mem a.hb 0) a.len
      by_cases z : a.len = 0
      · -- `len` is 0
        rw [ite_eq_left (by simp [z])] at g3
        have g4 := goes_exit (E := E) ok2 r1 (codeBits .ok)
          (l := .bb38 (errPtr a.err) (.mem a.hb 0)) (t := .bb40 (errPtr a.err) (.mem a.hb 0))
          (l1 := .bb41 (.mem a.hb 0)) (t1 := .bb43 (.mem a.hb 0))
          (l2 := .bb171 (Bits.ofBitVec 0)) rfl rfl rfl rfl
        refine ⟨_, _, done (by unfold fuelBound; omega)
          (ep ▸ ((g01.trans g2).trans g3).trans g4), ?_⟩
        dsimp only
        rw [ite_eq_left (by rw [z]; rfl)]
        exact twice .ok
      · -- the loop
        rw [ite_eq_right (by simpa using z)] at g3
        have g4 := goes_begun (E := E) r1 (errPtr a.err) a.buf a.len
        rw [rf] at bad
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', bne_eq_false_iff_eq,
          decide_eq_true_eq] at bad
        have z' : a.len.toInt ≠ 0 := fun c => z (BitVec.eq_of_toInt_eq (by rw [c]; rfl))
        have pos : 0 < a.len.toInt := by omega
        have F : Fixed E L m a h s := ⟨hc, feof, dec, hs, pre, e, hst, bad.1, pos⟩
        have en : a.len.toInt.toNat = a.len.toNat := by
          rw [BitVec.toInt_eq_toNat_cond] at pos ⊢
          have := a.len.isLt
          split at * <;> omega
        obtain ⟨r, m', g5, P⟩ := loop_run F (pre'.heap ⟨h, s, F.reads⟩)
          (h.file.data.size - h.file.pos + 2) (start a h s)
          (begun a m) (left_start (start a h s)) (begun_inv F) (fun _ => .first) F.reads.len_pos
        have sz := (pre.loop h s F.reads).size
        have mx : (BitVec.intMax 32).toNat = 2147483647 := by decide
        rw [mx] at sz
        refine ⟨r, m', done (by unfold fuelBound; omega)
          (ep ▸ (((g01.trans g2).trans g3).trans g4).trans g5), ?_⟩
        dsimp only
        rw [ite_eq_right (by simpa using z'), en]
        exact P

end

end Bzip2.Bridge.Fn.BZ2_bzRead
