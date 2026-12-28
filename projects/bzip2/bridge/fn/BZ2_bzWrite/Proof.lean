import fn.BZ2_bzWrite.Passes

/-!
# `BZ2_bzWrite` refines the Oracle's `Stdio.write` (`bzlib.c:964-1005`)

`refines` is the whole function: the refusals (`bzlib.c:974-979`), the empty write
(`bzlib.c:981-982`), and the loop from `Passes.lean`. Each return ends in `BZ_SETERR`, and
`post_write` makes the postcondition of what memory holds before it.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (File Code Handle Writer Reply writeLoop outputFuel maxUnused)
open BZ2_bzCompressInit (field get?_write_ne field_write_other field_write_int field_write_ptr
  encodePtr_length)
open BZ2_bzDecompressInit (Address Region write)
open BZ2_compressBlock (Layout Grown)
open BZ2_bzWriteOpen (WriteRep Framed Fields IntAt errPtr errRegion setErr setErr_field blocks
  objects)

variable {E : Env} {Lb : Lib} {a : Args} {L : Layout} {h : Handle} {w : Writer} {m m' μ : Mem}

/-! ## `BZ_SETERR` -/

theorem setErr_code {err : Option Address} (he : ErrOk Lb err m) (v : BitVec 32) :
    ∀ e, err = some e → field (setErr err v m) e 0 4 = some (encode 32 v) := by
  rintro e rfl
  exact setErr_field (he e rfl).1 v

theorem setBoth_code {err : Option Address} {n : Nat} (he : ErrOk Lb err m)
    (hn : ∀ e, err = some e → e.block ≠ n) (v : BitVec 32) :
    ∀ e, err = some e → field (setBoth err n v m) e 0 4 = some (encode 32 v) := by
  intro e h
  rw [← setErr_code he v e h]
  unfold setBoth field
  rw [get?_write_ne (Ne.symm (hn e h))]

/-- `BZ_SETERR` for the caller and the C library, with any handle. -/
theorem both_step (hc : Framed Lb) (hr : Lb.Ready m) {err : Option Address} {n : Nat}
    (he : ErrOk Lb err m) (R : Region m ⟨n, 0⟩ 5104) (ha : ∀ i, ¬ Lb.Own m n i) (v : BitVec 32) :
    Lb.Step (fun b i => errRegion err b i ∨ b = n) m (setBoth err n v m) ∧
      (∀ i, ¬ Lb.Own (setBoth err n v m) n i) ∧
        ∀ d f F, Lb.Holds d f F m → Lb.Holds d f F (setBoth err n v m) := by
  obtain ⟨s1, o1, h1⟩ := err_step hc hr he v
  obtain ⟨-, x, hx, -, -, hs⟩ := region_err (err := err) R v
  obtain ⟨s2, o2, h2⟩ := store_step (W := fun b _ => b = n) hc s1.ready (a := ⟨n, 0⟩) (i := 5096)
    (bs := encode 32 v)
    (fun o ho => by
      rw [hx] at ho; cases ho; rw [bsW.encode32_length]; simp only at hs ⊢; omega)
    (fun _ _ _ => rfl) (fun b i hb => by subst hb; rw [o1]; exact ha i)
  exact ⟨s1.trans s2, fun i => by unfold setBoth; rw [o2, o1]; exact ha i,
    fun d f F hF => h2 _ _ _ (h1 _ _ _ hF)⟩

/-- `BZ_SETERR` with a handle opened for writing. -/
theorem both_rep {f : Ptr} (hc : Framed Lb) (r : WriteRep E Lb L f h w m) {err : Option Address}
    (he : ErrOk Lb err m) (hb : ∀ e, err = some e → e.block ∉ objects L) (c : Code) :
    WriteRep E Lb L f { h with lastErr := c } w
      (setBoth err L.stream.block (BitVec.ofInt 32 c.value) m) :=
  rep_lastErr hc (rep_err hc r he hb _) c

theorem both_able (ab : Able E L w m) (hd : (objects L).Nodup) {err : Option Address}
    (hb : ∀ e, err = some e → e.block ∉ objects L)
    (hk : ∀ e o, err = some e → E.glob "blocksort.c:incs" ≠ .mem e.block o) (v : BitVec 32) :
    Able E L w (setBoth err L.stream.block v m) := (ab.err hb hk v).store hd _ _

/-- The step of `BZ_SETERR`, in the bytes that a call may write. -/
theorem writes_of (h : a.handle ≠ none) (b i : Nat) :
    errRegion a.err b i ∨ b = a.hb → a.writes b i := by
  rintro (h' | rfl)
  · exact .inl h'
  · exact .inr ⟨h, stream_mem a.L⟩

theorem trans_same {W : Stdio.Region} {m₁ m₂ : Mem} (h : Lb.Step W m m₁) (h' : Lb.Step W m₁ m₂) :
    Lb.Step W m m₂ := (h.trans h').mono fun _ _ hw => hw.elim id id

/-- **The last `BZ_SETERR` of a call on a handle opened for writing**: from what memory holds before
it, `μ`, to the postcondition. -/
theorem post_write (hc : Framed Lb) {hd : Handle} {w0 : Writer} (e0 : a.handle = some hd)
    (es : hd.strm = .compress w0) {n k : Nat} {h' : Handle} {w' : Writer} {c : Code}
    {r : Reply Unit} (rep : WriteRep E Lb (a.L.moved n k) a.f h' w' μ)
    (he : ErrOk Lb a.err μ) (hb : ∀ e, a.err = some e → e.block ∉ objects a.L)
    (pl : Placed a.hb μ)
    (ab : Able E a.L w0 m → (∀ e o, a.err = some e →
      E.glob "blocksort.c:incs" ≠ .mem e.block o) → Able E (a.L.moved n k) w' μ)
    (oth : Lb.Others a.f m μ) (st : Lb.Step a.writes m μ)
    (rc : r.code = some c) (rh : r.handle = some { h' with lastErr := c })
    (rf : r.file = some h'.file) (ra : r.alloc = a.alloc) :
    Post E Lb a m r (setBoth a.err a.hb (BitVec.ofInt 32 c.value) μ) := by
  have own := rep.apart _ (block_object (stream_mem _))
  obtain ⟨s2, -, holds⟩ := both_step hc (rep_ready hc rep) he rep.fields.region own
    (BitVec.ofInt 32 c.value)
  have s3 := s2.mono (writes_of (a := a) (by rw [e0]; simp))
  refine {
    code := ⟨c, rc, setBoth_code he (fun e h1 h2 => hb e h1 (by
      rw [h2]; exact block_object (stream_mem a.L))) _⟩
    write := ?_
    null := fun h => by rw [e0] at h; cases h
    read := fun h s h1 h2 => by
      rw [e0] at h1
      cases h1
      rw [es] at h2
      cases h2
    others := fun d g G hg hh => holds _ _ _ (oth d g G hg hh)
    step := trans_same st s3
    alloc := ra }
  intro h1 w1 h2 h3
  rw [e0] at h2
  cases h2
  rw [es] at h3
  cases h3
  exact ⟨_, w', n, k, rh, rf, both_rep hc rep he hb c, pl.step s2 (own 0),
    fun h1 h2 => both_able (ab h1 h2) rep.distinct hb h2 _⟩

/-! ## The start of the loop -/

/-- `avail_in = len` and `next_in = buf` (`bzlib.c:984-985`). -/
theorem loaded_head (hc : Framed Lb) {c : ByteArray} (r : WriteRep E Lb a.L a.f h w m)
    (hs : h.strm = .compress w) (hl : h.lastErr = .ok) (ab : Able E a.L w m)
    (sr : Src Lb m a.src c) (hp : a.ptr = a.src.ptr) (ap : a.src.block ∉ blocks a.L)
    (hz : c.size = a.len.toNat) (hn : c.size < 2 ^ 31) :
    Head E Lb a a.L h w c h.file a.src.offset (loaded a m) ∧
      Lb.Step (fun b _ => b ∈ blocks a.L) m (loaded a m) ∧
        ∀ d g G, Lb.Holds d g G m → Lb.Holds d g G (loaded a m) := by
  have l4 : (encode 32 a.len).length = 4 := bsW.encode32_length _
  have R := r.fields.region
  have G := r.fields
  have el : a.len = BitVec.ofNat 32 c.size := by rw [hz]; simp
  have F1 : Fields (write m ⟨a.L.stream.block, 0⟩ 5024 (encode 32 a.len)) a.L.stream.block a.f
      c.size Code.ok := by
    have k (j s : Nat) (h : j + s ≤ 5024 ∨ 5028 ≤ j ∧ j + s ≤ 5104) :=
      field_write_other (b := ⟨a.L.stream.block, 0⟩) (j := 5024) (bs := encode 32 a.len) R
        (i := j) (k := s) (by omega) (by simp only [l4]; omega)
    exact {
      region := R.after_write _ _ _
      handle := (k 0 8 (by omega)).trans G.handle
      bufN := (k 5008 4 (by omega)).trans G.bufN
      writing := (k 5012 1 (by omega)).trans G.writing
      availIn := by rw [← el]; exact field_write_int R (by omega) _
      lastErr := by rw [← hl]; exact (k 5096 4 (by omega)).trans G.lastErr
      initialisedOk := (k 5100 1 (by omega)).trans G.initialisedOk }
  have r1 := rep_store (h' := mid h w c h.file) hc r hs.symm rfl (i := 5024)
    (bs := encode 32 a.len) (.inl (by rw [l4])) (by rw [l4]; omega) F1
  have R1 := r1.fields.region
  have F2 : Fields (write (write m ⟨a.L.stream.block, 0⟩ 5024 (encode 32 a.len))
      ⟨a.L.stream.block, 0⟩ 5016 (encodePtr a.ptr)) a.L.stream.block a.f c.size Code.ok := by
    have k (j s : Nat) (h : j + s ≤ 5016 ∨ 5024 ≤ j ∧ j + s ≤ 5104) :=
      field_write_other (b := ⟨a.L.stream.block, 0⟩) (j := 5016) (bs := encodePtr a.ptr) R1
        (i := j) (k := s) (by omega) (by simp only [encodePtr_length]; omega)
    exact {
      region := R1.after_write _ _ _
      handle := (k 0 8 (by omega)).trans F1.handle
      bufN := (k 5008 4 (by omega)).trans F1.bufN
      writing := (k 5012 1 (by omega)).trans F1.writing
      availIn := (k 5024 4 (by omega)).trans F1.availIn
      lastErr := (k 5096 4 (by omega)).trans F1.lastErr
      initialisedOk := (k 5100 1 (by omega)).trans F1.initialisedOk }
  have r2 := rep_store (h' := mid h w c h.file) hc r1 rfl rfl (i := 5016)
    (bs := encodePtr a.ptr) (.inl (by rw [encodePtr_length]; omega))
    (by rw [encodePtr_length]; omega) F2
  have s1 := handle_step hc r (i := 5024) (bs := encode 32 a.len) (by rw [l4]; omega)
  have s2 := handle_step hc r1 (i := 5016) (bs := encodePtr a.ptr)
    (by rw [encodePtr_length]; omega)
  have st := step_trans s1.1 s2.1
  refine ⟨{
    rep := r2
    able := (ab.store r.distinct _ _).store r.distinct _ _
    src := sr.step st fun _ _ _ => ap
    ptr := by
      have := field_write_ptr R1 (i := 5016) (by omega) a.ptr
      rw [hp] at this
      exact (congrArg (fun p => field (write (write m ⟨a.L.stream.block, 0⟩ 5024
        (encode 32 a.len)) ⟨a.L.stream.block, 0⟩ 5016 (encodePtr p)) ⟨a.L.stream.block, 0⟩ 5016 8)
          hp).trans this
    apart := ap
    small := hn }, st, fun d g G hg => s2.2 _ _ _ (s1.2 _ _ _ hg)⟩

/-! ## The function -/

/-- Enough blocks for every call. -/
def fuelBound : Nat := 2 ^ 31

theorem refused_iff (hn : a.ptr = .null ↔ a.buf = none) :
    refused a.ptr a.len = true ↔ a.buf = none ∨ a.len.toInt < 0 := by
  unfold refused
  rw [Bool.or_eq_true, beq_iff_eq, hn, BitVec.slt, decide_eq_true_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- **`BZ2_bzWrite` on every call that meets `Pre`.** -/
theorem refines (hc : Callees E Lb) (hz : BZ2_bzCompress.Spec E (E.call "BZ2_bzCompress"))
    (hs : StackRoom E m 5312) (pre : Pre E Lb m a) :
    ∃ m', (∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.handlePtr a.ptr
        (Bits.ofBitVec a.len)).run m = .ok ((), m')) ∧ Post E Lb a m a.reply m' := by
  have he : ErrOk Lb a.err m := pre.err
  have g0 := goes_enter (E := E) he.intAt a.handlePtr a.ptr (Bits.ofBitVec a.len)
  have fin {n : Nat} {m' : Mem} (hn : n + 1 ≤ fuelBound)
      (g : Goes E n (.bb (errPtr a.err) a.handlePtr a.ptr (Bits.ofBitVec a.len)) m .bb128 m') :
      ∃ k ≤ fuelBound, ∀ fuel, (lifted E (fuel + k) (errPtr a.err) a.handlePtr a.ptr
        (Bits.ofBitVec a.len)).run m = .ok ((), m') :=
    let ⟨k, hk, e⟩ := g.ret
    ⟨k, hk.trans hn, e⟩
  obtain ⟨s1, -, hold1⟩ := err_step hc.toFramed pre.ready he 0
  cases hh : a.handle with
  | none =>
    -- a null handle
    have hp : a.handlePtr = .null := by unfold Args.handlePtr; rw [hh]
    have he1 := he.step s1
    obtain ⟨s2, -, hold2⟩ := err_step hc.toFramed s1.ready he1 (BitVec.ofInt 32 (-2))
    have hr : a.reply = Bzip2.Oracle.Stdio.setErr none .paramError () a.alloc := by
      unfold Args.reply
      rw [hh]
      rfl
    refine ⟨setErr a.err (BitVec.ofInt 32 (-2)) (setErr a.err 0 m), fin (n := 3 + 4) (by
      unfold fuelBound; omega) ?_, ?_⟩
    · rw [hp] at g0 ⊢
      exact g0.trans (goes_null he1.intAt _ _)
    · rw [hr]
      exact {
        code := ⟨_, rfl, setErr_code he1 _⟩
        write := fun h w h1 => by rw [hh] at h1; cases h1
        null := fun _ => rfl
        read := fun h w h1 => by rw [hh] at h1; cases h1
        others := fun d g G _ hg => hold2 _ _ _ (hold1 _ _ _ hg)
        step := (trans_same s1 s2).mono fun _ _ h => .inl h
        alloc := rfl }
  | some h =>
  have hne : a.handle ≠ none := by rw [hh]; simp
  have hp : a.handlePtr = .mem a.hb 0 := by unfold Args.handlePtr; rw [hh]
  obtain ⟨pl, eb⟩ := pre.placed hne
  have RA : Region m ⟨a.hb, 0⟩ 5104 ∧ ∀ i, ¬ Lb.Own m a.hb i := by
    cases hst : h.strm with
    | compress w =>
      have r := (pre.write h w hh hst).1
      exact ⟨r.fields.region, r.apart _ (block_object (stream_mem _))⟩
    | decompress s =>
      have r := pre.read h s hh hst
      exact ⟨r.region, r.apart⟩
  obtain ⟨R, own⟩ := RA
  have R1 := region_err (err := a.err) R 0
  have pl1 := pl.step s1 (own 0)
  obtain ⟨s2, own2, hold2⟩ := both_step hc.toFramed pre.ready he R own 0
  have R2 := region_both (err := a.err) R 0
  have he2 := he.step s2
  have st2 := s2.mono (writes_of hne)
  have oth2 : Lb.Others a.f m (setBoth a.err a.hb 0 m) := fun d g G _ hg => hold2 _ _ _ hg
  have g1 := goes_param (E := E) R1 pl1 (errPtr a.err) a.ptr a.len (usable_err pre.usable 0)
  rw [hp] at g0
  -- a refused call: the postcondition, by the kind of the handle
  have refuse (c : Code) (hr : a.reply = Bzip2.Oracle.Stdio.setErr (some h) c () a.alloc) :
      Post E Lb a m a.reply (setBoth a.err a.hb (BitVec.ofInt 32 c.value)
        (setBoth a.err a.hb 0 m)) := by
    rw [hr]
    cases hst : h.strm with
    | compress w =>
      obtain ⟨r, hb⟩ := pre.write h w hh hst
      have r2 := both_rep hc.toFramed r he hb .ok
      refine post_write (n := 0) (k := 0) (h' := { h with lastErr := .ok }) (w' := w) hc.toFramed hh
        hst ?_ he2 hb (pl.step s2 (own 0)) ?_ oth2 st2 rfl rfl rfl rfl
      · rw [handle_compress.moved_zero]; exact r2
      · rw [handle_compress.moved_zero]
        exact fun h1 h2 => both_able h1 r.distinct hb h2 _
    | decompress s =>
      obtain ⟨s3, -, hold3⟩ := both_step hc.toFramed s2.ready he2 R2 own2
        (BitVec.ofInt 32 c.value)
      exact {
        code := ⟨_, rfl, setBoth_code he2 eb _⟩
        write := fun h1 w h2 h3 => by
          rw [hh] at h2; cases h2; rw [hst] at h3; cases h3
        null := fun h1 => absurd h1 hne
        read := fun h1 s1 h2 _ => by
          rw [hh] at h2; cases h2; exact ⟨c, rfl, rfl, rfl⟩
        others := fun d g G _ hg => hold3 _ _ _ (hold2 _ _ _ hg)
        step := trans_same st2 (s3.mono (writes_of hne))
        alloc := rfl }
  by_cases hrf : refused a.ptr a.len = true
  · -- `BZ_PARAM_ERROR`
    rw [ite_eq_left hrf] at g1
    refine ⟨_, fin (n := 3 + 2 + 4) (by unfold fuelBound; omega) ?_, refuse .paramError ?_⟩
    · rw [hp]
      exact (g0.trans g1).trans (goes_exit he2.intAt R2 _
        (t := .bb18 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb19 (.mem a.hb 0))
        (t1 := .bb21 (.mem a.hb 0)) (l2 := .bb128) rfl rfl rfl rfl)
    · unfold Args.reply
      rw [hh]
      rcases (refused_iff pre.null).mp hrf with h1 | h1
      · rw [h1]; rfl
      · cases hb : a.buf with
        | none => rfl
        | some c => simp only [Bzip2.Oracle.Stdio.write, h1, ↓reduceIte]
  rw [ite_eq_right hrf] at g1
  rw [refused_iff pre.null, not_or] at hrf
  obtain ⟨hb0, hlen⟩ := hrf
  obtain ⟨c, hbuf⟩ := Option.ne_none_iff_exists'.mp hb0
  cases hst : h.strm with
  | decompress s =>
    -- `BZ_SEQUENCE_ERROR`
    have r := pre.read h s hh hst
    have hw : field (setBoth a.err a.hb 0 m) ⟨a.hb, 0⟩ 5012 1 = some (encode 8 (0 : BitVec 8)) := by
      unfold setBoth
      rw [field_write_other R1 (by omega) (by simp only; omega)]
      unfold field
      rw [setErr_ne eb]
      exact r.writing
    have g2 := goes_writing (E := E) R2 hw (errPtr a.err) a.ptr (Bits.ofBitVec a.len)
    rw [ite_eq_left rfl] at g2
    refine ⟨_, fin (n := 3 + 2 + 1 + 4) (by unfold fuelBound; omega) ?_,
      refuse .sequenceError ?_⟩
    · rw [hp]
      exact ((g0.trans g1).trans g2).trans (goes_exit he2.intAt R2 _
        (t := .bb30 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb31 (.mem a.hb 0))
        (t1 := .bb33 (.mem a.hb 0)) (l2 := .bb128) rfl rfl rfl rfl)
    · unfold Args.reply
      rw [hh, hbuf]
      simp only [Bzip2.Oracle.Stdio.write, hlen, hst, ↓reduceIte]
  | compress w =>
  obtain ⟨r, hb⟩ := pre.write h w hh hst
  have r2 : WriteRep E Lb a.L a.f { h with lastErr := .ok } w (setBoth a.err a.hb 0 m) :=
    both_rep hc.toFramed r he hb .ok
  have g2 := goes_writing (E := E) R2 r2.fields.writing (errPtr a.err) a.ptr (Bits.ofBitVec a.len)
  rw [ite_eq_right (by decide)] at g2
  obtain ⟨v, m3, call, iff, hold3, s3, oth3⟩ := hc.ferror .write a.f h.file _ r2.file r.isOpen
  have g3 := goes_ferror (E := E) R2 r2.fields.handle call (errPtr a.err) a.ptr
    (Bits.ofBitVec a.len)
  have r3 : WriteRep E Lb a.L a.f { h with lastErr := .ok } w m3 := rep_call r2 s3 hold3 r.isOpen
  have R3 := r3.fields.region
  have he3 := he2.step s3
  have st3 := step_call st2 s3
  have o3 := oth2.trans oth3
  have pl3 := (pl.step s2 (own 0)).step s3 (own2 0)
  have ab3 (h1 : Able E a.L w m) (h2 : ∀ e o, a.err = some e →
      E.glob "blocksort.c:incs" ≠ .mem e.block o) : Able E a.L w m3 :=
    able_call hc r2 (both_able h1 r.distinct hb h2 _) s3
  -- a return before the loop
  have early (c : Code) (hr : a.reply = Bzip2.Oracle.Stdio.setErr (some h) c () a.alloc) :
      Post E Lb a m a.reply (setBoth a.err a.hb (BitVec.ofInt 32 c.value) m3) := by
    rw [hr]
    refine post_write (n := 0) (k := 0) (h' := { h with lastErr := .ok }) (w' := w) hc.toFramed hh
      hst ?_ he3 hb pl3 ?_ o3 st3 rfl rfl rfl rfl
    · rw [handle_compress.moved_zero]; exact r3
    · rw [handle_compress.moved_zero]; exact ab3
  by_cases hv : v = 0
  swap
  · -- `BZ_IO_ERROR`
    rw [ite_eq_right hv] at g3
    refine ⟨_, fin (n := 3 + 2 + 1 + 1 + 4) (by unfold fuelBound; omega) ?_, early .ioError ?_⟩
    · rw [hp]
      exact (((g0.trans g1).trans g2).trans g3).trans (goes_exit he3.intAt R3 _
        (t := .bb43 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb44 (.mem a.hb 0))
        (t1 := .bb46 (.mem a.hb 0)) (l2 := .bb128) rfl rfl rfl rfl)
    · unfold Args.reply
      rw [hh, hbuf]
      simp only [Bzip2.Oracle.Stdio.write, hlen, hst, iff.mp hv, ↓reduceIte]
  rw [ite_eq_left hv] at g3
  have hferr : h.file.ferror = false := Bool.eq_false_iff.mpr fun e => iff.mpr e hv
  have g4 := goes_empty (E := E) (m := m3) (n := a.hb) (errPtr a.err) a.ptr a.len
  by_cases hl0 : a.len = 0
  · -- nothing to write
    rw [ite_eq_left hl0] at g4
    refine ⟨_, fin (n := 3 + 2 + 1 + 1 + 1 + 4) (by unfold fuelBound; omega) ?_, early .ok ?_⟩
    · rw [hp]
      exact ((((g0.trans g1).trans g2).trans g3).trans g4).trans (goes_exit he3.intAt R3 _
        (t := .bb53 (errPtr a.err) (.mem a.hb 0)) (l1 := .bb54 (.mem a.hb 0))
        (t1 := .bb56 (.mem a.hb 0)) (l2 := .bb128) rfl rfl rfl rfl)
    · unfold Args.reply
      rw [hh, hbuf, hl0]
      simp only [Bzip2.Oracle.Stdio.write, hst, hferr]
      rfl
  -- the loop
  rw [ite_eq_right hl0] at g4
  have hpos : 0 < a.len.toInt := by
    rcases Int.lt_or_eq_of_le (Int.not_lt.mp hlen) with h1 | h1
    · exact h1
    · exact absurd (BitVec.eq_of_toInt_eq (h1.symm.trans (by decide))) hl0
  have hti : a.len.toInt.toNat = a.len.toNat ∧ a.len.toNat < 2 ^ 31 ∧ 0 < a.len.toNat := by
    have := a.len.isLt
    rw [BitVec.toInt_eq_toNat_cond] at hpos ⊢
    split at hpos <;> omega
  have P := pre.loop h w c ⟨hh, hst, hbuf, hpos, hferr⟩
  have hcz : (c.extract 0 a.len.toNat).size = a.len.toNat := by
    have := P.size
    rw [ByteArray.size_extract]; omega
  have sr3 : Src Lb m3 a.src (c.extract 0 a.len.toNat) := by
    refine (P.src.step s2 fun i h1 h2 => ?_).step s3 fun _ _ _ => id
    rw [hcz] at h2
    rintro (⟨e, he', hbe, h3, h4⟩ | h3)
    · have := P.src_err e he' hbe.symm
      omega
    · exact P.src_apart (by rw [h3]; exact stream_mem a.L)
  obtain ⟨H, st4, hold4⟩ := loaded_head hc.toFramed r3 hst rfl (ab3 P.able P.err) sr3 P.ptr
    P.src_apart hcz (by rw [hcz]; exact hti.2.1)
  have g5 := goes_loaded (E := E) R3 (errPtr a.err) a.ptr a.len
  have fuelEq : outputFuel = 2 ^ 28 - 1 + 1 + (2 ^ 32 - 2 ^ 28) := by unfold outputFuel; omega
  have reply : a.reply = Bzip2.Oracle.Stdio.setErr (some { h with
        file := (writeLoop outputFuel w (c.extract 0 a.len.toNat) h.file a.alloc).2.2.2
        strm := .compress (writeLoop outputFuel w (c.extract 0 a.len.toNat) h.file a.alloc).2.1
        unused := (writeLoop outputFuel w (c.extract 0 a.len.toNat) h.file a.alloc).2.2.1 })
      (writeLoop outputFuel w (c.extract 0 a.len.toNat) h.file a.alloc).1 () a.alloc := by
    have z : (a.len.toInt == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    unfold Args.reply
    rw [hh, hbuf]
    simp only [Bzip2.Oracle.Stdio.write, hlen, hst, hferr, z, hti.1, Bool.false_eq_true,
      ↓reduceIte]
  have num := P.number _ _ (by rw [reply]; rfl) rfl
  obtain ⟨m5, D, g6⟩ := loop hc hz a.alloc (2 ^ 32 - 2 ^ 28) P.fits (2 ^ 28 - 1) a.L w _ h.file
    a.src.offset (loaded a m3) rfl (hs.of_same ((st3.stack).trans st4.stack)) (he3.step st4) H hferr
    (by rw [hcz]; exact hti.2.2) (.first (by rw [hv] at call; exact call))
    (fun hm => by
      have := P.able.runs.enough hm (input := c.extract 0 a.len.toNat)
        (by rw [hcz]; exact hti.2.1)
      unfold passes at this
      exact this)
    (by rw [← fuelEq]; exact num)
  rw [← fuelEq] at D g6
  obtain ⟨n, k, io, H5⟩ := D.head
  have st5 := step_trans st4 D.step
  have st6 : Lb.Step a.writes m m5 :=
    trans_same st3 (st5.mono fun b i hb => .inr ⟨hne, hb⟩)
  refine ⟨_, fin (n := 3 + 2 + 1 + 1 + 1 + 1 + (5 * (2 ^ 28 - 1) + 9))
    (by unfold fuelBound; omega) ?_, post_write (c := (writeLoop outputFuel w
      (c.extract 0 a.len.toNat) h.file a.alloc).1) hc.toFramed hh hst H5.rep (he3.step st5) hb
      (pl3.step st5 (r3.apart _ (block_object (stream_mem _)) 0)) (fun _ _ => H5.able)
      ((o3.trans fun d g G _ hg => hold4 _ _ _ hg).trans D.others) st6
      (by rw [reply]; rfl) (by rw [reply]; rfl) (by rw [reply]; rfl) (by rw [reply]; rfl)⟩
  rw [hp]
  exact (((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6

end Bzip2.Bridge.Fn.BZ2_bzWrite
