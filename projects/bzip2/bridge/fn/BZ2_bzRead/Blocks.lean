import fn.BZ2_bzRead.Lifted
import fn.BZ2_bzRead.Contract
import fn.BZ2_bzReadOpen.Copy

/-!
# `BZ2_bzRead`: its blocks

`Goes E n l m l' m'`: from the block `l` in the memory `m` the function comes to the block `l'` in
`m'` within `n` blocks. One lemma for each piece of `bzlib.c:1173-1217`, about the memory's bytes
only; what they mean for the handle is in `Loop.lean`.

* `goes_exit`: `BZ_SETERR` (`bzlib.c:886-890`), of which the compiler makes a copy for each return.
* `goes_enter`, `goes_null`, `goes_param`, `goes_writing`, `goes_empty`, `goes_begun`: up to the
  loop (`bzlib.c:1173-1185`).
* `goes_ferror`, `goes_avail`, `goes_feof`, `goes_fread`, `goes_refilled`, `goes_decompress`,
  `goes_feof'`, `goes_ended`, `goes_full`: a pass of the loop (`bzlib.c:1187-1217`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzRead

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Bytes Disj Frame GrowingFrame frame_put at_put
  run_gep1 run_gep0 run_load32 run_loadPtr' run_storeBytes' run_storePtr' run_store32
  enc32_length encodePtr_length)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (or_ofBool)
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr errBytes setErr ErrOk setErr_frame setErr_at run_setErr
  run_field run_field2 run_ne_null run_eq_null null_ne mem_ne mem_eq)

/-- Within `n` blocks, from `l` in `m` to `l'` in `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, Nat.le_refl _, fun fuel => by rw [run_step_succ, h]⟩

/-- The block that returns ends the run. -/
theorem ret {r : Bits 32} (h : Goes E n l m (.bb171 r) m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok (r, m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb171, run_pure]

end Goes

/-- `BZ_SETERR(v)` with a handle: `*bzerror` and `lastErr`. -/
def setBoth (m : Mem) (e : Option (Nat × Nat)) (hb : Nat) (v : BitVec 32) : Mem :=
  putBytes (setErr m e v) hb 5096 (encode 32 v)

theorem setBoth_frame (m : Mem) (e : Option (Nat × Nat)) (hb : Nat) (v : BitVec 32) :
    Frame (fun b k => errBytes e b k ∨ Bytes hb 5096 4 b k) m (setBoth m e hb v) :=
  ((setErr_frame m e v).mono fun _ _ => Or.inl).trans
    ((frame_put ..).mono fun _ _ h => Or.inr (by rwa [enc32_length] at h))

section
variable {E : Env} {e : Option (Nat × Nat)} {n hb : Nat} {m m' : Mem} {f : Ptr}

theorem usable_reg (r : Reg m hb 0 5104) : Usable m (.mem hb 0) :=
  let ⟨_, hx, hl, _⟩ := r
  usable_mem hx hl

/-! ## `BZ_SETERR` -/

/-- **`BZ_SETERR` with a handle**: two tests and two stores. -/
theorem goes_exit (h : ErrOk e n m) (r : Reg m hb 0 5104) (v : BitVec 32) {l t l1 t1 l2 : Label}
    (s1 : step E l = (do
      let i ← ptrNe E (errPtr e) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l1)))
    (s2 : step E t = (do
      store (Bits.ofBitVec v) (errPtr e) 4
      pure (.jump l1)))
    (s3 : step E l1 = (do
      let i ← ptrNe E (.mem hb 0) Ptr.null
      if (← i.branch) then pure (.jump t1) else pure (.jump l2)))
    (s4 : step E t1 = (do
      let i ← gep (.mem hb 0) [5096]
      store (Bits.ofBitVec v) i 8
      pure (.jump l2))) :
    Goes E 4 l m l2 (setBoth m e hb v) := by
  have first : Goes E 2 l m l1 (setErr m e v) := by
    rcases e with _ | ⟨b, o⟩
    · refine (Goes.one ?_).mono (by omega)
      rw [s1]
      simp only [run_bind, errPtr, run_ne_null E (usable_null m), null_ne, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
    · refine Goes.trans (n := 1) (n' := 1) (Goes.one (m' := m) (l' := t) ?_) (Goes.one ?_)
      · rw [s1]
        have ne : (errPtr (some (b, o)) != Ptr.null) = true := mem_ne b o
        simp only [run_bind, run_ne_null E h.usable, ne, Bits.run_branch, ↓reduceIte, run_pure]
      · rw [s2]
        simp only [run_bind, run_setErr h v, run_pure]
  have r' := (setErr_frame m e v).reg r
  refine first.trans (n' := 2) (Goes.trans (n := 1) (n' := 1) (m' := setErr m e v) (l' := t1)
    (Goes.one ?_) (Goes.one ?_))
  · rw [s3]
    simp only [run_bind, run_ne_null E (usable_reg r'), mem_ne, Bits.run_branch, ↓reduceIte,
      run_pure]
  · rw [s4]
    have g := run_field r' 5096 (by omega)
    have s := run_store32 (a := 8) r' (v := v) (k := 5096) rfl (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at g s
    simp only [run_bind, g, s, run_pure, setBoth]

/-! ## Up to the loop -/

/-- The first `BZ_SETERR`'s store to `*bzerror` (`bzlib.c:1173`). -/
theorem goes_enter (h : ErrOk e n m) (p buf : Ptr) (len : Bits 32) :
    Goes E 2 (.bb (errPtr e) p buf len) m (.bb6 (errPtr e) buf len p) (setErr m e 0) := by
  rcases e with _ | ⟨b, o⟩
  · refine (Goes.one ?_).mono (by omega)
    simp only [step, bb, run_bind, errPtr, run_ne_null E (usable_null m), null_ne, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
  · refine Goes.trans (n := 1) (n' := 1) (m' := m)
      (l' := .bb5 (errPtr (some (b, o))) buf len p) (Goes.one ?_) (Goes.one ?_)
    · have ne : (errPtr (some (b, o)) != Ptr.null) = true := mem_ne b o
      simp only [step, bb, run_bind, run_ne_null E h.usable, ne, Bits.run_branch, ↓reduceIte,
        run_pure]
    · simp only [step, bb5, run_bind, run_setErr h 0, run_pure]

/-- **A null handle** (`bzlib.c:1175-1176`). -/
theorem goes_null (h : ErrOk e n m) (buf : Ptr) (len : Bits 32) :
    Goes E 4 (.bb6 (errPtr e) buf len .null) m (.bb171 (Bits.ofBitVec (0 : BitVec 32)))
      (setErr m e (BitVec.ofInt 32 (-2))) := by
  refine Goes.trans (n := 1) (n' := 3) (m' := m) (l' := .bb16 (errPtr e) .null) (Goes.one ?_) ?_
  · have pi : (ptrtoint E 64 .null).run m = .ok (⟨0, BitVec.allOnes 64, .nullAddr⟩, m) := by
      simp [ptrtoint, run_usable (usable_null m)]
    have heq : Bits.eq (⟨0, BitVec.allOnes 64, .nullAddr⟩ : Bits 64)
        (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool true := by decide
    simp only [step, bb6, run_bind, pi, Bits.run_branch, heq, run_pure, ↓reduceIte]
  refine Goes.trans (n := 2) (n' := 1) (l' := .bb19 .null)
    (m' := setErr m e (BitVec.ofInt 32 (-2))) ?_ (Goes.one ?_)
  · rcases e with _ | ⟨b, o⟩
    · refine (Goes.one ?_).mono (by omega)
      simp only [step, bb16, run_bind, errPtr, run_ne_null E (usable_null m), null_ne,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
    · refine Goes.trans (n := 1) (n' := 1) (m' := m)
        (l' := .bb18 (errPtr (some (b, o))) .null) (Goes.one ?_) (Goes.one ?_)
      · have ne : (errPtr (some (b, o)) != Ptr.null) = true := mem_ne b o
        simp only [step, bb16, run_bind, run_ne_null E h.usable, ne, Bits.run_branch, ↓reduceIte,
          run_pure]
      · simp only [step, bb18, run_bind, run_setErr h, run_pure]
  · simp only [step, bb19, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]

theorem Placed.frame {W : Nat → Nat → Prop} (h : Placed hb m) (G : GrowingFrame W m m') :
    Placed hb m' := by
  obtain ⟨x, ad, hx, ha, h0, h1⟩ := h
  obtain ⟨y, hy, -, -, -, s, a, -⟩ := G.obj hb x hx
  exact ⟨y, ad, hy, a.trans ha, h0, by omega⟩

/-- Is the call refused with `BZ_PARAM_ERROR` (`bzlib.c:1175`), if the handle is not null? -/
def refused (buf : Ptr) (len : BitVec 32) : Bool := buf == .null || len.slt 0

/-- With a handle, `BZ_SETERR`'s store to `lastErr`, and the parameter check
(`bzlib.c:1173-1176`). -/
theorem goes_param (r : Reg m hb 0 5104) (pl : Placed hb m) (arg buf : Ptr) (len : BitVec 32)
    (ub : Usable m buf) :
    Goes E 2 (.bb6 arg buf len (.mem hb 0)) m
      (if refused buf len then .bb16 arg (.mem hb 0) else .bb24 arg buf len (.mem hb 0))
      (putBytes m hb 5096 (encode 32 (0 : BitVec 32))) := by
  refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := .bb8 arg buf len (.mem hb 0))
    (Goes.one ?_) (Goes.one ?_)
  · have us := usable_reg r
    obtain ⟨x, hx, hl, hw, hs⟩ := id r
    obtain ⟨y, ad, hy, ha, pos, fits⟩ := pl
    rw [hx, Option.some.injEq] at hy
    subst hy
    have ea : E.addr m hb = ad := by simp [Env.addr, Mem.addrOf, hx, ha]
    rw [← ea] at pos fits
    have ex : m[hb]! = x := by simp [getElem!_def, hx]
    have pi := run_ptrtoint E 64 us (le_refl _) (by omega) (by rw [ex]; exact fits)
    have ne : Bits.eq (⟨BitVec.ofNat 64 (E.addr m hb + (0 : Int).toNat), BitVec.allOnes 64,
        .addr hb⟩ : Bits 64) (Bits.ofBitVec (0 : BitVec 64)) = Bits.ofBool false := by
      unfold Bits.eq Bits.icmp
      rw [ite_eq_left ⟨rfl, rfl⟩]
      congr 1
      rw [beq_eq_false_iff_ne]
      intro c
      have := congrArg BitVec.toNat c
      simp only [Int.toNat_zero, Nat.add_zero, BitVec.toNat_ofNat, Bits.ofBitVec_val,
        BitVec.ofNat_eq_ofNat, Nat.zero_mod] at this
      omega
    simp only [step, bb6, run_bind, pi, ne, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · have g := run_field r 5096 (by omega)
    have s := run_store32 (a := 8) r (v := 0) (k := 5096) rfl (by omega) (by omega) (by omega)
    simp only [Nat.cast_ofNat] at g s
    have F := frame_put m hb 5096 (encode 32 (0 : BitVec 32))
    have r' := F.reg r
    have ub' : Usable (putBytes m hb 5096 (encode 32 (0 : BitVec 32))) buf := F.growing.usable ub
    simp only [step, bb8, run_bind, g, s, run_eq_null E (usable_reg r'), run_eq_null E ub', mem_eq,
      or_ofBool, bits_simp, Bits.run_branch, Bool.false_or]
    unfold refused
    split <;> rfl

/-- **A handle opened for writing** or not (`bzlib.c:1178`). -/
theorem goes_writing (r : Reg m hb 0 5104) (w : BitVec 8) (hw : At m hb 5012 [.val w])
    (arg buf : Ptr) (len : Bits 32) :
    Goes E 1 (.bb24 arg buf len (.mem hb 0)) m
      (if w != 0 then .bb28 arg (.mem hb 0) else .bb36 arg buf len (.mem hb 0)) m := by
  refine Goes.one ?_
  have g := run_field r 5012 (by omega)
  have ld : (load 8 (.mem hb ((5012 : Nat) : Int)) 4).run m = .ok (Bits.ofBitVec w, m) := by
    obtain ⟨x, hb, hl, _, _⟩ := id r
    obtain ⟨x', hb', hs, hr⟩ := hw.bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hs hr
    refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hr]
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val w
  simp only [Nat.cast_ofNat] at g ld
  simp only [step, bb24, run_bind, g, ld, bits_simp, Bits.run_branch]
  split <;> rfl

/-- `len == 0` (`bzlib.c:1181`). -/
theorem goes_empty (arg buf p : Ptr) (len : BitVec 32) :
    Goes E 1 (.bb36 arg buf len p) m
      (if len == 0 then .bb38 arg p else .bb46 arg buf len p) m := by
  refine Goes.one ?_
  simp only [step, bb36, run_bind, bits_simp, Bits.run_branch]
  split <;> rfl

/-- `avail_out = len; next_out = buf` (`bzlib.c:1184-1185`). -/
theorem goes_begun (r : Reg m hb 0 5104) (arg buf : Ptr) (len : BitVec 32) :
    Goes E 1 (.bb46 arg buf len (.mem hb 0)) m (.bb51 arg len (.mem hb 0))
      (putBytes (putBytes m hb 5048 (encode 32 len)) hb 5040 (encodePtr buf)) := by
  refine Goes.one ?_
  have g := run_field r 5016 (by omega)
  have g2 := run_field2 r 5016 32 (by omega)
  have s := run_store32 (a := 8) r (v := len) (k := 5048) rfl (by omega) (by omega) (by omega)
  have r' : Reg (putBytes m hb 5048 (encode 32 len)) hb 0 5104 := r.put
  have g' := run_field r' 5016 (by omega)
  have g3 := run_field2 r' 5016 24 (by omega)
  have s' := run_storePtr' r' (p := buf) (k := 5040) rfl (by omega) (by omega) (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at g g2 s g' g3 s'
  simp only [step, bb46, run_bind, g, g2, s, g', g3, s', run_pure]

/-! ## A pass of the loop -/

/-- `bzf->handle`. -/
theorem run_handle (r : Reg m hb 0 5104) (hf : At m hb 0 (encodePtr f)) :
    (gep (.mem hb 0) []).run m = .ok (.mem hb 0, m) ∧
      (loadPtr (.mem hb 0) 8).run m = .ok (f, m) :=
  ⟨run_gep0 r (by omega) (by omega), run_loadPtr' r (k := 0) rfl hf (by omega)⟩

/-- `ferror` (`bzlib.c:1189`). -/
theorem goes_ferror (r : Reg m hb 0 5104) (hf : At m hb 0 (encodePtr f)) (arg : Ptr)
    (len : Bits 32) {v : BitVec 32}
    (call : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 v, m')) :
    Goes E 1 (.bb51 arg len (.mem hb 0)) m
      (if v != 0 then .bb56 arg (.mem hb 0) else .bb64 arg len (.mem hb 0)) m' := by
  refine Goes.one ?_
  obtain ⟨g, l⟩ := run_handle r hf
  simp only [step, bb51, run_bind, g, l, call, Val.run_asInt, bits_simp, Bits.run_branch]
  split <;> rfl

/-- `avail_in == 0` (`bzlib.c:1192`). -/
theorem goes_avail (r : Reg m hb 0 5104) (v : BitVec 32) (h : At m hb 5024 (encode 32 v))
    (arg : Ptr) (len : Bits 32) :
    Goes E 1 (.bb64 arg len (.mem hb 0)) m
      (if v == 0 then .bb69 arg len (.mem hb 0) else .bb103 arg len (.mem hb 0)) m := by
  refine Goes.one ?_
  have g := run_field r 5016 (by omega)
  have g2 := run_field2 r 5016 8 (by omega)
  have l := run_load32 (a := 8) r (k := 5024) rfl h (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at g g2 l
  simp only [step, bb64, run_bind, g, g2, l, bits_simp, Bits.run_branch]
  split <;> rfl

/-- `myfeof` (`bzlib.c:1192`). -/
theorem goes_feof (r : Reg m hb 0 5104) (hf : At m hb 0 (encodePtr f)) (arg : Ptr)
    (len : Bits 32) {v : BitVec 8}
    (call : (E.call "myfeof" [.ptr f]).run m = .ok (.int 8 v, m')) :
    Goes E 1 (.bb69 arg len (.mem hb 0)) m
      (if v != 0 then .bb103 arg len (.mem hb 0) else .bb74 arg len (.mem hb 0)) m' := by
  refine Goes.one ?_
  obtain ⟨g, l⟩ := run_handle r hf
  simp only [step, bb69, run_bind, g, l, call, Val.run_asInt, bits_simp, Bits.run_branch]
  split <;> rfl

/-- `fread` and `ferror` (`bzlib.c:1193-1195`). -/
theorem goes_fread {m1 : Mem} (r : Reg m hb 0 5104) (hf : At m hb 0 (encodePtr f))
    (r1 : Reg m1 hb 0 5104) (hf1 : At m1 hb 0 (encodePtr f)) (arg : Ptr) (len : Bits 32)
    {k : Nat} {v : BitVec 32}
    (read : (callExt E "fread" [.ptr (.mem hb ((8 : Nat) : Int)), .int 64 (1 : BitVec 64),
      .int 64 (5000 : BitVec 64), .ptr f]).run m = .ok (.int 64 (BitVec.ofNat 64 k), m1))
    (call : (callExt E "ferror" [.ptr f]).run m1 = .ok (.int 32 v, m')) :
    Goes E 1 (.bb74 arg len (.mem hb 0)) m
      (if v != 0 then .bb85 arg (.mem hb 0)
        else .bb93 arg len (.mem hb 0) (Bits.ofBitVec (BitVec.ofNat 32 k))) m' := by
  refine Goes.one ?_
  obtain ⟨g, l⟩ := run_handle r hf
  obtain ⟨g', l'⟩ := run_handle r1 hf1
  have g1 := run_field r 8 (by omega)
  have g2 := run_gep0 r (z := ((8 : Nat) : Int)) (by omega) (by omega)
  have wd : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [Nat.cast_ofNat] at g1 g2 read
  simp only [step, bb74, run_bind, g, l, g', l', g1, g2, read, call, Val.run_asInt, bits_simp,
    Bits.run_branch, wd]
  split <;> rfl

/-- `bufN = n; avail_in = bufN; next_in = buf` (`bzlib.c:1197-1199`). -/
theorem goes_refilled (r : Reg m hb 0 5104) (arg : Ptr) (len : Bits 32) (v : BitVec 32) :
    Goes E 1 (.bb93 arg len (.mem hb 0) (Bits.ofBitVec v)) m (.bb103 arg len (.mem hb 0))
      (refilled hb m v) := by
  refine Goes.one ?_
  have g := run_field r 5008 (by omega)
  have s := run_store32 (a := 8) r (v := v) (k := 5008) rfl (by omega) (by omega) (by omega)
  have a1 : At (putBytes m hb 5008 (encode 32 v)) hb 5008 (encode 32 v) :=
    at_put (r.sub (o' := 5008) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have r1 : Reg (putBytes m hb 5008 (encode 32 v)) hb 0 5104 := r.put
  have g1 := run_field r1 5008 (by omega)
  have l1 := run_load32 (a := 8) r1 (k := 5008) rfl a1 (by omega)
  have g2 := run_field r1 5016 (by omega)
  have g3 := run_field2 r1 5016 8 (by omega)
  have s1 := run_store32 (a := 8) r1 (v := v) (k := 5024) rfl (by omega) (by omega) (by omega)
  have r2 : Reg (putBytes (putBytes m hb 5008 (encode 32 v)) hb 5024 (encode 32 v)) hb 0 5104 :=
    r1.put
  have g4 := run_field r2 8 (by omega)
  have g5 := run_gep0 r2 (z := ((8 : Nat) : Int)) (by omega) (by omega)
  have g6 := run_field r2 5016 (by omega)
  have g7 := run_gep0 r2 (z := ((5016 : Nat) : Int)) (by omega) (by omega)
  have s2 := run_storePtr' r2 (p := .mem hb ((8 : Nat) : Int)) (k := 5016) rfl (by omega)
    (by omega) (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at g s g1 l1 g2 g3 s1 g4 g5 g6 g7 s2
  simp only [step, bb93, run_bind, g, s, g1, l1, g2, g3, s1, g4, g5, g6, g7, s2, run_pure,
    refilled, Nat.cast_ofNat]

/-- `BZ2_bzDecompress` (`bzlib.c:1202-1204`): on to the checks, out with `BZ_STREAM_END`, or out
with an error. -/
theorem goes_decompress (r : Reg m hb 0 5104) (arg : Ptr) (len : Bits 32) {v : BitVec 32}
    (call : (E.call "BZ2_bzDecompress" [.ptr (.mem hb ((5016 : Nat) : Int))]).run m =
      .ok (.int 32 (Bits.ofBitVec v), m')) :
    Goes E 1 (.bb103 arg len (.mem hb 0)) m
      (if v == 0 then .bb119 arg len (.mem hb 0) (Bits.ofBitVec v)
        else if v == 4 then .bb145 arg len (.mem hb 0)
        else .bb109 arg (.mem hb 0) (Bits.ofBitVec v)) m' := by
  refine Goes.one ?_
  have g := run_field r 5016 (by omega)
  simp only [Nat.cast_ofNat] at g call
  simp only [step, bb103, run_bind, g, call, Val.run_asInt, Bits.run_switch]
  split
  · rfl
  · split <;> rfl

/-- The checks after `BZ_OK` (`bzlib.c:1207-1211`): out with `BZ_UNEXPECTED_EOF`, or on to the
last check. -/
theorem goes_feof' (r : Reg m hb 0 5104) (hf : At m hb 0 (encodePtr f))
    (r' : Reg m' hb 0 5104) {i o : BitVec 32} (hi : At m' hb 5024 (encode 32 i))
    (ho : At m' hb 5048 (encode 32 o)) (arg : Ptr) (len : Bits 32) {v : BitVec 8}
    (call : (E.call "myfeof" [.ptr f]).run m = .ok (.int 8 v, m')) :
    Goes E 4 (.bb119 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m
      (if v != 0 && i == 0 && o != 0 then .bb135 arg (.mem hb 0)
        else .bb157 arg len (.mem hb 0)) m' := by
  obtain ⟨g, l⟩ := run_handle r hf
  have last : Goes E 1 (.bb143 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m'
      (.bb157 arg len (.mem hb 0)) m' := by
    refine Goes.one ?_
    simp only [step, bb143, run_bind, bits_simp, Bits.run_branch,
      show ((0 : BitVec 32) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte, run_pure]
  have wd : (v.setWidth 32 != 0) = (v != 0) := by
    have : ∀ v : BitVec 8, (v.setWidth 32 != 0) = (v != 0) := by decide
    exact this v
  have b1 := run_field r' 5016 (by omega)
  have b2 := run_field2 r' 5016 8 (by omega)
  have b3 := run_load32 (a := 8) r' (k := 5024) rfl hi (by omega)
  have c2 := run_field2 r' 5016 32 (by omega)
  have c3 := run_load32 (a := 8) r' (k := 5048) rfl ho (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at b1 b2 b3 c2 c3
  have one : Goes E 1 (.bb119 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m
      (if v != 0 then .bb125 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))
        else .bb143 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m' := by
    refine Goes.one ?_
    simp only [step, bb119, run_bind, g, l, call, Val.run_asInt, bits_simp, Bits.run_branch, wd]
    split <;> rfl
  have two : Goes E 1 (.bb125 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m'
      (if i == 0 then .bb130 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))
        else .bb143 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m' := by
    refine Goes.one ?_
    simp only [step, bb125, run_bind, b1, b2, b3, bits_simp, Bits.run_branch]
    split <;> rfl
  have u0 : (0 : BitVec 32).ult o = (o != 0) := by
    rw [Bool.eq_iff_iff, BitVec.ult_iff_lt, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.lt_def]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  have three : Goes E 1 (.bb130 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m'
      (if o != 0 then .bb135 arg (.mem hb 0)
        else .bb143 arg len (.mem hb 0) (Bits.ofBitVec (0 : BitVec 32))) m' := by
    refine Goes.one ?_
    simp only [step, bb130, run_bind, b1, c2, c3, bits_simp, Bits.run_branch, u0]
    split <;> rfl
  by_cases h1 : (v != 0) = true
  · rw [h1, ite_eq_left rfl] at one
    by_cases h2 : (i == 0) = true
    · rw [h2, ite_eq_left rfl] at two
      by_cases h3 : (o != 0) = true
      · rw [h3, ite_eq_left rfl] at three
        simp only [h1, h2, h3, Bool.and_self, ↓reduceIte]
        exact ((one.trans two).trans three).mono (by omega)
      · rw [ite_eq_right h3] at three
        simp only [h1, h2, h3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ((one.trans two).trans three).trans last
    · rw [ite_eq_right h2] at two
      simp only [h1, h2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ((one.trans two).trans last).mono (by omega)
  · rw [ite_eq_right h1] at one
    simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (one.trans last).mono (by omega)

/-- `return len - avail_out` (`bzlib.c:1213`). -/
theorem goes_ended (r : Reg m hb 0 5104) {o : BitVec 32} (ho : At m hb 5048 (encode 32 o))
    (len : BitVec 32) :
    Goes E 1 (.bb152 len (.mem hb 0)) m (.bb171 (Bits.ofBitVec (len - o))) m := by
  refine Goes.one ?_
  have b1 := run_field r 5016 (by omega)
  have c2 := run_field2 r 5016 32 (by omega)
  have c3 := run_load32 (a := 8) r (k := 5048) rfl ho (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at b1 c2 c3
  have s : (sub false false (Bits.ofBitVec len) (Bits.ofBitVec o)).run m =
      .ok (Bits.ofBitVec (len - o), m) := run_sub (by simp) (by simp)
  simp only [step, bb152, run_bind, b1, c2, c3, s, bits_simp, run_pure]

/-- `avail_out == 0` (`bzlib.c:1214`): out, or round again. -/
theorem goes_full (r : Reg m hb 0 5104) {o : BitVec 32} (ho : At m hb 5048 (encode 32 o))
    (arg : Ptr) (len : Bits 32) :
    Goes E 1 (.bb157 arg len (.mem hb 0)) m
      (if o == 0 then .bb162 arg len (.mem hb 0) else .bb51 arg len (.mem hb 0)) m := by
  refine Goes.one ?_
  have b1 := run_field r 5016 (by omega)
  have c2 := run_field2 r 5016 32 (by omega)
  have c3 := run_load32 (a := 8) r (k := 5048) rfl ho (by omega)
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at b1 c2 c3
  simp only [step, bb157, run_bind, b1, c2, c3, bits_simp, Bits.run_branch]
  split <;> rfl

end

end Bzip2.Bridge.Fn.BZ2_bzRead
