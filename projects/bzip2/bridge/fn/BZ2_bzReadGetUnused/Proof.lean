import fn.BZ2_bzReadGetUnused.Lifted
import fn.BZ2_bzReadOpen.Memory

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzReadOpen (errPtr ErrOk setErr run_setErr setErr_frame)
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Disj Bytes frame_put run_gep1 run_load32
  run_loadPtr' run_store32 run_storePtr')
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

private theorem mem_ne_null (b o : Nat) : (Ptr.mem b (o : Int) != Ptr.null) = true := by simp

private theorem or_ofBool (a b : Bool) :
    Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> decide

/-- A bounded sequence of lifted blocks, retaining its exact memory. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m =
    (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, Nat.le_refl _, fun fuel => by rw [run_step_succ, h]⟩

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

theorem ret (h : Goes E n l m .bb51 m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok ((), m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb51, run_pure]

end Goes

/-- The null handle check takes the parameter error branch, for any output pointers. -/
theorem null_handle_check (E : Env) (m : Mem) (err unused nUnused : Ptr) :
    Goes E 1 (.bb err .null unused nUnused) m (.bb5 err .null) m :=
  Goes.one (by
    simp only [step, bb, run_bind, run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, Bits.run_branch, ↓reduceIte, run_pure])

/-- The null handle is never written; `*bzerror` is updated when it is non-null. -/
theorem null_handle_error (E : Env) (m : Mem) (e : Option (Nat × Nat)) (n : Nat)
    (h : ErrOk e n m) :
    Goes E 3 (.bb5 (errPtr e) .null) m .bb51 (setErr m e (BitVec.ofInt 32 (-2))) := by
  rcases e with _ | ⟨b, o⟩
  · refine ((Goes.one (l' := .bb8 .null) (m' := m) ?_).trans
      (Goes.one (l' := .bb51) ?_)).mono (by omega)
    · simp only [step, bb5, errPtr, run_bind, run_ptrNe (usable_null m) (usable_null m),
        bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
    · simp only [step, bb8, run_bind, run_ptrNe (usable_null m) (usable_null m),
        bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
  · refine (Goes.one (l' := .bb7 (.mem b (o : Int)) .null) (m' := m) ?_).trans
      ((Goes.one (l' := .bb8 .null) (m' := setErr m (some (b, o))
        (BitVec.ofInt 32 (-2))) ?_).trans (Goes.one (l' := .bb51) ?_))
    · have hr : (ptrNe E (.mem b (o : Int)) .null).run m =
          .ok (Bits.ofBool ((Ptr.mem b (o : Int)) != .null), m) :=
        run_ptrNe h.usable (usable_null m)
      simp only [step, bb5, errPtr]
      simp only [run_bind, hr, mem_ne_null, Bits.run_branch, ↓reduceIte,
        run_pure]
    · have hr : (store (Bits.ofBitVec (BitVec.ofInt 32 (-2)))
          (.mem b (o : Int)) 4).run m =
          .ok ((), setErr m (some (b, o)) (BitVec.ofInt 32 (-2))) := by
        simpa only [errPtr] using run_setErr h (BitVec.ofInt 32 (-2))
      simp only [step, bb7, run_bind, hr, run_pure]
    · simp only [step, bb8, run_bind, run_ptrNe (usable_null _ ) (usable_null _),
        bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The first return of `BZ2_bzReadGetUnused` (`bzlib.c:1231-1232`) for a null handle.
It terminates, stores `BZ_PARAM_ERROR` through `bzerror` if given, and changes no other byte. -/
theorem null_handle_refines (E : Env) (m : Mem) (e : Option (Nat × Nat)) (n : Nat)
    (h : ErrOk e n m) (unused nUnused : Ptr) (hs : StackRoom E m 0) :
    ∃ k ≤ 5, ∀ fuel,
      (lifted E (fuel + k) (errPtr e) .null unused nUnused).run m =
        .ok ((), setErr m e (BitVec.ofInt 32 (-2))) := by
  have g := (null_handle_check E m (errPtr e) unused nUnused).trans
    (null_handle_error E m e n h)
  simpa only [lifted] using g.ret

/-- Read the `lastErr` field of a live handle and choose the return path. -/
theorem handle_check (E : Env) (m : Mem) (hb : Nat) (err unused nUnused : Ptr)
    (r : Reg m hb 0 5104) (v : BitVec 32) (field : At m hb 5096 (encode 32 v)) :
    Goes E 2 (.bb err (.mem hb 0) unused nUnused) m
      (if v != 4 then .bb17 err (.mem hb 0) else .bb25 err unused nUnused (.mem hb 0)) m := by
  have usable : Usable m (.mem hb 0) := by
    obtain ⟨obj, ho, hl, _, _⟩ := r
    exact usable_mem ho hl
  have first : Goes E 1 (.bb err (.mem hb 0) unused nUnused) m
      (.bb13 err unused nUnused (.mem hb 0)) m := Goes.one (by
    simp only [step, bb, run_bind, run_ptrEq usable (usable_null m),
      show (Ptr.mem hb 0 == Ptr.null) = false by simp, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure])
  refine first.trans (Goes.one ?_)
  have gep := run_gep1 (z := 0) r 5096 (by omega) (by omega) (by omega) (by omega)
  have ld := run_load32 (z := 5096) (k := 5096) (a := 8) r (v := v) rfl field (by decide)
  cases hv : (v != (4 : BitVec 32)) <;>
    simp only [step, bb13, run_bind, gep, zero_add, ld, bits_simp, hv, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]

/-- Once `lastErr` is stream end, the two output pointers select parameter error or success. -/
theorem outputs_check (E : Env) (m : Mem) (hb : Nat) (err unused nUnused : Ptr)
    (hu : Usable m unused) (hn : Usable m nUnused) :
    Goes E 1 (.bb25 err unused nUnused (.mem hb 0)) m
      (if unused == .null || nUnused == .null then .bb29 err (.mem hb 0)
       else .bb37 err unused nUnused (.mem hb 0)) m := by
  refine Goes.one ?_
  cases h1 : (unused == Ptr.null) <;> cases h2 : (nUnused == Ptr.null) <;>
    simp only [step, bb25, run_bind, run_ptrEq hu (usable_null m),
      run_ptrEq hn (usable_null m), h1, h2, or_ofBool, Bits.run_branch,
      Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
      ↓reduceIte, run_pure]

/-- Write a sequence error into the non-null handle after the optional `bzerror` write. -/
theorem sequence_tail (E : Env) (m : Mem) (hb : Nat) (r : Reg m hb 0 5104) :
    Goes E 2 (.bb20 (.mem hb 0)) m .bb51
      (putBytes m hb 5096 (encode 32 (BitVec.ofInt 32 (-1)))) := by
  have usable : Usable m (.mem hb 0) := by
    obtain ⟨obj, ho, hl, _, _⟩ := r
    exact usable_mem ho hl
  refine (Goes.one (l' := .bb22 (.mem hb 0)) (m' := m) ?_).trans (Goes.one ?_)
  · simp only [step, bb20, run_bind, run_ptrNe usable (usable_null m),
      show (Ptr.mem hb 0 != Ptr.null) = true by simp, Bits.run_branch, ↓reduceIte,
      run_pure]
  · have gep := run_gep1 (z := 0) r 5096 (by omega) (by omega) (by omega) (by omega)
    have st := run_store32 (z := 5096) (k := 5096) (a := 8) r
      (v := BitVec.ofInt 32 (-1)) rfl (by omega) (by omega) (by decide)
    simp only [step, bb22, run_bind, gep, zero_add, st, run_pure]

/-- The second return (`bzlib.c:1233-1234`) writes `BZ_SEQUENCE_ERROR` to both error slots. -/
theorem sequence_return (E : Env) (m : Mem) (hb : Nat) (e : Option (Nat × Nat))
    (n : Nat) (er : ErrOk e n m) (r : Reg m hb 0 5104) :
    Goes E 4 (.bb17 (errPtr e) (.mem hb 0)) m .bb51
      (putBytes (setErr m e (BitVec.ofInt 32 (-1))) hb 5096
        (encode 32 (BitVec.ofInt 32 (-1)))) := by
  let m1 := setErr m e (BitVec.ofInt 32 (-1))
  have r1 : Reg m1 hb 0 5104 := (setErr_frame m e (BitVec.ofInt 32 (-1))).reg r
  have tail := sequence_tail E m1 hb r1
  rcases e with _ | ⟨b, o⟩
  · have first : Goes E 1 (.bb17 .null (.mem hb 0)) m (.bb20 (.mem hb 0)) m :=
      Goes.one (by
        simp only [step, bb17, run_bind, run_ptrNe (usable_null m) (usable_null m),
          bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])
    simpa only [m1, setErr, errPtr] using (first.trans tail).mono (by omega : 1 + 2 ≤ 4)
  · have first : Goes E 1 (.bb17 (errPtr (some (b, o))) (.mem hb 0)) m
        (.bb19 (errPtr (some (b, o))) (.mem hb 0)) m := Goes.one (by
        have hr : (ptrNe E (.mem b (o : Int)) .null).run m =
            .ok (Bits.ofBool ((Ptr.mem b (o : Int)) != .null), m) :=
          run_ptrNe er.usable (usable_null m)
        simp only [step, bb17, errPtr]
        simp only [run_bind, hr, mem_ne_null, Bits.run_branch, ↓reduceIte, run_pure])
    have second : Goes E 1 (.bb19 (errPtr (some (b, o))) (.mem hb 0)) m
        (.bb20 (.mem hb 0)) m1 := Goes.one (by
        have hr : (store (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
            (.mem b (o : Int)) 4).run m = .ok ((), m1) := by
          simpa only [m1, errPtr] using run_setErr er (BitVec.ofInt 32 (-1))
        simp only [step, bb19, errPtr, run_bind, hr, run_pure])
    simpa only [m1] using (first.trans (second.trans tail))

/-- Write a parameter error to a non-null handle after checking the output pointers. -/
theorem param_tail (E : Env) (m : Mem) (hb : Nat) (r : Reg m hb 0 5104) :
    Goes E 2 (.bb32 (.mem hb 0)) m .bb51
      (putBytes m hb 5096 (encode 32 (BitVec.ofInt 32 (-2)))) := by
  have usable : Usable m (.mem hb 0) := by
    obtain ⟨obj, ho, hl, _, _⟩ := r
    exact usable_mem ho hl
  refine (Goes.one (l' := .bb34 (.mem hb 0)) (m' := m) ?_).trans (Goes.one ?_)
  · simp only [step, bb32, run_bind, run_ptrNe usable (usable_null m),
      show (Ptr.mem hb 0 != Ptr.null) = true by simp, Bits.run_branch, ↓reduceIte,
      run_pure]
  · have gep := run_gep1 (z := 0) r 5096 (by omega) (by omega) (by omega) (by omega)
    have st := run_store32 (z := 5096) (k := 5096) (a := 8) r
      (v := BitVec.ofInt 32 (-2)) rfl (by omega) (by omega) (by decide)
    simp only [step, bb34, run_bind, gep, zero_add, st, run_pure]

/-- The third return (`bzlib.c:1235-1236`) writes `BZ_PARAM_ERROR` to both error slots. -/
theorem param_return (E : Env) (m : Mem) (hb : Nat) (e : Option (Nat × Nat))
    (n : Nat) (er : ErrOk e n m) (r : Reg m hb 0 5104) :
    Goes E 4 (.bb29 (errPtr e) (.mem hb 0)) m .bb51
      (putBytes (setErr m e (BitVec.ofInt 32 (-2))) hb 5096
        (encode 32 (BitVec.ofInt 32 (-2)))) := by
  let m1 := setErr m e (BitVec.ofInt 32 (-2))
  have r1 : Reg m1 hb 0 5104 := (setErr_frame m e (BitVec.ofInt 32 (-2))).reg r
  have tail := param_tail E m1 hb r1
  rcases e with _ | ⟨b, o⟩
  · have first : Goes E 1 (.bb29 .null (.mem hb 0)) m (.bb32 (.mem hb 0)) m :=
      Goes.one (by
        simp only [step, bb29, run_bind, run_ptrNe (usable_null m) (usable_null m),
          bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])
    simpa only [m1, setErr, errPtr] using (first.trans tail).mono (by omega : 1 + 2 ≤ 4)
  · have first : Goes E 1 (.bb29 (errPtr (some (b, o))) (.mem hb 0)) m
        (.bb31 (errPtr (some (b, o))) (.mem hb 0)) m := Goes.one (by
        have hr : (ptrNe E (.mem b (o : Int)) .null).run m =
            .ok (Bits.ofBool ((Ptr.mem b (o : Int)) != .null), m) :=
          run_ptrNe er.usable (usable_null m)
        simp only [step, bb29, errPtr]
        simp only [run_bind, hr, mem_ne_null, Bits.run_branch, ↓reduceIte, run_pure])
    have second : Goes E 1 (.bb31 (errPtr (some (b, o))) (.mem hb 0)) m
        (.bb32 (.mem hb 0)) m1 := Goes.one (by
        have hr : (store (Bits.ofBitVec (BitVec.ofInt 32 (-2)))
            (.mem b (o : Int)) 4).run m = .ok ((), m1) := by
          simpa only [m1, errPtr] using run_setErr er (BitVec.ofInt 32 (-2))
        simp only [step, bb31, errPtr, run_bind, hr, run_pure])
    simpa only [m1] using (first.trans (second.trans tail))

/-- `BZ_SETERR(BZ_OK)` on the success path, before storing the unused input. -/
theorem success_code_tail (E : Env) (m : Mem) (hb : Nat) (unused nUnused : Ptr)
    (r : Reg m hb 0 5104) :
    Goes E 2 (.bb40 unused nUnused (.mem hb 0)) m
      (.bb44 unused nUnused (.mem hb 0))
      (putBytes m hb 5096 (encode 32 (0 : BitVec 32))) := by
  have usable : Usable m (.mem hb 0) := by
    obtain ⟨obj, ho, hl, _, _⟩ := r
    exact usable_mem ho hl
  refine (Goes.one (l' := .bb42 unused nUnused (.mem hb 0)) (m' := m) ?_).trans
    (Goes.one ?_)
  · simp only [step, bb40, run_bind, run_ptrNe usable (usable_null m),
      show (Ptr.mem hb 0 != Ptr.null) = true by simp, Bits.run_branch, ↓reduceIte,
      run_pure]
  · have gep := run_gep1 (z := 0) r 5096 (by omega) (by omega) (by omega) (by omega)
    have st := run_store32 (z := 5096) (k := 5096) (a := 8) r
      (v := (0 : BitVec 32)) rfl (by omega) (by omega) (by decide)
    simp only [step, bb42, run_bind, gep, zero_add, st, run_pure]

/-- `BZ_SETERR(BZ_OK)` updates the optional caller error and the handle. -/
theorem success_code (E : Env) (m : Mem) (hb : Nat) (e : Option (Nat × Nat))
    (n : Nat) (unused nUnused : Ptr) (er : ErrOk e n m) (r : Reg m hb 0 5104) :
    Goes E 4 (.bb37 (errPtr e) unused nUnused (.mem hb 0)) m
      (.bb44 unused nUnused (.mem hb 0))
      (putBytes (setErr m e (0 : BitVec 32)) hb 5096 (encode 32 (0 : BitVec 32))) := by
  let m1 := setErr m e (0 : BitVec 32)
  have r1 : Reg m1 hb 0 5104 := (setErr_frame m e (0 : BitVec 32)).reg r
  have tail := success_code_tail E m1 hb unused nUnused r1
  rcases e with _ | ⟨b, o⟩
  · have first : Goes E 1 (.bb37 .null unused nUnused (.mem hb 0)) m
        (.bb40 unused nUnused (.mem hb 0)) m := Goes.one (by
        simp only [step, bb37, run_bind, run_ptrNe (usable_null m) (usable_null m),
          bne_self_eq_false, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure])
    simpa only [m1, setErr, errPtr] using (first.trans tail).mono (by omega : 1 + 2 ≤ 4)
  · have first : Goes E 1 (.bb37 (errPtr (some (b, o))) unused nUnused (.mem hb 0)) m
        (.bb39 (errPtr (some (b, o))) unused nUnused (.mem hb 0)) m := Goes.one (by
        have hr : (ptrNe E (.mem b (o : Int)) .null).run m =
            .ok (Bits.ofBool ((Ptr.mem b (o : Int)) != .null), m) :=
          run_ptrNe er.usable (usable_null m)
        simp only [step, bb37, errPtr]
        simp only [run_bind, hr, mem_ne_null, Bits.run_branch, ↓reduceIte, run_pure])
    have second : Goes E 1 (.bb39 (errPtr (some (b, o))) unused nUnused (.mem hb 0)) m
        (.bb40 unused nUnused (.mem hb 0)) m1 := Goes.one (by
        have hr : (store (Bits.ofBitVec (0 : BitVec 32))
            (.mem b (o : Int)) 4).run m = .ok ((), m1) := by
          simpa only [m1, errPtr] using run_setErr er (0 : BitVec 32)
        simp only [step, bb39, errPtr, run_bind, hr, run_pure])
    simpa only [m1] using (first.trans (second.trans tail))

/-- The success path copies `avail_in` and `next_in` to the two caller slots. The count slot
does not overlap the handle's `next_in`: the C reads `next_in` after storing the count. -/
theorem success_outputs (E : Env) (m : Mem) (hb nb no ub uo : Nat) (v : BitVec 32)
    (p : Ptr) (rh : Reg m hb 0 5104) (rn : Reg m nb no 4) (ru : Reg m ub uo 8)
    (count : At m hb 5024 (encode 32 v)) (next : At m hb 5016 (encodePtr p))
    (apart : Disj nb no 4 hb 5016 8) (alignN : no % 4 = 0) (alignU : uo % 8 = 0) :
    Goes E 1 (.bb44 (.mem ub (uo : Int)) (.mem nb (no : Int)) (.mem hb 0)) m .bb51
      (putBytes (putBytes m nb no (encode 32 v)) ub uo (encodePtr p)) := by
  let m1 := putBytes m nb no (encode 32 v)
  have f : Bzip2.Bridge.Fn.BZ2_decompress.Frame (Bytes nb no 4) m m1 := by
    simpa only [m1, Bzip2.Bridge.Fn.BZ2_decompress.enc32_length] using
      frame_put m nb no (encode 32 v)
  have rh1 : Reg m1 hb 0 5104 := f.reg rh
  have ru1 : Reg m1 ub uo 8 := f.reg ru
  have next1 : At m1 hb 5016 (encodePtr p) := f.at_ next (by
    intro k hk hlt w
    rcases apart with ne | left | right
    · exact ne w.1.symm
    · exact (by have := w.2; omega)
    · exact (by have := w.2; simp only [Bzip2.Bridge.Fn.BZ2_decompress.encodePtr_length] at hlt; omega))
  refine Goes.one ?_
  have gh := run_gep1 (z := 0) rh 5016 (by omega) (by omega) (by omega) (by omega)
  have gi := run_gep1 (z := 5016) rh 8 (by omega) (by omega) (by omega) (by omega)
  have ld := run_load32 (z := 5024) (k := 5024) (a := 8) rh (v := v) rfl count
    (by decide)
  have st := run_store32 (z := (no : Int)) (k := no) (a := 4) rn (v := v) rfl
    (by omega) (by omega) alignN
  have gh1 := run_gep1 (z := 0) rh1 5016 (by omega) (by omega) (by omega) (by omega)
  have gi1 := Bzip2.Bridge.Fn.BZ2_decompress.run_gep0 (z := 5016) rh1
    (by omega) (by omega)
  have lp := run_loadPtr' (z := 5016) (k := 5016) rh1 rfl next1 (by decide)
  have sp := run_storePtr' (z := (uo : Int)) (k := uo) ru1 (p := p) rfl
    (by omega) (by omega) alignU
  simp only [step, bb44, run_bind, gh, gi, zero_add,
    show (5016 + 8 : Int) = 5024 by decide, ld, st, gh1, gi1, lp, sp,
    m1, run_pure]

/-- On the null-handle return, the exact C outcome agrees with every field of the Oracle's
reply (`bzlib.c:1231-1232`). -/
theorem null_handle_oracle (E : Env) (m : Mem) (e : Option (Nat × Nat)) (n : Nat)
    (h : ErrOk e n m) (unused nUnused : Ptr) (hs : StackRoom E m 0)
    (hasPtrs : Bool) (alloc : Bzip2.Oracle.Stream.Alloc) :
    let R := Bzip2.Oracle.Stdio.readGetUnused none hasPtrs alloc
    R.code = some .paramError ∧ R.value = none ∧ R.handle = none ∧ R.file = none ∧
      R.alloc = alloc ∧
      (∃ k ≤ 5, ∀ fuel,
        (lifted E (fuel + k) (errPtr e) .null unused nUnused).run m =
          .ok ((), setErr m e (BitVec.ofInt 32 (-2)))) := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact null_handle_refines E m e n h unused nUnused hs

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused
