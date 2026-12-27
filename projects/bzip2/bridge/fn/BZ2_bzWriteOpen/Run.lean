import fn.BZ2_bzWriteOpen.Lifted
import fn.BZ2_bzWriteOpen.Spec

/-!
# `BZ2_bzWriteOpen`: the blocks

Each lemma runs one lifted block, or a short chain, on the memories of `Spec.lean`. `Ends E n l m
out`: the run from block `l` returns `out` within `n` blocks, with any extra fuel, as in
`BZ2_bzCompressInit/Run.lean`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region write run_store_field)

/-! ## Composing blocks -/

/-- From `l` in `m`, `n` blocks or fewer return `out`. -/
def Ends (E : Env) (n : Nat) (l : Label) (m : Mem) (out : Ptr × Mem) : Prop :=
  ∀ k, (Step.run (step E) (n + k) l).run m = .ok out

variable {E : Env} {m m' : Mem} {out : Ptr × Mem} {err : Option Address}

theorem Ends.jump {n : Nat} {l l' : Label} (h : (step E l).run m = .ok (.jump l', m'))
    (t : Ends E n l' m' out) : Ends E (n + 1) l m out := by
  intro k
  rw [show n + 1 + k = n + k + 1 by omega, run_step_succ, h]
  exact t k

theorem Ends.mono {n n' : Nat} {l : Label} (t : Ends E n l m out) (h : n ≤ n') :
    Ends E n' l m out := by
  intro k
  rw [show n' + k = n + (n' - n + k) by omega]
  exact t _

theorem ends_exit (E : Env) (m : Mem) (p : Ptr) : Ends E 1 (.bb94 p) m (p, m) := by
  intro k
  rw [Nat.add_comm, run_step_succ]
  rfl

/-! ## `BZ_SETERR` -/

theorem errPtr_usable (h : ∀ a, err = some a → IntAt m a) : Usable m (errPtr err) := by
  cases err with
  | none => exact usable_null m
  | some a =>
    obtain ⟨-, x, hx, hl, -⟩ := h a rfl
    exact usable_mem hx hl

/-- The store to `*bzerror`. -/
theorem run_store_err {a : Address} (h : IntAt m a) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (errPtr (some a)) 4).run m = .ok ((), setErr (some a) v m) := by
  obtain ⟨h4, x, hx, hl, hw, hs⟩ := h
  -- `a` as a field of the 8-aligned region it lies in
  have hr : Region m ⟨a.block, a.offset - a.offset % 8⟩ (a.offset % 8 + 4) :=
    ⟨by simp only; omega, x, hx, hl, hw, by simp only; omega⟩
  have e := run_store_field hr (i := a.offset % 8) (align := 4) (bytes := encode 32 v)
    (by rw [bsW.encode32_length]) (by simp only; omega)
  have e1 : ((a.offset - a.offset % 8 : Nat) : Int) + ((a.offset % 8 : Nat) : Int) = a.offset := by
    omega
  have e2 : a.offset - a.offset % 8 + a.offset % 8 = a.offset + 0 := by omega
  simp only [e1, write, e2] at e
  unfold store
  rw [bytes_ofBitVec]
  exact e

/-- `if (bzerror != NULL) *bzerror = v`, as every place compiles it: a comparison, and a block
that stores. -/
theorem Ends.seterr {n : Nat} {l s l' : Label} {v : BitVec 32}
    (hl : step E l = do
      let i ← ptrNe E (errPtr err) Ptr.null
      if (← i.branch) then pure (.jump s) else pure (.jump l'))
    (hs : step E s = do
      store (Bits.ofBitVec v) (errPtr err) 4
      pure (.jump l'))
    (h : ∀ a, err = some a → IntAt m a) (t : Ends E n l' (setErr err v m) out) :
    Ends E (n + 2) l m out := by
  have hc := run_ptrNe (E := E) (errPtr_usable h) (usable_null m)
  cases err with
  | none =>
    have hb : (errPtr none != Ptr.null) = false := rfl
    refine (Ends.jump ?_ t).mono (by omega)
    rw [hl]
    simp only [run_bind, hc, Bits.run_branch, hb, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | some a =>
    have hb : (errPtr (some a) != Ptr.null) = true := rfl
    refine Ends.jump (l' := s) (m' := m) ?_ (Ends.jump ?_ t)
    · rw [hl]
      simp only [run_bind, hc, Bits.run_branch, hb, ↓reduceIte, run_pure]
    · rw [hs]
      simp only [run_bind, run_store_err (h a rfl), run_pure]

/-! ## The blocks between -/

theorem or_ofBool (a b : Bool) :
    Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

section

variable {f : Ptr} {level v wf : BitVec 32} {n : Nat}

/-- `bzf` is null: the second half of the first `BZ_SETERR` does nothing. -/
theorem run_bb7 (e f : Ptr) (l v w : Bits 32) :
    (step E (.bb7 e f l v w)).run m = .ok (.jump (.bb11 e f l v w), m) := by
  simp only [step, bb7, run_bind, run_ptrNe (usable_null m) (usable_null m), Bits.run_branch,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The parameter checks (`bzlib.c:928-932`). -/
theorem run_bb11 (e : Ptr) (hf : Usable m f) :
    (step E (.bb11 e f level v wf)).run m =
      .ok (.jump (if badParams f level v wf = true then .bb25 e else .bb33 e f level v wf), m) := by
  simp only [step, bb11, run_bind, run_ptrEq hf (usable_null m), bits_simp, or_ofBool,
    Bits.run_branch]
  unfold badParams
  split <;> rfl

theorem run_bb28 : (step E .bb28).run m = .ok (.jump (.bb94 .null), m) := by
  simp only [step, bb28, run_bind, run_ptrNe (usable_null m) (usable_null m), Bits.run_branch,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem run_bb39 : (step E .bb39).run m = .ok (.jump (.bb94 .null), m) := by
  simp only [step, bb39, run_bind, run_ptrNe (usable_null m) (usable_null m), Bits.run_branch,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]

theorem run_bb51 : (step E (.bb51 .null)).run m = .ok (.jump (.bb94 .null), m) := by
  simp only [step, bb51, run_bind, run_ptrNe (usable_null m) (usable_null m), Bits.run_branch,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `if (ferror(f))` (`bzlib.c:934`). -/
theorem run_bb33 (e : Ptr) {r : BitVec 32}
    (h : (callExt E "ferror" [.ptr f]).run m = .ok (.int 32 (Bits.ofBitVec r), m')) :
    (step E (.bb33 e f level v wf)).run m =
      .ok (.jump (if r = 0 then .bb44 e f level v wf else .bb36 e), m') := by
  simp only [step, bb33, run_bind, h, Val.run_asInt, bits_simp, Bits.run_branch]
  by_cases hr : r = 0
  · subst hr; rfl
  · have : (r != 0) = true := bne_iff_ne.mpr hr
    simp only [this, hr, ↓reduceIte, run_pure]

/-- `bzf = malloc(sizeof(bzFile))` (`bzlib.c:937-938`). -/
theorem run_bb44 (e : Ptr) {p : Ptr} (hp : Usable m' p)
    (h : (E.call "malloc" [.int 64 (Bits.ofBitVec (5104 : BitVec 64))]).run m = .ok (.ptr p, m')) :
    (step E (.bb44 e f level v wf)).run m =
      .ok (.jump (if p = .null then .bb48 e p else .bb56 e f level v wf p), m') := by
  have ha : ∀ a ∈ ([.int 64 (Bits.ofBitVec (5104 : BitVec 64))] : List Val), ArgOk m a := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    rfl
  simp only [step, bb44, run_bind, run_callExt ha, h, Val.run_asPtr,
    run_ptrEq hp (usable_null m'), Bits.run_branch]
  by_cases hn : p = .null
  · subst hn; rfl
  · have : (p == .null) = false := beq_eq_false_iff_ne.mpr hn
    simp only [this, hn, Bool.false_eq_true, ↓reduceIte, run_pure]

/-! ### Accesses to the new `bzFile` -/

theorem gep_handle (h : Region m ⟨n, 0⟩ 5104) {o i : Int} (h0 : 0 ≤ o) (hi : 0 ≤ i)
    (hs : o + i ≤ 5104) : (gep (.mem n o) [i]).run m = .ok (.mem n (o + i), m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := h
  simp only at hz
  have := run_gep (o := o) (ds := [i]) hx hl (by simp [inbounds]; omega)
  simpa using this

theorem gep_handle_nil (h : Region m ⟨n, 0⟩ 5104) :
    (gep (.mem n 0) []).run m = .ok (.mem n 0, m) := by
  obtain ⟨-, x, hx, hl, -, hz⟩ := h
  simpa using run_gep (o := 0) (ds := []) hx hl (by simp [inbounds])

theorem store_handle {w : Nat} (h : Region m ⟨n, 0⟩ 5104) {o : Int} {align : Nat} (c : BitVec w)
    (h0 : 0 ≤ o) (hs : o.toNat + w / 8 ≤ 5104) (ha : o.toNat % align = 0) :
    (store (Bits.ofBitVec c) (.mem n o) align).run m =
      .ok ((), write m ⟨n, 0⟩ o.toNat (encode w c)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at hs ha ⊢
  unfold store
  rw [bytes_ofBitVec]
  simpa using run_store_field h (i := j) (align := align) (bytes := encode w c)
    (by simpa [encode] using hs) (by simpa using ha)

theorem storePtr_handle (h : Region m ⟨n, 0⟩ 5104) {o : Int} (p : Ptr)
    (h0 : 0 ≤ o) (hs : o.toNat + 8 ≤ 5104) (ha : o.toNat % 8 = 0) :
    (storePtr p (.mem n o) 8).run m = .ok ((), write m ⟨n, 0⟩ o.toNat (encodePtr p)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simp only [Int.toNat_natCast] at hs ha ⊢
  unfold storePtr
  simpa using run_store_field h (i := j) (align := 8) (bytes := encodePtr p)
    (by simpa [encodePtr] using hs) (by simpa using ha)

theorem handle_ne (n : Nat) (o : Int) : (Ptr.mem n o != Ptr.null) = true := rfl

theorem run_bb59 (h : Region m ⟨n, 0⟩ 5104) (e : Ptr) :
    (step E (.bb59 e f level v wf (.mem n 0))).run m =
      .ok (.jump (.bb61 e f level v wf (.mem n 0)), m) := by
  simp only [step, bb59, run_bind,
    run_ptrNe (show Usable m (.mem n 0) from h.usable) (usable_null m), Bits.run_branch,
    handle_ne, ↓reduceIte, run_pure]

/-- The second half of `BZ_SETERR(BZ_OK)` (`bzlib.c:941`). -/
theorem run_bb61 (h : Region m ⟨n, 0⟩ 5104) (e : Ptr) :
    (step E (.bb61 e f level v wf (.mem n 0))).run m =
      .ok (.jump (.bb63 e f level v wf (.mem n 0)),
        write m ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))) := by
  simp only [step, bb61, run_bind, gep_handle h (o := 0) (i := 5096) (by decide) (by decide)
    (by decide), Int.zero_add, store_handle h (o := 5096) (align := 8) (0 : BitVec 32) (by decide)
    (by decide) (by decide), run_pure]
  rfl

/-- The work factor the initializer gets (`bzlib.c:950`). -/
def factor (wf : BitVec 32) : BitVec 32 := if wf = 0 then 30 else wf

/-- The fields (`bzlib.c:942-948`) and the call (`bzlib.c:950-952`). -/
theorem run_bb63 (h : Region m ⟨n, 0⟩ 5104) (e : Ptr) {c : BitVec 32}
    (hcall : (E.call "BZ2_bzCompressInit"
      (BZ2_bzCompressInit.callArgs (strmAt n).ptr level v (factor wf))).run (filled n f m) =
        .ok (.int 32 (Bits.ofBitVec c), m')) :
    (step E (.bb63 e f level v wf (.mem n 0))).run
        (write m ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))) =
      .ok (.jump (if c = 0 then .bb89 (.mem n 0) else .bb80 e (.mem n 0) c), m') := by
  have hsel : ∀ mm : Mem, (Bits.select (Bits.eq (Bits.ofBitVec wf) (Bits.ofBitVec (0 : BitVec 32)))
      (Bits.ofBitVec (30 : BitVec 32)) (Bits.ofBitVec wf)).run mm =
        .ok (Bits.ofBitVec (factor wf), mm) := by
    intro mm
    simp only [bits_simp, Bits.run_select, factor]
    by_cases hw : wf = 0
    · subst hw; rfl
    · have : (wf == 0) = false := beq_eq_false_iff_ne.mpr hw
      simp only [this, hw, Bool.false_eq_true, ↓reduceIte]
  have hptr : (strmAt n).ptr = .mem n 5016 := rfl
  unfold filled at hcall
  dsimp only at hcall
  rw [hptr] at hcall
  unfold BZ2_bzCompressInit.callArgs at hcall
  simp only [step, bb63]
  have h0 := h.after_write ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32))
  generalize write m ⟨n, 0⟩ 5096 (encode 32 (0 : BitVec 32)) = m0 at h0 hcall ⊢
  have h1 := h0.after_write ⟨n, 0⟩ 5100 (encode 8 (0 : BitVec 8))
  rw [run_bind, gep_handle h0 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, store_handle h0 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m0 ⟨n, 0⟩ 5100 (encode 8 (0 : BitVec 8)) = m1 at h1 hcall ⊢
  have h2 := h1.after_write ⟨n, 0⟩ 5008 (encode 32 (0 : BitVec 32))
  rw [run_bind, gep_handle h1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, store_handle h1 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m1 ⟨n, 0⟩ 5008 (encode 32 (0 : BitVec 32)) = m2 at h2 hcall ⊢
  have h3 := h2.after_write ⟨n, 0⟩ 0 (encodePtr f)
  rw [run_bind, gep_handle_nil h2]
  dsimp only
  rw [run_bind, storePtr_handle h2 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m2 ⟨n, 0⟩ 0 (encodePtr f) = m3 at h3 hcall ⊢
  have h4 := h3.after_write ⟨n, 0⟩ 5012 (encode 8 (1 : BitVec 8))
  rw [run_bind, gep_handle h3 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, store_handle h3 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m3 ⟨n, 0⟩ 5012 (encode 8 (1 : BitVec 8)) = m4 at h4 hcall ⊢
  have h5 := h4.after_write ⟨n, 0⟩ 5072 (encodePtr .null)
  rw [run_bind, gep_handle h4 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle h4 (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 56 = 5072 from rfl, run_bind,
    storePtr_handle h4 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m4 ⟨n, 0⟩ 5072 (encodePtr .null) = m5 at h5 hcall ⊢
  have h6 := h5.after_write ⟨n, 0⟩ 5080 (encodePtr .null)
  rw [run_bind, gep_handle h5 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle h5 (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 64 = 5080 from rfl, run_bind,
    storePtr_handle h5 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m5 ⟨n, 0⟩ 5080 (encodePtr .null) = m6 at h6 hcall ⊢
  have h7 := h6.after_write ⟨n, 0⟩ 5088 (encodePtr .null)
  rw [run_bind, gep_handle h6 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle h6 (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 72 = 5088 from rfl, run_bind,
    storePtr_handle h6 _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m6 ⟨n, 0⟩ 5088 (encodePtr .null) = m7 at h7 hcall ⊢
  rw [run_bind, hsel]
  dsimp only
  rw [run_bind, gep_handle h7 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, run_bind, hcall]
  dsimp only
  rw [Val.run_asInt]
  simp only [bits_simp, run_bind, Bits.run_branch]
  by_cases hc : c = 0
  · subst hc; rfl
  · have : (c != 0) = true := bne_iff_ne.mpr hc
    simp only [this, hc, ↓reduceIte, run_pure]

theorem run_bb83 (h : Region m ⟨n, 0⟩ 5104) (c : BitVec 32) :
    (step E (.bb83 (.mem n 0) c)).run m = .ok (.jump (.bb85 (.mem n 0) c), m) := by
  simp only [step, bb83, run_bind,
    run_ptrNe (show Usable m (.mem n 0) from h.usable) (usable_null m), Bits.run_branch,
    handle_ne, ↓reduceIte, run_pure]

theorem run_bb85 (h : Region m ⟨n, 0⟩ 5104) (c : BitVec 32) :
    (step E (.bb85 (.mem n 0) c)).run m =
      .ok (.jump (.bb87 (.mem n 0)), write m ⟨n, 0⟩ 5096 (encode 32 c)) := by
  simp only [step, bb85, run_bind, gep_handle h (o := 0) (i := 5096) (by decide) (by decide)
    (by decide), Int.zero_add, store_handle h (o := 5096) (align := 8) c (by decide)
    (by decide) (by decide), run_pure]
  rfl

/-- `free(bzf)` (`bzlib.c:954`). -/
theorem run_bb87 (hu : Usable m (.mem n 0))
    (h : (E.call "free" [.ptr (.mem n 0)]).run m = .ok (.void, m')) :
    (step E (.bb87 (.mem n 0))).run m = .ok (.jump (.bb94 .null), m') := by
  have ha : ∀ a ∈ ([.ptr (.mem n 0)] : List Val), ArgOk m a := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact hu
  simp only [step, bb87, run_bind, run_callExt ha, h, run_pure]

/-- The last stores (`bzlib.c:956-958`). -/
theorem run_bb89 (h : Region m ⟨n, 0⟩ 5104) :
    (step E (.bb89 (.mem n 0))).run m = .ok (.jump (.bb94 (.mem n 0)), opened n m) := by
  have h1 := h.after_write ⟨n, 0⟩ 5024 (encode 32 (0 : BitVec 32))
  unfold opened
  simp only [step, bb89]
  rw [run_bind, gep_handle h (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, gep_handle h (by decide) (by decide) (by decide)]
  dsimp only
  rw [show (5016 : Int) + 8 = 5024 from rfl, run_bind,
    store_handle h _ (by decide) (by decide) (by decide)]
  dsimp only [Int.toNat]
  generalize write m ⟨n, 0⟩ 5024 (encode 32 (0 : BitVec 32)) = m1 at h1 ⊢
  rw [run_bind, gep_handle h1 (by decide) (by decide) (by decide)]
  dsimp only
  rw [Int.zero_add, run_bind, store_handle h1 _ (by decide) (by decide) (by decide)]
  rfl

end

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
