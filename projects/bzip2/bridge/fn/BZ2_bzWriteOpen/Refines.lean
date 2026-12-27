import fn.BZ2_bzWriteOpen.Run

/-!
# `BZ2_bzWriteOpen` refines `Stdio.writeOpen`

`returns` puts the blocks of `Run.lean` together, with one theorem for each way out (`param_error`,
`io_error`, `no_handle`, `init_error`, `success`). Each branch gives `FullPost`, including its
exact memory. `BZ2_bzWriteOpen_refines` is the result for the lifted function, and `entry_spec`
gives `Spec`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib)
open Bzip2.Oracle.Stdio (Handle Writer Code File Reply writeOpen)
open Bzip2.Oracle.Stream (Alloc Status)
open BZ2_bzCompressInit (field fresh heapObj Outcome firstState NoCallbacks)
open BZ2_bzDecompressInit (Address Region write StreamPre)
open BZ2_compressBlock (Layout)

/-! ## The Oracle's answers -/

theorem badParams_iff (f : Ptr) (level v wf : BitVec 32) :
    badParams f level v wf = true ↔ f = .null ∨ level.toInt < 1 ∨ 9 < level.toInt ∨
      wf.toInt < 0 ∨ 250 < wf.toInt ∨ v.toInt < 0 ∨ 4 < v.toInt := by
  have h1 : (1 : BitVec 32).toInt = 1 := by decide
  have h9 : (9 : BitVec 32).toInt = 9 := by decide
  have h0 : (0 : BitVec 32).toInt = 0 := by decide
  have h250 : (250 : BitVec 32).toInt = 250 := by decide
  have h4 : (4 : BitVec 32).toInt = 4 := by decide
  simp only [badParams, BitVec.slt, h1, h9, h0, h250, h4, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, or_assoc]

theorem writeOpen_null (level v wf : Int) (a : Alloc) : writeOpen none level v wf a =
    { code := some .paramError, value := (), handle := none, file := none, alloc := a } := rfl

theorem writeOpen_param {f : Ptr} {level v wf : BitVec 32} (h : badParams f level v wf = true)
    (hf : f ≠ .null) (F : File) (a : Alloc) :
    writeOpen (some F) level.toInt v.toInt wf.toInt a =
      { code := some .paramError, value := (), handle := none, file := some F, alloc := a } := by
  have h' := ((badParams_iff f level v wf).mp h).resolve_left hf
  unfold writeOpen
  dsimp only
  rw [ite_pos (by simpa [or_assoc] using h')]
  rfl

theorem writeOpen_good {f : Ptr} {level v wf : BitVec 32} (h : badParams f level v wf = false)
    (F : File) (a : Alloc) : writeOpen (some F) level.toInt v.toInt wf.toInt a =
      if F.ferror then
        { code := some .ioError, value := (), handle := none, file := some F, alloc := a }
      else match a.take with
      | none => { code := some .memError, value := (), handle := none, file := some F,
                  alloc := a.afterFailure }
      | some a =>
        match Oracle.Stream.Compress.init level.toNat (factor wf).toNat a with
        | (_, some state, a) =>
          { code := some .ok, value := (),
            handle := some { file := F, strm := .compress { state } }, file := some F, alloc := a }
        | (status, none, a) =>
          { code := some (.stream status), value := (), handle := none, file := some F,
            alloc := a.give } := by
  have h' := (badParams_iff f level v wf).not.mp (by simp [h])
  simp only [not_or] at h'
  have el : level.toInt.toNat = level.toNat := by
    have := BitVec.toInt_eq_toNat_cond level
    split at this <;> omega
  have ew : (if (wf.toInt == 0) = true then 30 else wf.toInt).toNat = (factor wf).toNat := by
    have := BitVec.toInt_eq_toNat_cond wf
    unfold factor
    by_cases hw : wf = 0
    · subst hw; rfl
    · have hz : wf.toNat ≠ 0 := fun e => hw (BitVec.eq_of_toNat_eq e)
      rw [ite_neg hw, ite_neg (by simp only [beq_iff_eq]; split at this <;> omega)]
      split at this <;> omega
  unfold writeOpen
  dsimp only
  rw [ite_neg (by simpa [or_assoc] using h'.2), ew, el]
  split
  · rfl
  · cases a.take with
    | none => rfl
    | some a' =>
      dsimp only
      generalize Oracle.Stream.Compress.init level.toNat (factor wf).toNat a' = r
      obtain ⟨st, _ | s, a''⟩ := r <;> rfl

/-- The initializer's check of the parameters passes. -/
theorem init_params {f : Ptr} {level v wf : BitVec 32} (h : badParams f level v wf = false) :
    BZ2_bzCompressInit.badParams level (factor wf) = false := by
  unfold badParams at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, -⟩, -⟩ := h
  unfold BZ2_bzCompressInit.badParams factor
  split
  · simp only [h1, h2]; decide
  · simp only [h1, h2, h3, h4]; rfl

/-- One of the five allocations fails: `BZ_MEM_ERROR`, and as many allocations as before. -/
theorem writeOpen_fails {f : Ptr} {level v wf : BitVec 32} (h : badParams f level v wf = false)
    {F : File} (hF : F.ferror = false) {a : Alloc} {x : Nat} (hx : x < 5)
    (ha : Pending a (some x)) : ∃ a' : Alloc, a'.live = a.live ∧
      writeOpen (some F) level.toInt v.toInt wf.toInt a =
        { code := some .memError, value := (), handle := none, file := some F, alloc := a' } := by
  have hp := BZ2_bzCompressInit.level_range (init_params h)
  obtain ⟨live, failIn⟩ := a
  obtain rfl : failIn = some x := by
    rcases ha with ha | ⟨ha, -⟩
    · exact ha
    · cases ha
  rw [writeOpen_good h, hF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  · exact ⟨_, rfl, rfl⟩
  all_goals
    simp only [Alloc.take]
    rw [BZ2_bzCompressInit.init_accepted (by omega)]
    refine ⟨_, ?_, rfl⟩
    simp [Alloc.give, Alloc.afterFailure]

/-- None fails: the new handle, and five allocations. -/
theorem writeOpen_opens {f : Ptr} {level v wf : BitVec 32} (h : badParams f level v wf = false)
    {F : File} (hF : F.ferror = false) {a : Alloc} (ha : Pending a none) :
    ∃ a' : Alloc, a'.live = a.live + 5 ∧
      writeOpen (some F) level.toInt v.toInt wf.toInt a =
        { code := some .ok, value := (),
          handle := some
            { file := F, strm := .compress { state := firstState level (factor wf) } },
          file := some F, alloc := a' } := by
  have hp := BZ2_bzCompressInit.level_range (init_params h)
  obtain ⟨live, failIn⟩ := a
  rw [writeOpen_good h, hF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases ha with ha | ⟨-, k, ha⟩ <;> simp only at ha <;> subst ha
  all_goals
    simp only [Alloc.take]
    rw [BZ2_bzCompressInit.init_accepted (by omega)]
    exact ⟨_, rfl, rfl⟩

/-! ## From the memory `ferror` left -/

section

variable {E : Env} {Lb : Lib} {ok : Mem → Nat → Bool} {place : Mem → Nat → Option Nat}
  {m m₁ mf : Mem} {err : Option Address} {f : Ptr} {F : File} {t : Address}
  {level v wf : BitVec 32} {a : Alloc}

/-- The memory `m₁` after the call of `ferror`, from the caller's `m` (`bzlib.c:926-934`). -/
structure Checked (E : Env) (Lb : Lib) (m : Mem) (err : Option Address) (f : Ptr) (F : File)
    (t : Address) (m₁ : Mem) : Prop where
  ran : ∃ r : BitVec 32, (callExt E "ferror" [.ptr f]).run (setErr err 0 m) =
    .ok (.int 32 (Bits.ofBitVec r), m₁)
  signal : ∀ r : BitVec 32,
    (callExt E "ferror" [.ptr f]).run (setErr err 0 m) =
      .ok (.int 32 (Bits.ofBitVec r), m₁) → (r ≠ 0 ↔ F.ferror = true)
  holds : Lb.Holds .write f F m₁
  isOpen : F.closed = false
  others : Lb.Others f m m₁
  step : Lb.Step (errRegion err) m m₁
  int : ∀ a, err = some a → IntAt m₁ a
  apart : ∀ b i, errRegion err b i → ¬ Lb.Own m₁ b i
  ne : ∀ a, err = some a → a.block ≠ t.block
  table : ∃ ot, add_pair_to_block.Table E.glob m₁ m₁.size t.block t.offset ot
  room : StackRoom E m₁ 0

/-- What is left to show for an outcome after `ferror`: the code, and what the pointer owns. -/
theorem Checked.post (hc : Callees E Lb) (C : Checked E Lb m err f F t m₁) {own : List Nat}
    (h : Changed err own m₁ mf) {live : Nat} {r : Reply Unit} {p : Ptr} {c : Code}
    (hcode : r.code = some c)
    (hf : ∀ a, err = some a → field mf a 0 4 = some (encode 32 (BitVec.ofInt 32 c.value)))
    (hfile : ∀ G, r.file = some G → G = F)
    (hown : Result E Lb f v m mf p own r.handle) (hl : r.alloc.live = live + own.length) :
    Post E Lb err f v live m r p mf := by
  obtain ⟨step, -, holds⟩ := h.lib hc.toFramed (hc.holds_ready C.holds) C.apart
  exact {
    code := fun a ha => ⟨c, hcode, hf a ha⟩
    result := ⟨own, hown, hl, fun b o _ ho hlive => by
      by_cases hb : b < m₁.size
      · obtain ⟨r, hr⟩ := C.ran
        exact .inr ⟨.int 32 (Bits.ofBitVec r), m₁, hr, hb⟩
      · exact .inl ((h.grows.new b o (by omega) ho).2 hlive)⟩
    file := fun G hG => by rw [hfile G hG]; exact holds _ _ _ C.holds
    others := fun d g G hg hG => holds _ _ _ (C.others d g G hg hG)
    step := (C.step.trans step).mono fun _ _ hw => hw.elim id id }

/-- An error return after `ferror`: nothing is owned. -/
theorem Checked.error (hc : Callees E Lb) (C : Checked E Lb m err f F t m₁)
    (h : Changed err [] m₁ mf) (c : Code) (a' : Alloc) {live : Nat} (hl : a'.live = live) :
    Post E Lb err f v live m
      { code := some c, value := (), handle := none, file := some F, alloc := a' } .null
      (setErr err (BitVec.ofInt 32 c.value) mf) := by
  refine C.post hc (h.setErr _ C.int) rfl (fun a ha => ?_) (fun G hG => by cases hG; rfl)
    ⟨rfl, rfl⟩ (by simpa using hl)
  subst ha
  exact setErr_field ((C.int a rfl).kept h.kept) _

/-- **`BZ_IO_ERROR`** (`bzlib.c:934-935`). -/
theorem io_error (hc : Callees E Lb) (C : Checked E Lb m err f F t m₁)
    (hb : badParams f level v wf = false) (hF : F.ferror = true) (a : Alloc) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 4 (.bb36 (errPtr err)) m₁ (p, m') := by
  refine ⟨.null, _, ?_, Ends.seterr (l' := .bb39) (v := BitVec.ofInt 32 (-6)) rfl rfl C.int
    (.jump run_bb39 (ends_exit E _ _))⟩
  rw [writeOpen_good hb, hF]
  refine ⟨C.error hc (.refl err m₁) .ioError a rfl, ?_⟩
  obtain ⟨r, run⟩ := C.ran
  have hr : r ≠ 0 := (C.signal r run).mpr hF
  simp only [ExactMemory, hb, Bool.false_eq_true, ↓reduceIte]
  refine ⟨r, m₁, run, ?_⟩
  rw [ite_neg hr]

/-- **`malloc` fails for the `bzFile`** (`bzlib.c:938-939`). -/
theorem no_handle (hc : Callees E Lb) (hh : Heap E ok place)
    (C : Checked E Lb m err f F t m₁) (hb : badParams f level v wf = false)
    (hF : F.ferror = false) (hk : ok m₁ 5104 = false)
    (ha : Pending a (firstFailure ok place err f level m₁)) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 5 (.bb44 (errPtr err) f level v wf) m₁ (p, m') := by
  have hm := hh.malloc 5104 m₁
  rw [ite_neg (by simpa using hk)] at hm
  refine ⟨.null, _, ?_, Ends.jump (run_bb44 _ (usable_null _) hm) (Ends.seterr (l' := .bb51 .null)
    (v := BitVec.ofInt 32 (-3)) rfl rfl C.int (.jump run_bb51 (ends_exit E _ _)))⟩
  have hx : firstFailure ok place err f level m₁ = some 0 := by simp [firstFailure, hk]
  rw [hx] at ha
  obtain ⟨a', hl, e⟩ := writeOpen_fails hb hF (by omega) ha
  rw [e]
  refine ⟨C.error hc (.refl err m₁) .memError a' hl, ?_⟩
  obtain ⟨r, run⟩ := C.ran
  have hr : r = 0 := by
    by_contra hz
    exact absurd ((C.signal r run).mp hz) (by simp [hF])
  simp only [ExactMemory, hb, Bool.false_eq_true, ↓reduceIte]
  exact ⟨r, m₁, run, by simp [hr, hk]⟩

/-! ### With the `bzFile` allocated -/

/-- The memory at the call of the initializer. -/
theorem atInit_facts (C : Checked E Lb m err f F t m₁) :
    Region (setErr err 0 (m₁.push (heapObj 5104 (place m₁ 5104)))) ⟨m₁.size, 0⟩ 5104 ∧
      HeapBlock (atInit place err f m₁) m₁.size ∧
      Changed err [m₁.size] m₁ (atInit place err f m₁) ∧
      (∀ b, b ≠ m₁.size → (∀ a, err = some a → b ≠ a.block) →
        (atInit place err f m₁)[b]? = m₁[b]?) := by
  set x := heapObj 5104 (place m₁ 5104) with hx
  have hn : ∀ a, err = some a → a.block ≠ m₁.size := fun a ha => by
    obtain ⟨-, y, hy, -⟩ := C.int a ha
    have := Stdio.lt_size hy
    omega
  have hpush : Changed err [m₁.size] m₁ (m₁.push x) :=
    (Changed.refl err m₁).step ((Grows.refl m₁).push 5104 _) fun b hb => by
      rw [Array.getElem?_push, ite_neg (by omega)]
  have hset := hpush.setErr 0 C.int
  have hget : (setErr err 0 (m₁.push x))[m₁.size]? = some x := by
    cases err with
    | none => simp [setErr]
    | some a =>
      change (write _ a 0 _)[m₁.size]? = _
      rw [BZ2_bzCompressInit.get?_write_ne (hn a rfl)]
      simp
  have hr : Region (setErr err 0 (m₁.push x)) ⟨m₁.size, 0⟩ 5104 :=
    ⟨rfl, x, hget, rfl, rfl, by simp [hx, heapObj]⟩
  have hfn (mm : Mem) (b : Nat) (hb : b ≠ m₁.size) : (filled m₁.size f mm)[b]? = mm[b]? := by
    unfold filled
    dsimp only
    simp only [BZ2_bzCompressInit.get?_write_ne (a := ⟨m₁.size, 0⟩) (Ne.symm hb)]
  refine ⟨hr, ?_, ?_, fun b hb hbe => ?_⟩
  · unfold atInit filled
    dsimp only
    repeat apply heapBlock_write
    exact ⟨x, hget, rfl, rfl⟩
  · refine hset.step ?_ fun b hb => hfn _ b (by omega)
    unfold atInit filled
    dsimp only
    repeat apply Grows.write
    exact hset.grows
  · unfold atInit
    rw [hfn _ b hb]
    have hp : (m₁.push x)[b]? = m₁[b]? := by rw [Array.getElem?_push, ite_neg hb]
    cases err with
    | none => exact hp
    | some a => exact (BZ2_bzCompressInit.get?_write_ne (Ne.symm (hbe a rfl)) _ _).trans hp

/-- `*bzerror` is still the `BZ_OK` stored at `bzlib.c:941`. -/
theorem atInit_err (C : Checked E Lb m err f F t m₁) (a : Address) (ha : err = some a) :
    field (atInit place err f m₁) a 0 4 = some (encode 32 (BitVec.ofInt 32 Code.ok.value)) := by
  subst ha
  obtain ⟨h4, y, hy, h'⟩ := C.int a rfl
  have hya := Stdio.lt_size hy
  have hs := setErr_field (m := m₁.push (heapObj 5104 (place m₁ 5104))) (a := a)
    ⟨h4, y, by rw [Array.getElem?_push, ite_neg (by omega), hy], h'⟩ 0
  unfold atInit
  generalize setErr (some a) 0 (m₁.push (heapObj 5104 (place m₁ 5104))) = mm at hs ⊢
  have e : (filled m₁.size f mm)[a.block]? = mm[a.block]? := by
    unfold filled
    dsimp only
    simp only [BZ2_bzCompressInit.get?_write_ne (a := ⟨m₁.size, 0⟩) (b := a.block)
      (by simp only; omega)]
  unfold field at hs ⊢
  rw [e]
  exact hs

/-- From `malloc`'s success to the call of the initializer (`bzlib.c:937-952`). -/
theorem Ends.toInit (hh : Heap E ok place) (C : Checked E Lb m err f F t m₁)
    (hk : ok m₁ 5104 = true) {c : BitVec 32} {m' : Mem} {out : Ptr × Mem} {n : Nat}
    (hcall : (E.call "BZ2_bzCompressInit"
      (BZ2_bzCompressInit.callArgs (strmAt m₁.size).ptr level v (factor wf))).run
        (atInit place err f m₁) = .ok (.int 32 (Bits.ofBitVec c), m'))
    (h : Ends E n (if c = 0 then .bb89 (.mem m₁.size 0) else .bb80 (errPtr err) (.mem m₁.size 0) c)
      m' out) : Ends E (n + 6) (.bb44 (errPtr err) f level v wf) m₁ out := by
  have hm := hh.malloc 5104 m₁
  rw [ite_pos (show ok m₁ (5104 : BitVec 64).toNat = true from hk)] at hm
  obtain ⟨hr, -⟩ := atInit_facts (place := place) C
  have hint : ∀ a, err = some a → IntAt (m₁.push (heapObj 5104 (place m₁ 5104))) a := by
    intro a ha
    obtain ⟨h4, y, hy, h'⟩ := C.int a ha
    exact ⟨h4, y, by rw [Array.getElem?_push, ite_neg (by have := Stdio.lt_size hy; omega), hy], h'⟩
  refine Ends.jump (run_bb44 _ (usable_mem (obj := heapObj 5104 (place m₁ 5104))
    (by simp [heapObj]) rfl) hm) ?_
  exact Ends.seterr (v := 0) rfl rfl hint
    (.jump (run_bb59 hr _) (.jump (run_bb61 hr _) (.jump (run_bb63 hr _ hcall) h)))

/-- What the initializer's `Spec` asks, at this call. -/
theorem init_premises (hh : Heap E ok place)
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree"))
    (C : Checked E Lb m err f F t m₁) (hb : badParams f level v wf = false) :
    StackRoom E (atInit place err f m₁) 0 ∧
      StreamPre (atInit place err f m₁) (strmAt m₁.size) noCallbacks ∧
      (attempts ok place err f level m₁).Calls E noCallbacks level (atInit place err f m₁)
        (strmAt m₁.size) ⟨[], none⟩ ∧
      ∀ d, (attempts ok place err f level m₁).state.target = some d →
        (attempts ok place err f level m₁).Frees E noCallbacks (strmAt m₁.size) d := by
  obtain ⟨hr, -, hch, -⟩ := atInit_facts (place := place) C
  have room := C.room.of_same hch.same
  have stream := filled_stream (f := f) hr
  exact ⟨room, stream, BZ2_bzCompressInit.default_premises (wf := factor wf) (hh.init hd)
    noCallbacks_none (init_params hb) room stream fun q hq => absurd hq List.not_mem_nil⟩

/-- Which allocation failed first, when the `bzFile`'s did not. -/
theorem firstFailure_init (hk : ok m₁ 5104 = true) :
    let o := attempts ok place err f level m₁
    (o.state.target.isSome = true ∧ o.complete = true →
      firstFailure ok place err f level m₁ = none) ∧
    (¬ (o.state.target.isSome = true ∧ o.complete = true) →
      ∃ x < 5, firstFailure ok place err f level m₁ = some x) := by
  intro o
  have e : firstFailure ok place err f level m₁ = if o.state.target = none then some 1
      else if o.arr1.target = none then some 2
      else if o.arr2.target = none then some 3
      else if o.ftab.target = none then some 4 else none := by
    simp [firstFailure, hk, o]
  rw [e]
  unfold Outcome.complete
  cases o.state.target <;> cases o.arr1.target <;> cases o.arr2.target <;>
    cases o.ftab.target <;> simp

/-- **The initializer fails** (`bzlib.c:953-954`): the code is stored, and `bzf` is freed. -/
theorem init_error (hc : Callees E Lb) (hh : Heap E ok place)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree"))
    (C : Checked E Lb m err f F t m₁) (hb : badParams f level v wf = false)
    (hF : F.ferror = false) (hk : ok m₁ 5104 = true)
    (hfail : ¬ ((attempts ok place err f level m₁).state.target.isSome = true ∧
      (attempts ok place err f level m₁).complete = true))
    (ha : Pending a (firstFailure ok place err f level m₁)) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 12 (.bb44 (errPtr err) f level v wf) m₁ (p, m') := by
  obtain ⟨room, stream, calls, frees⟩ :=
    init_premises (v := v) (wf := wf) (level := level) hh hd C hb
  obtain ⟨hr, hblock, hch, -⟩ := atInit_facts (place := place) C
  obtain ⟨x, hx, hxe⟩ := (firstFailure_init (err := err) (f := f) (level := level)
    (place := place) hk).2 hfail
  rw [hxe] at ha
  obtain ⟨a', hl, e⟩ := writeOpen_fails hb hF hx ha
  have hrun := hi.2 _ (strmAt m₁.size) level v (factor wf) noCallbacks _ _ room (init_params hb)
    stream calls (fun d e _ => frees d e)
  rw [BZ2_bzCompressInit.answer_fail hfail] at hrun
  obtain ⟨hrun, -⟩ := hrun
  -- the memory after the call
  have hinst : Grows m₁.size (noCallbacks.installed (atInit place err f m₁) (strmAt m₁.size))
      [m₁.size] := by
    unfold BZ2_bzDecompressInit.Callbacks.installed BZ2_bzDecompressInit.Callbacks.withAlloc
    simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
    exact (hch.grows.write _ _ _).write _ _ _
  obtain ⟨g2, old2⟩ := freed_state (ok := ok) (place := place) (level := level)
    (s := strmAt m₁.size) hinst v
  change Grows m₁.size ((attempts ok place err f level m₁).memory (strmAt m₁.size) v none) _ at g2
  change ∀ b < _, ((attempts ok place err f level m₁).memory (strmAt m₁.size) v none)[b]? = _
    at old2
  rw [BZ2_bzCompressInit.size_installed] at old2
  generalize hm2 : (attempts ok place err f level m₁).memory (strmAt m₁.size) v none = m2 at *
  have hlt : m₁.size < (atInit place err f m₁).size := by
    obtain ⟨o, ho, -⟩ := hblock; exact Stdio.lt_size ho
  have C2 : Changed err [m₁.size] m₁ m2 := hch.step g2 fun b hb' => by
    rw [old2 b (by omega), installed_ne (by simp only [strmAt]; omega)]
  have hr2 : Region m2 ⟨m₁.size, 0⟩ 5104 := by
    refine ⟨rfl, ?_⟩
    simp only [old2 _ hlt]
    exact (region_installed (region_filled hr)).2
  have hb2 : HeapBlock m2 m₁.size := by
    unfold HeapBlock
    rw [old2 _ hlt]
    unfold BZ2_bzDecompressInit.Callbacks.installed BZ2_bzDecompressInit.Callbacks.withAlloc
    simp only [noCallbacks, Option.isNone_none, ↓reduceIte]
    exact heapBlock_write (heapBlock_write hblock _ _ _) _ _ _
  -- `BZ_SETERR(ret)` and the free
  have C3 := C2.setErr (BitVec.ofInt 32 (-3)) C.int
  have hint2 : ∀ a, err = some a → IntAt m2 a := fun a ha => (C.int a ha).kept C2.kept
  have hr3 : Region (setErr err (BitVec.ofInt 32 (-3)) m2) ⟨m₁.size, 0⟩ 5104 := by
    cases err with
    | none => exact hr2
    | some a => exact hr2.after_write _ _ _
  have hb3 : HeapBlock (write (setErr err (BitVec.ofInt 32 (-3)) m2) ⟨m₁.size, 0⟩ 5096
      (encode 32 (BitVec.ofInt 32 (-3)))) m₁.size := by
    apply heapBlock_write
    cases err with
    | none => exact hb2
    | some a => exact heapBlock_write hb2 _ _ _
  obtain ⟨o, ho, hok, hol⟩ := hb3
  have hfree := hh.free _ _ o ho hok hol
  rw [← kill_eq ho] at hfree
  have keep (b : Nat) (hbn : b ≠ m₁.size) : (BZ2_bzCompressInit.kill ⟨m₁.size, 0⟩
      (write (setErr err (BitVec.ofInt 32 (-3)) m2) ⟨m₁.size, 0⟩ 5096
        (encode 32 (BitVec.ofInt 32 (-3)))))[b]? =
      (setErr err (BitVec.ofInt 32 (-3)) m2)[b]? := by
    rw [BZ2_bzCompressInit.kill_ne (Ne.symm hbn),
      BZ2_bzCompressInit.get?_write_ne (a := ⟨m₁.size, 0⟩) (Ne.symm hbn)]
  have C4 := C3.step (own' := [])
    ((C3.grows.write ⟨m₁.size, 0⟩ 5096 (encode 32 (BitVec.ofInt 32 (-3)))).kill
      (p := ⟨m₁.size, 0⟩) fun b hb => .inl (by simpa using hb)) fun b hb' => keep b (by omega)
  refine ⟨.null, BZ2_bzCompressInit.kill ⟨m₁.size, 0⟩
    (write (setErr err (BitVec.ofInt 32 (-3)) m2) ⟨m₁.size, 0⟩ 5096
      (encode 32 (BitVec.ofInt 32 (-3)))), ?_, Ends.toInit (n := 6) hh C hk hrun ?_⟩
  · rw [e]
    refine ⟨?_, ?_⟩
    · refine C.post hc C4 (c := .memError) rfl (fun a ha => ?_)
        (fun G hG => by cases hG; rfl) ⟨rfl, rfl⟩ (by simpa using hl)
      subst ha
      have := setErr_field (hint2 a rfl) (BitVec.ofInt 32 (-3))
      unfold field at this ⊢
      rw [keep _ (by
        obtain ⟨-, y, hy, -⟩ := C.int a rfl
        have := Stdio.lt_size hy
        omega)]
      exact this
    · obtain ⟨r, run⟩ := C.ran
      have hz : r = 0 := by
        by_contra hne
        exact absurd ((C.signal r run).mp hne) (by simp [hF])
      simp only [ExactMemory, hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨r, m₁, run, ?_⟩
      simp [hz, hk, hfail, hm2]
  · rw [ite_neg (by decide)]
    exact Ends.seterr (l' := .bb83 (.mem m₁.size 0) (BitVec.ofInt 32 (-3)))
      (v := BitVec.ofInt 32 (-3)) rfl rfl hint2
      (.jump (run_bb83 hr3 _) (.jump (run_bb85 hr3 _)
        (.jump (run_bb87 (usable_mem ho hol) hfree) (ends_exit E _ _))))

/-- **Success** (`bzlib.c:956-958`): the handle is in memory. -/
theorem success (hc : Callees E Lb) (hh : Heap E ok place)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree"))
    (C : Checked E Lb m err f F t m₁) (hb : badParams f level v wf = false)
    (hF : F.ferror = false) (hk : ok m₁ 5104 = true)
    (hall : (attempts ok place err f level m₁).state.target.isSome = true ∧
      (attempts ok place err f level m₁).complete = true)
    (ha : Pending a (firstFailure ok place err f level m₁)) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen (some F) level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 8 (.bb44 (errPtr err) f level v wf) m₁ (p, m') := by
  obtain ⟨room, stream, calls, frees⟩ :=
    init_premises (v := v) (wf := wf) (level := level) hh hd C hb
  obtain ⟨hr, hblock, hch, hold⟩ := atInit_facts (place := place) C
  rw [(firstFailure_init (err := err) (f := f) (level := level) (place := place) hk).1 hall] at ha
  obtain ⟨a', hl, e⟩ := writeOpen_opens hb hF ha
  have hrun := hi.2 _ (strmAt m₁.size) level v (factor wf) noCallbacks _ _ room (init_params hb)
    stream calls (fun d e _ => frees d e)
  rw [BZ2_bzCompressInit.answer_ok hall] at hrun
  obtain ⟨hrun, -⟩ := hrun
  have hlt : m₁.size < (atInit place err f m₁).size := by
    obtain ⟨o, ho, -⟩ := hblock; exact Stdio.lt_size ho
  have hrf : Region (atInit place err f m₁) ⟨m₁.size, 0⟩ 5104 := region_filled hr
  -- the CRC table
  obtain ⟨ot, ht⟩ := C.table
  have htlt := Stdio.lt_size ht.obj
  have htn : t.block ≠ m₁.size := Nat.ne_of_lt htlt
  have hte := (hold t.block htn fun a ha => (C.ne a ha).symm).trans ht.obj
  have ht' : add_pair_to_block.Table E.glob (atInit place err f m₁)
      (atInit place err f m₁).size t.block t.offset ot :=
    ⟨ht.glob_eq, hte, ht.live, Nat.ne_of_lt (Nat.lt_trans htlt hlt), ht.align, ht.size,
      ht.entries⟩
  obtain ⟨L, I⟩ := init_ok (hh.init hd) (init_params hb) room stream hrf hblock ht' htn hall v
  change InitOk E level v (factor wf) m₁.size t L (atInit place err f m₁)
    ((attempts ok place err f level m₁).memory (strmAt m₁.size) v _) at I
  generalize hm2 : (attempts ok place err f level m₁).memory (strmAt m₁.size) v
    (some (firstState level (factor wf))) = m2 at *
  have hLb : L.stream.block = m₁.size := by rw [I.stream]
  have oldm (b : Nat) (hbn : b ≠ m₁.size) : (opened m₁.size m2)[b]? = m2[b]? := by
    unfold opened
    rw [BZ2_bzCompressInit.get?_write_ne (a := ⟨m₁.size, 0⟩) (Ne.symm hbn),
      BZ2_bzCompressInit.get?_write_ne (a := ⟨m₁.size, 0⟩) (Ne.symm hbn)]
  -- what has changed since `ferror`
  have C2 : Changed err (blocks L) m₁ (opened m₁.size m2) := by
    refine hch.step ?_ fun b hb' => ?_
    · unfold opened
      apply Grows.write
      apply Grows.write
      refine (I.grows _ _ hch.grows).mono fun b hb => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hb | rfl
      · exact hb
      · simp [blocks, hLb]
    · rw [oldm b (by omega), I.old b (by omega) (by omega)]
  have ready := hc.holds_ready C.holds
  obtain ⟨-, own, holds⟩ := C2.lib hc.toFramed ready C.apart
  have new : ∀ b ∈ blocks L, m₁.size ≤ b := by
    intro b hb
    have fr := I.fresh
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fr
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  have apart : ∀ b ∈ objects L, ∀ i, ¬ Lb.Own (opened m₁.size m2) b i := by
    intro b hb i
    rw [own]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [I.table]
      exact hc.own_globals ready Globals.BZ2_crc32Table (by simp [Globals.all]) ht.glob_eq i
    · intro ho
      have := hc.own_lt ready ho
      have := new b hb
      omega
  have rep : WriteRep E Lb L f
      { file := F, strm := .compress { state := firstState level (factor wf) } }
      { state := firstState level (factor wf) } (opened m₁.size m2) :=
    opened_rep I (filled_fields hr) (holds _ _ _ C.holds) C.isOpen apart
  refine ⟨.mem m₁.size 0, opened m₁.size m2, ?_, Ends.toInit (n := 2) hh C hk hrun ?_⟩
  · rw [e]
    have hsz := C.step.size_le
    refine ⟨?_, ?_⟩
    · refine C.post hc C2 (c := .ok) rfl (fun a ha => ?_)
        (fun G hG => by cases hG; rfl)
        ⟨L, _, by rw [handlePtr, hLb], rfl, fun b hb => Nat.le_trans hsz (new b hb), rep,
          I.verbosity⟩
        (by simpa [blocks] using hl)
      obtain ⟨-, y, hy, -⟩ := C.int a ha
      have hya := Stdio.lt_size hy
      rw [← atInit_err (place := place) C a ha]
      unfold field
      rw [oldm _ (by omega), I.old _ (by omega) (by omega)]
    · obtain ⟨r, run⟩ := C.ran
      have hz : r = 0 := by
        by_contra hne
        exact absurd ((C.signal r run).mp hne) (by simp [hF])
      simp only [ExactMemory, hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨r, m₁, run, ?_⟩
      simp [hz, hk, hall, hm2]
  · rw [ite_pos (by decide)]
    exact .jump (run_bb89 I.region) (ends_exit E _ _)

/-! ## The whole call -/

/-- **A parameter error** (`bzlib.c:928-932`), with a null file or an open one. -/
theorem param_error (hc : Callees E Lb) {file : Option File} (pre : Pre E Lb m err f file t)
    (hb : badParams f level v wf = true) (a : Alloc) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen file level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 4 (.bb25 (errPtr err)) (setErr err 0 m) (p, m') := by
  have hint (a) (ha : err = some a) : IntAt m a := (pre.err a ha).1
  have h0 := (Changed.refl err m).setErr 0 hint
  have h1 := h0.setErr (BitVec.ofInt 32 (-2)) hint
  have hap : ∀ b i, errRegion err b i → ¬ Lb.Own m b i := by
    rintro b i ⟨a, ha, rfl, h1, h2⟩
    exact (pre.err a ha).2.1 i h1 h2
  obtain ⟨step, -, holds⟩ := h1.lib hc.toFramed pre.ready hap
  have code : ∀ a, err = some a →
      field (setErr err (BitVec.ofInt 32 (-2)) (setErr err 0 m)) a 0 4 =
        some (encode 32 (BitVec.ofInt 32 Code.paramError.value)) := by
    rintro a rfl
    exact setErr_field ((hint a rfl).kept h0.kept) _
  have new : ∀ b o, m.size ≤ b →
      (setErr err (BitVec.ofInt 32 (-2)) (setErr err 0 m))[b]? = some o → o.live = true →
      b ∈ ([] : List Nat) ∨ BeforeMalloc E err f m b :=
    fun b o hb ho hl => .inl ((h1.grows.new b o hb ho).2 hl)
  refine ⟨.null, _, ?_, Ends.seterr (l' := .bb28) (v := BitVec.ofInt 32 (-2)) rfl rfl
    (fun a ha => (hint a ha).kept h0.kept) (.jump run_bb28 (ends_exit E _ _))⟩
  cases file with
  | none =>
    rw [writeOpen_null]
    refine ⟨{
      code := fun a ha => ⟨_, rfl, code a ha⟩
      result := ⟨[], ⟨rfl, rfl⟩, rfl, new⟩
      file := fun F hF => by cases hF
      others := fun d g G _ hG => holds _ _ _ hG
      step }, ?_⟩
    simp [ExactMemory, hb]
  | some F =>
    obtain ⟨hold, hcl⟩ := pre.file
    rw [writeOpen_param hb (hc.holds_usable hold hcl).2]
    refine ⟨{
      code := fun a ha => ⟨_, rfl, code a ha⟩
      result := ⟨[], ⟨rfl, rfl⟩, rfl, new⟩
      file := fun G hG => by cases hG; exact holds _ _ _ hold
      others := fun d g G _ hG => holds _ _ _ hG
      step }, ?_⟩
    simp [ExactMemory, hb]

/-- The call of `ferror`: its answer, and `Checked`. -/
theorem checked (hc : Callees E Lb) (hs : StackRoom E m 0) (pre : Pre E Lb m err f (some F) t) :
    ∃ (r : BitVec 32) (m₁ : Mem),
      (callExt E "ferror" [.ptr f]).run (setErr err 0 m) = .ok (.int 32 (Bits.ofBitVec r), m₁) ∧
      (r ≠ 0 ↔ F.ferror = true) ∧ Checked E Lb m err f F t m₁ := by
  have hint (a) (ha : err = some a) : IntAt m a := (pre.err a ha).1
  have h0 := (Changed.refl err m).setErr 0 hint
  have hap : ∀ b i, errRegion err b i → ¬ Lb.Own m b i := by
    rintro b i ⟨a, ha, rfl, h1, h2⟩
    exact (pre.err a ha).2.1 i h1 h2
  obtain ⟨hold, hcl⟩ := pre.file
  obtain ⟨s0, own0, holds0⟩ := h0.lib hc.toFramed pre.ready hap
  obtain ⟨r, m₁, run, hr, hold1, s1, o1⟩ := hc.ferror _ f F _ (holds0 _ _ _ hold) hcl
  have int0 (a) (ha : err = some a) : IntAt (setErr err 0 m) a := (hint a ha).kept h0.kept
  have ltErr (a) (ha : err = some a) : a.block < (setErr err 0 m).size := by
    obtain ⟨-, x, hx, -⟩ := int0 a ha
    exact Stdio.lt_size hx
  have step := (s0.trans s1).mono (W' := errRegion err) fun _ _ hw => hw.elim id False.elim
  obtain ⟨ot, ht⟩ := pre.table
  have tn : ∀ i, ¬ Lb.Own (setErr err 0 m) t.block i := fun i => by
    rw [own0]
    exact hc.own_globals pre.ready Globals.BZ2_crc32Table (by simp [Globals.all]) ht.glob_eq i
  have t0 : (setErr err 0 m)[t.block]? = some ot := by
    cases err with
    | none => exact ht.obj
    | some a => exact (BZ2_bzCompressInit.get?_write_ne (pre.err a rfl).2.2 _ _).trans ht.obj
  have t1 : m₁[t.block]? = some ot := s1.object t0 tn fun _ h => h
  refine ⟨r, m₁, run, hr, {
    ran := ⟨r, run⟩
    signal := fun r' run' => by rw [run] at run'; cases run'; exact hr
    holds := hold1
    isOpen := hcl
    others := fun d g G hg hG => o1 d g G hg (holds0 _ _ _ hG)
    step
    int := fun a ha => step_intAt s1 (int0 a ha) (by
      rw [own0]; exact (pre.err a ha).2.1 _ (Nat.le_refl _) (by omega))
    apart := ?_
    ne := fun a ha => (pre.err a ha).2.2
    table := ⟨ot, { ht with obj := t1, ne := Nat.ne_of_lt (Stdio.lt_size t1) }⟩
    room := hs.of_same step.stack }⟩
  rintro b i ⟨a, ha, rfl, h1, h2⟩
  refine s1.apart (ltErr a ha) ?_
  rw [own0]
  exact (pre.err a ha).2.1 i h1 h2

/-- Every return, from the first block. -/
theorem returns (hc : Callees E Lb) (hh : Heap E ok place)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree"))
    (hs : StackRoom E m 0) {file : Option File} (pre : Pre E Lb m err f file t)
    (ha : ReachesMalloc f file level v wf →
      Pending a (mallocFailure E ok place err f level m)) :
    ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen file level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 17 (.bb (errPtr err) f level v wf) m (p, m') := by
  have hint (a) (ha : err = some a) : IntAt m a := (pre.err a ha).1
  have h0 := (Changed.refl err m).setErr 0 hint
  have hap : ∀ b i, errRegion err b i → ¬ Lb.Own m b i := by
    rintro b i ⟨a, ha, rfl, h1, h2⟩
    exact (pre.err a ha).2.1 i h1 h2
  obtain ⟨-, -, holds0⟩ := h0.lib hc.toFramed pre.ready hap
  have hu : Usable (setErr err 0 m) f := by
    have := pre.file
    cases file with
    | none => rw [show f = .null from this]; exact usable_null _
    | some F => exact (hc.holds_usable (holds0 _ _ _ this.1) this.2).1
  -- `BZ_SETERR(BZ_OK)` and the parameter checks
  suffices h : ∃ p m', FullPost E Lb ok place err f level v wf a.live m
      (writeOpen file level.toInt v.toInt wf.toInt a) p m' ∧
      Ends E 13 (if badParams f level v wf = true then .bb25 (errPtr err)
        else .bb33 (errPtr err) f level v wf) (setErr err 0 m) (p, m') by
    obtain ⟨p, m', post, e⟩ := h
    exact ⟨p, m', post, Ends.seterr (l' := .bb7 (errPtr err) f level v wf) (v := 0) rfl rfl hint
      (.jump (run_bb7 _ _ _ _ _) (.jump (run_bb11 _ hu) e))⟩
  by_cases hb : badParams f level v wf = true
  · rw [ite_pos hb]
    obtain ⟨p, m', post, e⟩ := param_error hc pre hb a
    exact ⟨p, m', post, e.mono (by omega)⟩
  rw [ite_neg hb]
  have hb : badParams f level v wf = false := by simpa using hb
  cases file with
  | none =>
    have : f = .null := pre.file
    simp [badParams, this] at hb
  | some F =>
    obtain ⟨r, m₁, run, hr, C⟩ := checked hc hs pre
    suffices h : ∃ p m', FullPost E Lb ok place err f level v wf a.live m
        (writeOpen (some F) level.toInt v.toInt wf.toInt a) p m' ∧
        Ends E 12 (if r = 0 then .bb44 (errPtr err) f level v wf else .bb36 (errPtr err)) m₁
          (p, m') by
      obtain ⟨p, m', post, e⟩ := h
      exact ⟨p, m', post, .jump (run_bb33 _ run) e⟩
    by_cases hz : r = 0
    · rw [ite_pos hz]
      have hF : F.ferror = false := by
        cases hF : F.ferror with
        | false => rfl
        | true => exact absurd hz (hr.mpr hF)
      have hx : mallocFailure E ok place err f level m = firstFailure ok place err f level m₁ := by
        unfold mallocFailure
        rw [run]
      have ha := ha ⟨hb, fun G hG => by cases hG; exact hF⟩
      rw [hx] at ha
      cases hk : ok m₁ 5104 with
      | false =>
        obtain ⟨p, m', post, e⟩ := no_handle hc hh C hb hF hk ha
        exact ⟨p, m', post, e.mono (by omega)⟩
      | true =>
        by_cases hall : (attempts ok place err f level m₁).state.target.isSome = true ∧
            (attempts ok place err f level m₁).complete = true
        · obtain ⟨p, m', post, e⟩ := success hc hh hi hd C hb hF hk hall ha
          exact ⟨p, m', post, e.mono (by omega)⟩
        · exact init_error hc hh hi hd C hb hF hk hall ha
    · rw [ite_neg hz]
      obtain ⟨p, m', post, e⟩ := io_error (v := v) (wf := wf) (level := level) hc C hb
        (hr.mp hz) a
      exact ⟨p, m', post, e.mono (by omega)⟩

end

/-- **`BZ2_bzWriteOpen` refines `Stdio.writeOpen`.** On every return, from a memory that meets
`Pre`, the lifted function ends, and the pointer, `*bzerror` and the complete memory it leaves
are what `FullPost` says of the Oracle's reply. On success the handle is in memory (`WriteRep`). -/
theorem BZ2_bzWriteOpen_refines (E : Env) (Lb : Lib) (ok : Mem → Nat → Bool)
    (place : Mem → Nat → Option Nat) (hc : Callees E Lb) (hh : Heap E ok place)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree"))
    (m : Mem) (err : Option Address) (f : Ptr) (file : Option File) (t : Address)
    (level v wf : BitVec 32) (a : Alloc) (hs : StackRoom E m 0) (pre : Pre E Lb m err f file t)
    (ha : ReachesMalloc f file level v wf →
      Pending a (mallocFailure E ok place err f level m)) :
    ∃ p m', (∀ fuel, (lifted E (fuel + 17) (errPtr err) f level v wf).run m = .ok (p, m')) ∧
      FullPost E Lb ok place err f level v wf a.live m
        (writeOpen file level.toInt v.toInt wf.toInt a) p m' := by
  obtain ⟨p, m', post, e⟩ := returns (level := level) (v := v) (wf := wf) hc hh hi hd hs pre ha
  exact ⟨p, m', fun fuel => by rw [Nat.add_comm]; exact e fuel, post⟩

/-- **`entry` meets `Spec`**, with at least 17 blocks of fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 17 ≤ fuel)
    (hi : Fn.BZ2_bzCompressInit.Spec E (E.call "BZ2_bzCompressInit"))
    (hd : Fn.default_bzfree.Spec E (E.call "default_bzfree")) : Spec E (entry E fuel) := by
  intro Lb ok place hc hh m err f file t level v wf a hs pre ha
  obtain ⟨p, m', run, post⟩ := BZ2_bzWriteOpen_refines E Lb ok place hc hh hi hd m err f file t
    level v wf a hs pre ha
  refine ⟨p, m', ?_, post⟩
  have e := run (fuel - 17)
  rw [show fuel - 17 + 17 = fuel by omega] at e
  simp only [callArgs, entry, run_bind, Val.run_asPtr, Val.run_asInt, e, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen
