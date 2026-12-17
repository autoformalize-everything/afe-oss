import BZ2_bzCompressEnd.Steps

/-!
# Termination and memory effects of `BZ2_bzCompressEnd` (`bzlib.c:468-484`)

The three rejected inputs need only the fields read before rejection. On success we
also allow null array fields, following the individual guards at `bzlib.c:476-478`.
After successful initialization all three arrays are present (`bzlib.c:177-187`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd

open LeanMLIR Bzip2LeanMLIR.CFG

/-- The argument vector for a defined stream pointer, possibly null. -/
def args (p : Pointer) : HVector TyDenote.toType fn.argTys := .cons (ptr p) .nil

/-- The initial slots for `args p`. -/
noncomputable def entry (X : Env) (p : Pointer) : St := fn.init (env X) (args p)

variable {X : Env} {p e q a b c fp ctx : Pointer} {pool : List BlockId}
  {s t : GlobalState} {rc : Int} {Valid : GlobalState → Prop} {writes : FreeWrites}

theorem same_false (h : p ≠ q) : same p q = false := by
  exact Bool.eq_false_iff.mpr (mt (same_iff p q).mp h)

theorem same_self (p : Pointer) : same p p = true := (same_iff _ _).mpr rfl

theorem Returns.run (h : Returns X 0 (entry X p) s rc t) :
    (sem X (args p) : StateT GlobalState PoisonOr _) s =
      .value (.cons (v32 rc) .nil, t) := by
  obtain ⟨n, hn⟩ := h
  exact Fn.run_of_runFuel _ fn _ _ _ n _ hn

/-- Errors in the stream pointer, state pointer or back pointer (`bzlib.c:471-474`). -/
def BadInput (s : GlobalState) (p : Pointer) : Prop :=
  p = nullPtr ∨ Field s p 48 nullPtr ∨
    ∃ e q, Field s p 48 e ∧ Field s e 0 q ∧ q ≠ p

/-- All three parameter errors return -2, without modifying memory or requiring a callback. -/
theorem param_error (X : Env) (h : BadInput s p) :
    (sem X (args p) : StateT GlobalState PoisonOr _) s =
      .value (.cons (v32 (-2)) .nil, s) := by
  apply Returns.run
  have h0 := step0 X (entry X p) s (p := p) rfl
  by_cases hp : p = nullPtr
  · simp only [(same_iff _ _).mpr hp, ↓reduceIte] at h0
    exact h0.returns (return_phi _ _ _ _ rfl)
  simp only [same_false hp, Bool.false_eq_true, ↓reduceIte] at h0
  apply h0.returns
  let st : St := Function.update (entry X p) 1 (entry X p 1)
  rcases h with h | h | ⟨e, q, h, hback, hne⟩
  · exact False.elim (hp h)
  · have h1 := step1 X st s rfl h
    simp only [same_self, ↓reduceIte] at h1
    exact h1.returns (return_phi _ _ _ _ rfl)
  · have h1 := step1 X st s rfl h
    by_cases he : e = nullPtr
    · simp only [(same_iff _ _).mpr he, ↓reduceIte] at h1
      exact h1.returns (return_phi _ _ _ _ rfl)
    simp only [same_false he, Bool.false_eq_true, ↓reduceIte] at h1
    apply h1.returns
    have h2 := step2 X (Function.update (Function.update st 1 (st 1)) 2 (ptr e))
      s (p := p) rfl rfl hback
    simp only [same_false hne, Bool.false_eq_true, ↓reduceIte] at h2
    exact h2.returns (return_phi _ _ _ _ rfl)

/-- The conditional free of an array either skips null or retires a live allocation. -/
def FreeStep (writes : FreeWrites) (pool : List BlockId) (s : GlobalState)
    (q : Pointer) (t : GlobalState) : Prop :=
  (q = nullPtr ∧ t = s) ∨ (Allocation s pool q ∧ FreeEffect writes s q t)

/-- A null array or a live allocation separate from the blocks still needed. -/
def CanFree (s : GlobalState) (pool : List BlockId) (q : Pointer) (keep : List BlockId) : Prop :=
  q = nullPtr ∨ Allocation s pool q ∧ q.id ∉ keep

variable {keep : List BlockId}

theorem FreeStep.preserve (step : FreeStep writes pool s q t)
    (h : CanFree s pool q keep) (hk : p.id ∈ keep) {d : Nat}
    (hr : ReadOnly writes p d) (hf : Field s p d e) : Field t p d e := by
  rcases step with ⟨_, rfl⟩ | ⟨ha, effect⟩
  · exact hf
  have hn := (h.resolve_left ha.ne_null).2
  exact effect.field (fun he => hn (he ▸ hk)) hr hf

theorem FreeStep.preserve_alloc (step : FreeStep writes pool s q t)
    (h : CanFree s pool q keep) (hk : p.id ∈ keep)
    (ha : Allocation s pool p) : Allocation t pool p := by
  rcases step with ⟨_, rfl⟩ | ⟨hq, effect⟩
  · exact ha
  have hn := (h.resolve_left hq.ne_null).2
  exact effect.allocation (fun he => hn (he ▸ hk)) ha

theorem FreeStep.preserve_next (step : FreeStep writes pool s q t)
    (h : CanFree s pool q keep) (hk : p.id ∈ keep)
    {ks : List BlockId} (hc : CanFree s pool p ks) : CanFree t pool p ks := by
  rcases hc with hn | ⟨ha, hd⟩
  · exact Or.inl hn
  exact Or.inr ⟨step.preserve_alloc h hk ha, hd⟩

/-- The stream, state and optional arrays that can safely be closed. An array cannot
alias the stream, state or a later array. A null field needs no allocation. -/
structure Ready (s : GlobalState) (pool : List BlockId) (p e a b c fp ctx : Pointer) : Prop where
  stream : p.id ≠ ⟨0⟩
  separate : p.id ≠ e.id
  state : Field s p 48 e
  bzfree : Field s p 64 fp
  opaquePtr : Field s p 72 ctx
  back : Field s e 0 p
  arr1 : Field s e 24 a
  arr2 : Field s e 32 b
  ftab : Field s e 40 c
  first : CanFree s pool a [p.id, e.id, b.id, c.id]
  second : CanFree s pool b [p.id, e.id, c.id]
  third : CanFree s pool c [p.id, e.id]
  estate : Allocation s pool e

/-- Fields needed after the first array callback returns. -/
structure CloseReadOnly (writes : FreeWrites) (p e : Pointer) : Prop where
  state : ReadOnly writes p 48
  bzfree : ReadOnly writes p 64
  opaquePtr : ReadOnly writes p 72
  arr2 : ReadOnly writes e 32
  ftab : ReadOnly writes e 40

/-- Reaching another node, given by the ability to prepend these steps to any return. -/
def Reaches (X : Env) (pc : Nat) (st : St) (s : GlobalState) (pc' : Nat) (st' : St)
    (t : GlobalState) : Prop :=
  ∀ {rc u}, Returns X pc' st' t rc u → Returns X pc st s rc u

/-- The guards all pass and leave the two pointers in slots 0 and 2. -/
theorem guards (X : Env) (h : Ready s pool p e a b c fp ctx) :
    ∃ st : St, Reaches X 0 (entry X p) s 3 st s ∧ st 0 = ptr p ∧ st 2 = ptr e := by
  have hp : p ≠ nullPtr := fun eq => h.stream (congrArg Pointer.id eq)
  have h0 := step0 X (entry X p) s (p := p) rfl
  simp only [same_false hp, Bool.false_eq_true, ↓reduceIte] at h0
  let st : St := Function.update (entry X p) 1 (entry X p 1)
  have h1 := step1 X st s rfl h.state
  simp only [same_false h.estate.ne_null, Bool.false_eq_true, ↓reduceIte] at h1
  let st' : St := Function.update (Function.update st 1 (st 1)) 2 (ptr e)
  have h2 := step2 X st' s (p := p) rfl rfl h.back
  simp only [same_self, ↓reduceIte] at h2
  exact ⟨_, fun hr => h0.returns (h1.returns (h2.returns hr)), rfl, rfl⟩

/-- Follow either arm of an array test, including its callback if present. -/
theorem array_free {pc d : Nat} (i : ArraySite pc d) (st : St)
    (hp : st 0 = ptr p) (he : st 2 = ptr e) (hf : Field s p 64 fp) (hc : Field s p 72 ctx)
    (h : Field s e d q) (hX : FreeSpec X pool fp ctx Valid writes)
    (hv : Valid s) (ha : CanFree s pool q keep) :
    ∃ (st' : St) (t : GlobalState), Reaches X pc st s (pc + 4) st' t ∧
      st' 0 = ptr p ∧ st' 2 = ptr e ∧ Valid t ∧ FreeStep writes pool s q t := by
  have test := step_test X st s i he h
  rcases ha with rfl | ⟨ha, _⟩
  · simp only [same_self, ↓reduceIte] at test
    exact ⟨st, s, fun hr => test.returns hr, hp, he, hv, Or.inl ⟨rfl, rfl⟩⟩
  have site : FreeSite p e (pc + 1) e d := by
    cases i
    · exact .arr1
    · exact .arr2
    · exact .ftab
  obtain ⟨st', t, load, call, hp', he', ht, effect⟩ :=
    step_free X st s site hp he hf hc h hX hv ha
  have jump := step_join X st' t i
  simp only [same_false ha.ne_null, Bool.false_eq_true, ↓reduceIte] at test
  exact ⟨st', t, fun hr => test.returns (load.returns (call.returns (jump.returns hr))),
    hp', he', ht, Or.inr ⟨ha, effect⟩⟩

/-- The three conditional array frees and the state free, in source order
(`bzlib.c:476-479`). -/
def CloseFrees (writes : FreeWrites) (pool : List BlockId) (s : GlobalState)
    (a b c e : Pointer) (u : GlobalState) : Prop :=
  ∃ s1 s2 s3, FreeStep writes pool s a s1 ∧ FreeStep writes pool s1 b s2 ∧
    FreeStep writes pool s2 c s3 ∧ Allocation s3 pool e ∧ FreeEffect writes s3 e u

/-- A close with the correct back pointer. Each callback gets a still-live allocation.
After all callbacks, close stores null in the stream's state field. -/
theorem safe (hX : FreeSpec X pool fp ctx Valid writes) (hv : Valid s)
    (h : Ready s pool p e a b c fp ctx) (hr : CloseReadOnly writes p e) :
    ∃ t u, (sem X (args p) : StateT GlobalState PoisonOr _) s =
        .value (.cons (v32 0) .nil, t) ∧
      CloseFrees writes pool s a b c e u ∧ Valid u ∧
      Cleared u p t ∧ Field t p 48 nullPtr := by
  obtain ⟨st, hg, hp, he⟩ := guards X h
  obtain ⟨st1, s1, h1, hp1, he1, hv1, f1⟩ :=
    array_free .arr1 st hp he h.bzfree h.opaquePtr h.arr1 hX hv h.first
  have hf1 := f1.preserve h.first (by simp) hr.bzfree h.bzfree
  have hc1 := f1.preserve h.first (by simp) hr.opaquePtr h.opaquePtr
  have hb := f1.preserve_next h.first (by simp) h.second
  obtain ⟨st2, s2, h2, hp2, he2, hv2, f2⟩ :=
    array_free .arr2 st1 hp1 he1 hf1 hc1 (f1.preserve h.first (by simp) hr.arr2 h.arr2) hX hv1 hb
  have hf2 := f2.preserve hb (by simp) hr.bzfree hf1
  have hc2 := f2.preserve hb (by simp) hr.opaquePtr hc1
  have hc := f2.preserve_next hb (by simp) (f1.preserve_next h.first (by simp) h.third)
  have htab := f2.preserve hb (by simp) hr.ftab (f1.preserve h.first (by simp) hr.ftab h.ftab)
  obtain ⟨st3, s3, h3, hp3, he3, hv3, f3⟩ :=
    array_free .ftab st2 hp2 he2 hf2 hc2 htab hX hv2 hc
  have hs := f3.preserve hc (by simp) hr.state
    (f2.preserve hb (by simp) hr.state (f1.preserve h.first (by simp) hr.state h.state))
  have ha := f3.preserve_alloc hc (by simp)
    (f2.preserve_alloc hb (by simp) (f1.preserve_alloc h.first (by simp) h.estate))
  obtain ⟨st4, u, load, call, hp4, _, hv4, f4⟩ :=
    step_free X st3 s3 .state hp3 he3 (f3.preserve hc (by simp) hr.bzfree hf2)
      (f3.preserve hc (by simp) hr.opaquePtr hc2) hs hX hv3 ha
  obtain ⟨t, store, post⟩ := step17 X st4 u hp4 (f4.field h.separate hr.state hs)
  refine ⟨t, u, Returns.run ?_, ⟨s1, s2, s3, f1, f2, f3, ha, f4⟩, hv4, post⟩
  apply hg
  apply h1
  apply h2
  apply h3
  exact load.returns (call.returns (store.returns (return_phi _ _ _ _ rfl)))

end Bzip2LeanMLIR.Fn.BZ2_bzCompressEnd
