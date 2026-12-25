import fn.BZ2_bzDecompressInit.Lifted
import fn.BZ2_bzDecompressInit.Spec
import fn.bz_config_ok.Spec

/-!
# Decompressor initializer proof

The configuration check and the default allocator are used through their proved contracts.
The parameter checks precede all stream accesses (`bzlib.c:499-503`). Both allocation
outcomes preserve the callback effects, with the success stores proved byte for byte
(`bzlib.c:505-525`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Decompress (init)

private theorem config_step (E : Env) (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (m : Mem) (hs : StackRoom E m 0) (arg : Ptr) (v small : Bits 32) :
    (step E (.bb arg v small)).run m = .ok (.jump (.bb5 arg v small), m) := by
  obtain ⟨r, m', h, hr, hm⟩ := hc [] m hs rfl
  subst r
  subst m'
  simp only [step, bb, run_bind, h, Val.run_asInt, bits_simp, Bits.run_branch]
  rfl

private theorem null_step (E : Env) {m : Mem} {arg : Ptr} (hu : Usable m arg)
    (v small : Bits 32) :
    (step E (.bb5 arg v small)).run m =
      .ok (.jump (if arg = .null then .bb58 (Bits.ofBitVec (BitVec.ofInt 32 (-2)))
        else .bb8 arg v small), m) := by
  simp only [step, bb5, run_bind, run_ptrEq hu (usable_null m), Bits.run_branch, beq_iff_eq]
  split <;> rfl

private theorem small_step (E : Env) (m : Mem) (arg : Ptr) (v : Bits 32) (small : BitVec 32) :
    (step E (.bb8 arg v (Bits.ofBitVec small))).run m =
      .ok (.jump (if small = 0 ∨ small = 1 then .bb13 arg v (Bits.ofBitVec small)
        else .bb58 (Bits.ofBitVec (BitVec.ofInt 32 (-2)))), m) := by
  simp only [step, bb8, run_bind, Bits.run_switch, beq_iff_eq]
  by_cases h0 : small = 0
  · rw [ite_pos h0, ite_pos (Or.inl h0)]
    rfl
  · rw [ite_neg h0]
    by_cases h1 : small = 1
    · rw [ite_pos h1, ite_pos (Or.inr h1)]
      rfl
    · rw [ite_neg h1, ite_neg (not_or.mpr ⟨h0, h1⟩)]
      rfl

private theorem or_bool (a b : Bool) : Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> decide

private theorem badVerbosity_eq (v : BitVec 32) :
    (v.slt (0 : BitVec 32) || (4 : BitVec 32).slt v) = badVerbosity v := rfl

private theorem verbosity_step (E : Env) (m : Mem) (arg : Ptr) (v : BitVec 32) (small : Bits 32) :
    (step E (.bb13 arg (Bits.ofBitVec v) small)).run m =
      .ok (.jump (if badVerbosity v then .bb58 (Bits.ofBitVec (BitVec.ofInt 32 (-2)))
        else .bb18 arg (Bits.ofBitVec v) small), m) := by
  simp only [step, bb13, run_bind, bits_simp, or_bool, Bits.run_branch, badVerbosity_eq]
  by_cases h : badVerbosity v = true
  · simp only [h, ↓reduceIte, run_pure]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, run_pure]

private theorem guards_ok (E : Env) {m : Mem} {s : Address} {v : BitVec 32}
    (hv : badVerbosity v = false) (small : Bool) (hu : Usable m s.ptr) (fuel : Nat) :
    (Step.run (step E) (fuel + 1 + 1 + 1)
        (.bb5 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)))).run m =
      (Step.run (step E) fuel
        (.bb18 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)))).run m := by
  have hn : s.ptr ≠ .null := by simp [Address.ptr]
  have hm : modeBits 32 small = 0 ∨ modeBits 32 small = 1 := by cases small <;> decide
  rw [run_step_jump (null_step E hu _ _), ite_neg hn, run_step_jump (small_step E _ _ _ _),
    ite_pos hm, run_step_jump (verbosity_step E _ _ _ _)]
  simp [hv]

/-- An invalid parameter returns BZ_PARAM_ERROR before accessing any fields. -/
theorem BZ2_bzDecompressInit_param_error (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok")) (m : Mem)
    (hs : StackRoom E m 0) (arg : Ptr) (v small : BitVec 32)
    (h : BadParameter m arg v small) (fuel : Nat) :
    (lifted E (fuel + 11) arg (Bits.ofBitVec v) (Bits.ofBitVec small)).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 Status.paramError.code), m) := by
  unfold lifted
  rw [run_step_jump (config_step E hc m hs _ _ _)]
  by_cases hn : arg = .null
  · subst arg
    rw [run_step_jump (null_step E (usable_null m) _ _), ite_pos rfl]
    rfl
  · have ⟨hu, herr⟩ := h.resolve_left hn
    rw [run_step_jump (null_step E hu _ _), ite_neg hn, run_step_jump (small_step E _ _ _ _)]
    by_cases hsmall : small = 0 ∨ small = 1
    · have hv : badVerbosity v = true := by
        rcases herr with ⟨h0, h1⟩ | hv
        · exact (hsmall.elim h0 h1).elim
        · exact hv
      rw [ite_pos hsmall, run_step_jump (verbosity_step E _ _ _ _), ite_pos hv]
      rfl
    · rw [ite_neg hsmall]
      rfl

private theorem withAlloc_region {m s c} (h : Region m s 80) :
    Region (Callbacks.withAlloc c m s) s 80 := by
  unfold Callbacks.withAlloc
  split
  · exact h.after_write _ _ _
  · exact h

private theorem read_withAlloc_free {m s c} (h : StreamPre m s c) :
    readPtr (c.withAlloc m s) s 64 = some (callbackPtr c.free) := by
  unfold Callbacks.withAlloc
  split
  · rw [readPtr_write_other h.region (by decide) (by decide), h.free]
  · exact h.free

private theorem installed_region {m s c} (h : Region m s 80) :
    Region (Callbacks.installed c m s) s 80 := by
  unfold Callbacks.installed
  split
  · exact (withAlloc_region h).after_write _ _ _
  · exact withAlloc_region h

private theorem read_installed_alloc {m s c} (h : StreamPre m s c) :
    readPtr (c.installed m s) s 56 = some (.fn c.allocName) := by
  have ha : readPtr (c.withAlloc m s) s 56 = some (.fn c.allocName) := by
    cases ha : c.alloc with
    | none =>
      simpa [Callbacks.withAlloc, Callbacks.allocName, ha] using
        readPtr_write_ptr h.region (i := 56) (by decide) (.fn "default_bzalloc")
    | some name => simpa [Callbacks.withAlloc, Callbacks.allocName, ha, callbackPtr] using h.alloc
  unfold Callbacks.installed
  split
  · rw [readPtr_write_other (withAlloc_region h.region) (by decide) (by decide), ha]
  · exact ha

private theorem read_installed_context {m s c} (h : StreamPre m s c) :
    readPtr (c.installed m s) s 72 = some c.context := by
  have ho : readPtr (c.withAlloc m s) s 72 = some c.context := by
    unfold Callbacks.withAlloc
    split
    · rw [readPtr_write_other h.region (by decide) (by decide), h.context]
    · exact h.context
  unfold Callbacks.installed
  split
  · rw [readPtr_write_other (withAlloc_region h.region) (by decide) (by decide), ho]
  · exact ho

private theorem installed_ok {m s c} (h : Usable m (Callbacks.context c)) :
    Usable (c.installed m s) c.context := by
  have hh : Usable (c.withAlloc m s) c.context := by
    unfold Callbacks.withAlloc
    split
    · exact usable_write h _ _ _
    · exact h
  unfold Callbacks.installed
  split
  · exact usable_write hh _ _ _
  · exact hh

private theorem installed_room {E m s c} (h : StackRoom E m 0) :
    StackRoom E (Callbacks.installed c m s) 0 := by
  have hh : StackRoom E (c.withAlloc m s) 0 := by
    unfold Callbacks.withAlloc
    split
    · exact stackRoom_write h _ _ _
    · exact h
  unfold Callbacks.installed
  split
  · exact stackRoom_write hh _ _ _
  · exact hh

private theorem alloc_slots (E : Env) {m s c} (h : StreamPre m s c)
    (v small : Bits 32) (fuel : Nat) :
    (Step.run (step E) (fuel + (if c.alloc.isNone then 2 else 1))
      (.bb18 s.ptr v small)).run m =
    (Step.run (step E) fuel (.bb24 s.ptr v small)).run (c.withAlloc m s) := by
  rw [show (if c.alloc.isNone then 2 else 1) = (if c.alloc.isNone then 1 else 0) + 1 by
    split <;> rfl]
  have hr := run_gep_field h.region (i := 56) (by decide)
  have hl := run_load_field h.region (i := 56) (by decide) (by decide) h.alloc
  cases ha : c.alloc with
  | none =>
    simp only [ha, Option.isNone, ↓reduceIte, run_step_succ, step, bb18, bb22, run_bind,
      run_pure, beq_self_eq_true,
      hr, hl, callbackPtr, Option.elim, run_ptrEq (usable_null m) (usable_null m), Bits.run_branch,
      run_store_ptr_field h.region (i := 56) (by decide) (by decide), Callbacks.withAlloc]
    rfl
  | some name =>
    simp only [ha, Option.isNone, Bool.false_eq_true, ↓reduceIte,
      run_step_succ, step, bb18, run_bind, hr, hl, callbackPtr, Option.elim,
      run_ptrEq (usable_fn m name) (usable_null m), Bits.run_branch, Callbacks.withAlloc]
    rfl

private theorem free_slots (E : Env) {m s c} (h : StreamPre m s c)
    (v small : Bits 32) (fuel : Nat) :
    (Step.run (step E) (fuel + (if c.free.isNone then 2 else 1))
      (.bb24 s.ptr v small)).run (c.withAlloc m s) =
    (Step.run (step E) fuel (.bb30 s.ptr v small)).run (c.installed m s) := by
  rw [show (if c.free.isNone then 2 else 1) = (if c.free.isNone then 1 else 0) + 1 by
    split <;> rfl]
  set pre := c.withAlloc m s
  have hs : Region pre s 80 := withAlloc_region h.region
  have hr := run_gep_field hs (i := 64) (by decide)
  have hl := run_load_field hs (i := 64) (by decide) (by decide) (read_withAlloc_free h)
  cases hf : c.free with
  | none =>
    simp only [hf, Option.isNone, ↓reduceIte, run_step_succ, step, bb24, bb28, run_bind,
      run_pure, beq_self_eq_true,
      hr, hl, callbackPtr, Option.elim, run_ptrEq (usable_null pre) (usable_null pre),
      Bits.run_branch,
      run_store_ptr_field hs (i := 64) (by decide) (by decide), Callbacks.installed]
    rfl
  | some name =>
    simp only [hf, Option.isNone, Bool.false_eq_true, ↓reduceIte,
      run_step_succ, step, bb24, run_bind, hr, hl, callbackPtr, Option.elim,
      run_ptrEq (usable_fn pre name) (usable_null pre), Bits.run_branch, Callbacks.installed]
    rfl

private theorem allocator_run (E : Env)
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    {m s c} {r : Allocation} (hs : StackRoom E m 0) (h : StreamPre m s c) (ha : r.Call E c s m) :
    (callInd E (.fn c.allocName) (allocArgs c.context)).run (c.installed m s) =
      .ok (.ptr r.ptr, r.memory) := by
  rw [run_callInd]
  · unfold Allocation.Call at ha
    split at ha
    · rename_i hn
      rw [hn]
      have hover : Fn.default_bzalloc.NoOverflow (64144 : BitVec 32) (1 : BitVec 32) := by
        unfold Fn.default_bzalloc.NoOverflow
        decide
      obtain ⟨p, out, hrun, hm⟩ := hd c.context (Bits.ofBitVec (64144 : BitVec 32))
        (Bits.ofBitVec (1 : BitVec 32)) (c.installed m s) (installed_room hs) rfl rfl
        hover ⟨_, _, ha⟩
      have hm' : Fn.default_bzalloc.Malloc E 64144 1 (c.installed m s) p out := hm
      unfold Fn.default_bzalloc.Malloc at hm' ha
      rw [ha] at hm'
      cases hm'
      exact hrun
    · exact ha
  · intro x hx
    simp only [allocArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact installed_ok h.contextUsable
    · rfl
    · rfl

private theorem success_block (E : Env) {m s d} (hs : Region m s 80)
    (hd : Region m d 64144) (v : BitVec 32) (small : Bool) :
    (step E (.bb39 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)) d.ptr)).run m =
      .ok (.jump (.bb58 (Bits.ofBitVec (0 : BitVec 32))),
        initialized m s d v (initialState small)) := by
  have hsa := hs.1
  have hda := hd.1
  have hbase :
      (gep d.ptr []).run m = .ok (.mem d.block (d.offset + (0 : Int)), m) := by
    simpa only [Int.add_zero, Address.ptr] using run_gep_base hd
  have hsmall : (modeBits 32 small).setWidth 8 = modeBits 8 small := by
    cases small <;> decide
  simp (disch := first | (repeat apply Region.after_write); assumption | decide | omega) only
    [step, bb39, run_bind, run_pure, bits_simp, hsmall, hbase, run_gep_field,
      run_store_ptr_field, run_store_int_field]
  simp only [Int.reduceToNat, initialized, initialState, initialLabel,
    Bzip2.Oracle.Stream.Decompress.Machine.State.init, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem returns_from_alloc (E : Env)
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    {m s c} {r : Allocation} (hs : StackRoom E m 0) (h : StreamPre m s c) (ha : r.Call E c s m)
    (hr : r.Room s) (v : BitVec 32) (small : Bool) (fuel : Nat) :
    (Step.run (step E) (fuel + 1 + 1 + 1)
        (.bb30 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)))).run
      (c.installed m s) =
      match r.target with
      | none => .ok (Bits.ofBitVec (BitVec.ofInt 32 Status.memError.code), r.memory)
      | some d =>
        .ok (Bits.ofBitVec (0 : BitVec 32), initialized r.memory s d v (initialState small)) := by
  have hg := installed_region (c := c) h.region
  have hc := allocator_run E hd hs h ha
  have hb : (bb30 E s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small))).run
        (c.installed m s) =
      (do
        if (← (← ptrEq E r.ptr .null).branch) then
          pure (.jump (.bb58 (Bits.ofBitVec (BitVec.ofInt 32 (-3)))))
        else
          pure (.jump (.bb39 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)) r.ptr))
        : M (Step Label (Bits 32))).run r.memory := by
    simp only [bb30, run_bind, run_gep_field hg (i := 56) (by decide),
      run_gep_field hg (i := 72) (by decide),
      run_load_field hg (i := 56) (by decide) (by decide) (read_installed_alloc h),
      run_load_field hg (i := 72) (by decide) (by decide) (read_installed_context h)]
    rw [show [Val.ptr c.context, .int 32 (Bits.ofBitVec (64144 : BitVec 32)),
      .int 32 (Bits.ofBitVec (1 : BitVec 32))] = allocArgs c.context from rfl, hc]
    simp only [Val.run_asPtr]
  cases ht : r.target with
  | none =>
    have hb' : (step E (.bb30 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)))).run
        (c.installed m s) =
        .ok (.jump (.bb58 (Bits.ofBitVec (BitVec.ofInt 32 (-3)))), r.memory) := by
      simp only [step, hb, Allocation.ptr, ht, Option.elim, run_bind, run_pure, Bits.run_branch,
        run_ptrEq (usable_null r.memory) (usable_null r.memory), beq_self_eq_true, ↓reduceIte]
    rw [run_step_succ, hb']
    rfl
  | some d =>
    obtain ⟨hstrm, hstate, _⟩ := hr d ht
    have hne : (d.ptr == Ptr.null) = false := by simp [Address.ptr]
    have hb' : (step E (.bb30 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)))).run
        (c.installed m s) =
        .ok (.jump (.bb39 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)) d.ptr),
          r.memory) := by
      simp only [step, hb, Allocation.ptr, ht, Option.elim, run_bind, run_pure, Bits.run_branch,
        run_ptrEq hstate.usable (usable_null r.memory), hne, Bool.false_eq_true, ↓reduceIte]
    rw [run_step_succ, hb']
    change (Step.run (step E) (fuel + 1 + 1)
      (.bb39 s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small)) d.ptr)).run r.memory = _
    rw [run_step_succ, success_block E hstrm hstate v small]
    rfl

private theorem alloc_slots_bound (c : Callbacks) : (if c.alloc.isNone then 2 else 1) ≤ 2 := by
  split <;> decide

private theorem free_slots_bound (c : Callbacks) : (if c.free.isNone then 2 else 1) ≤ 2 := by
  split <;> decide

/-- The initializer returns within eleven blocks, with the Oracle's return code, allocation
state, and initial decoder state encoded in the exact final memory. -/
theorem BZ2_bzDecompressInit_refines (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (m : Mem) (hs : StackRoom E m 0) (s : Address) (v : BitVec 32) (small : Bool)
    (c : Callbacks) (r : Allocation) (a : Alloc)
    (hv : badVerbosity v = false) (h : StreamPre m s c) (ha : r.Call E c s m)
    (hr : r.Room s) (hm : r.Matches a) (fuel : Nat) :
    let (status, state, after) := init small a
    (lifted E (fuel + 11) s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small))).run m =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), resultMemory r s v state) ∧
    r.after = after := by
  let ka : Nat := if c.alloc.isNone then 2 else 1
  let kf : Nat := if c.free.isNone then 2 else 1
  let rest := fuel + (4 - (ka + kf))
  have hbudget : fuel + 11 = rest + 1 + 1 + 1 + kf + ka + 1 + 1 + 1 + 1 := by
    have hka : ka ≤ 2 := alloc_slots_bound c
    have hkf : kf ≤ 2 := free_slots_bound c
    dsimp [rest]
    omega
  have hrun :
      (lifted E (fuel + 11) s.ptr (Bits.ofBitVec v) (Bits.ofBitVec (modeBits 32 small))).run m =
        match r.target with
        | none => .ok (Bits.ofBitVec (BitVec.ofInt 32 Status.memError.code), r.memory)
        | some d =>
          .ok (Bits.ofBitVec (0 : BitVec 32),
            initialized r.memory s d v (initialState small)) := by
    rw [hbudget, lifted, run_step_jump (config_step E hc m hs _ _ _),
      guards_ok E hv small h.region.usable, alloc_slots E h, free_slots E h]
    exact returns_from_alloc E hd hs h ha hr v small rest
  unfold Allocation.Matches at hm
  cases htake : a.take with
  | none =>
    rw [htake] at hm
    obtain ⟨ht, he⟩ := hm
    simp only [init, htake, hrun, ht, resultMemory, he, and_self]
  | some next =>
    rw [htake] at hm
    obtain ⟨hi, he⟩ := hm
    cases ht : r.target with
    | none => simp [ht] at hi
    | some d =>
      simp only [init, htake, hrun, ht, resultMemory, he, and_true]
      rfl

/-- With sufficient fuel, the lifted entry meets the caller-facing contract. -/
theorem entry_spec (E : Env)
    (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (fuel : Nat) (hf : 11 ≤ fuel) : Spec E (entry E fuel) := by
  obtain ⟨extra, rfl⟩ : ∃ extra, fuel = extra + 11 := ⟨fuel - 11, by omega⟩
  constructor
  · intro m arg v small hs h
    simp only [entry, run_bind, Val.run_asInt, Val.run_asPtr, run_pure,
      BZ2_bzDecompressInit_param_error E hc m hs arg v small h extra]
  · intro m s v small c r a hs hv h ha hr hm
    have hrun := BZ2_bzDecompressInit_refines E hc hd m hs s v small c r a hv h ha hr hm extra
    cases hi : init small a with
    | mk status pair =>
      obtain ⟨state, after⟩ := pair
      rw [hi] at hrun
      dsimp only at hrun ⊢
      rcases hrun with ⟨hrun, he⟩
      simp only [entry, run_bind, Val.run_asInt, Val.run_asPtr, run_pure, hrun, he, and_self]

end Bzip2.Bridge.Fn.BZ2_bzDecompressInit
