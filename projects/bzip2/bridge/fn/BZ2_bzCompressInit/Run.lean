import fn.BZ2_bzCompressInit.Lifted
import fn.BZ2_bzCompressInit.Spec
import fn.bz_config_ok.Spec

/-!
# Compressor initializer: the blocks

Each lemma runs one lifted block, or a short chain, on the memories of `Spec.lean`. `Ends E n l m
out` says that the run from block `l` returns `out` within `n` blocks, with any extra fuel, so the
paths compose without counting the skipped blocks.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc Status)
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre run_gep_field
  run_load_field run_store_ptr_field run_store_int_field run_gep_base stackRoom_write usable_write
  callbackPtr readPtr_write_ptr)

/-! ## Composing blocks -/

/-- From `l` in `m`, `n` blocks or fewer return `out`. -/
def Ends (E : Env) (n : Nat) (l : Label) (m : Mem) (out : Bits 32 × Mem) : Prop :=
  ∀ k, (Step.run (step E) (n + k) l).run m = .ok out

theorem Ends.jump {E : Env} {n : Nat} {l l' : Label} {m m' : Mem} {out : Bits 32 × Mem}
    (h : (step E l).run m = .ok (.jump l', m')) (t : Ends E n l' m' out) :
    Ends E (n + 1) l m out := by
  intro k
  rw [show n + 1 + k = n + k + 1 by omega, run_step_succ, h]
  exact t k

theorem Ends.mono {E : Env} {n n' : Nat} {l : Label} {m : Mem} {out : Bits 32 × Mem}
    (t : Ends E n l m out) (h : n ≤ n') : Ends E n' l m out := by
  intro k
  rw [show n' + k = n + (n' - n + k) by omega]
  exact t _

theorem ends_exit (E : Env) (m : Mem) (r : Bits 32) : Ends E 1 (.bb161 r) m (r, m) := by
  intro k
  rw [Nat.add_comm, run_step_succ]
  rfl

/-! ## The stream across stores -/

theorem stream_write {m : Mem} {s a : Address} {c : Callbacks} {i : Nat} {bs : List Byte}
    (h : StreamPre m s c) (hd : a.block ≠ s.block ∨ a.offset + i + bs.length ≤ s.offset + 56 ∨
      s.offset + 80 ≤ a.offset + i) : StreamPre (write m a i bs) s c where
  region := h.region.after_write _ _ _
  alloc := readPtr_write_apart h.region (by decide) (by omega) h.alloc
  free := readPtr_write_apart h.region (by decide) (by omega) h.free
  context := readPtr_write_apart h.region (by decide) (by omega) h.context
  contextUsable := usable_write h.contextUsable _ _ _

theorem slots_write {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3)
    {a : Address} {i : Nat} {bs : List Byte}
    (hd : a.block ≠ d.block ∨ a.offset + i + bs.length ≤ d.offset ∨ d.offset + 48 ≤ a.offset + i) :
    Slots (write m a i bs) s d a1 a2 a3 where
  region := h.region.after_write _ _ _
  back := readPtr_write_apart h.region (by decide) (by omega) h.back
  arr1 := readPtr_write_apart h.region (by decide) (by omega) h.arr1
  arr2 := readPtr_write_apart h.region (by decide) (by omega) h.arr2
  ftab := readPtr_write_apart h.region (by decide) (by omega) h.ftab

theorem slots_arr1 {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3) (p : Ptr) :
    Slots (write m d 24 (encodePtr p)) s d p a2 a3 where
  region := h.region.after_write _ _ _
  back := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.back
  arr1 := readPtr_write_ptr h.region (by decide) p
  arr2 := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.arr2
  ftab := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.ftab

theorem slots_arr2 {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3) (p : Ptr) :
    Slots (write m d 32 (encodePtr p)) s d a1 p a3 where
  region := h.region.after_write _ _ _
  back := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.back
  arr1 := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.arr1
  arr2 := readPtr_write_ptr h.region (by decide) p
  ftab := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.ftab

theorem slots_ftab {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3) (p : Ptr) :
    Slots (write m d 40 (encodePtr p)) s d a1 a2 p where
  region := h.region.after_write _ _ _
  back := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.back
  arr1 := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.arr1
  arr2 := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.arr2
  ftab := readPtr_write_ptr h.region (by decide) p

/-- Filling in the missing callbacks (`bzlib.c:165-166`). -/
theorem stream_installed {m : Mem} {s : Address} {c : Callbacks} (h : StreamPre m s c) :
    StreamPre (c.installed m s) s (full c) := by
  have h1 : StreamPre (c.withAlloc m s) s ⟨some c.allocName, c.free, c.context⟩ := by
    unfold Callbacks.withAlloc
    cases ha : c.alloc with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      exact {
        region := h.region.after_write _ _ _
        alloc := by
          simpa [Callbacks.allocName, ha, callbackPtr] using
            readPtr_write_ptr h.region (i := 56) (by decide) (.fn "default_bzalloc")
        free := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.free
        context := readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega)
          h.context
        contextUsable := usable_write h.contextUsable _ _ _ }
    | some n =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact { h with alloc := by have := h.alloc; simpa [Callbacks.allocName, ha] using this }
  unfold Callbacks.installed
  cases hf : c.free with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    exact {
      region := h1.region.after_write _ _ _
      alloc := readPtr_write_apart h1.region (by decide) (by rw [encodePtr_length]; omega) h1.alloc
      free := by
        simpa [freeName, full, hf, callbackPtr] using
          readPtr_write_ptr h1.region (i := 64) (by decide) (.fn "default_bzfree")
      context := readPtr_write_apart h1.region (by decide) (by rw [encodePtr_length]; omega)
        h1.context
      contextUsable := usable_write h1.contextUsable _ _ _ }
  | some n =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact { h1 with free := by have := h1.free; simpa [full, freeName, hf] using this }

theorem room_installed {E : Env} {m : Mem} {s : Address} {c : Callbacks} (h : StackRoom E m 0) :
    StackRoom E (c.installed m s) 0 := by
  have h1 : StackRoom E (c.withAlloc m s) 0 := by
    unfold Callbacks.withAlloc
    split
    · exact stackRoom_write h _ _ _
    · exact h
  unfold Callbacks.installed
  split
  · exact stackRoom_write h1 _ _ _
  · exact h1

/-! ## The parameter checks -/

theorem config_step (E : Env) (hc : Fn.bz_config_ok.Spec E (E.call "bz_config_ok"))
    {m : Mem} (hs : StackRoom E m 0) (arg : Ptr) (a2 a3 a4 : Bits 32) :
    (step E (.bb arg a2 a3 a4)).run m = .ok (.jump (.bb7 arg a2 a3 a4), m) := by
  obtain ⟨r, m', h, hr, hm⟩ := hc [] m hs rfl
  subst r
  subst m'
  simp only [step, bb, run_bind, h, Val.run_asInt, bits_simp, Bits.run_branch]
  rfl

theorem or_bool (a b : Bool) : Bits.ofBool a ||| Bits.ofBool b = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> decide

private theorem params_run (E : Env) {m : Mem} {arg : Ptr} (hu : Usable m arg)
    (level : BitVec 32) (v : Bits 32) (wf : BitVec 32) {b : Bool}
    (hb : (arg == Ptr.null || badParams level wf) = b) :
    (step E (.bb7 arg (Bits.ofBitVec level) v (Bits.ofBitVec wf))).run m =
      .ok (.jump (cond b (.bb161 (Bits.ofBitVec (BitVec.ofInt 32 (-2))))
        (.bb18 arg (Bits.ofBitVec level) v (Bits.ofBitVec wf))), m) := by
  have he : (arg == Ptr.null || level.slt (1 : BitVec 32) || (9 : BitVec 32).slt level ||
      wf.slt (0 : BitVec 32) || (250 : BitVec 32).slt wf) = b := by
    rw [← hb]
    simp only [badParams, Bool.or_assoc]
  simp only [step, bb7, run_bind, run_ptrEq hu (usable_null m), bits_simp, or_bool,
    Bits.run_branch]
  rw [he]
  cases b <;> rfl

/-- A null stream or a bad parameter goes to the exit. -/
theorem params_bad (E : Env) {m : Mem} {arg : Ptr} {level wf : BitVec 32}
    (h : BadParameter m arg level wf) (v : Bits 32) :
    (step E (.bb7 arg (Bits.ofBitVec level) v (Bits.ofBitVec wf))).run m =
      .ok (.jump (.bb161 (Bits.ofBitVec (BitVec.ofInt 32 (-2)))), m) := by
  rcases h with rfl | ⟨hu, hb⟩
  · exact params_run E (usable_null m) _ _ _ (b := true) rfl
  · exact params_run E hu _ _ _ (b := true) (by rw [hb, Bool.or_true])

theorem params_ok (E : Env) {m : Mem} {s : Address} (hu : Usable m s.ptr)
    {level wf : BitVec 32} (h : badParams level wf = false) (v : Bits 32) :
    (step E (.bb7 s.ptr (Bits.ofBitVec level) v (Bits.ofBitVec wf))).run m =
      .ok (.jump (.bb18 s.ptr (Bits.ofBitVec level) v (Bits.ofBitVec wf)), m) :=
  params_run E hu _ _ _ (b := false) (by rw [h]; rfl)

/-! ## Filling in the callbacks -/

/-- `workFactor` after the default (`bzlib.c:164`). -/
def chosen (wf : BitVec 32) : BitVec 32 := if (wf == 0) = true then 30 else wf

theorem alloc_slots (E : Env) {m : Mem} {s : Address} {c : Callbacks} (h : StreamPre m s c)
    (a2 v : Bits 32) (wf : BitVec 32) {n : Nat} {out : Bits 32 × Mem}
    (t : Ends E n (.bb27 s.ptr a2 v (Bits.ofBitVec (chosen wf))) (c.withAlloc m s) out) :
    Ends E (n + 2) (.bb18 s.ptr a2 v (Bits.ofBitVec wf)) m out := by
  have hr := run_gep_field h.region (i := 56) (by decide)
  have hl := run_load_field h.region (i := 56) (by decide) (by decide) h.alloc
  cases ha : c.alloc with
  | none =>
    refine Ends.jump (l' := .bb25 s.ptr a2 v (Bits.ofBitVec (chosen wf))) (m' := m) ?_
      (Ends.jump ?_ t)
    · simp only [step, bb18, run_bind, bits_simp, Bits.run_select, hr, hl, ha, callbackPtr,
        Option.elim, run_ptrEq (usable_null m) (usable_null m), Bits.run_branch,
        beq_self_eq_true, ↓reduceIte, chosen]
      rfl
    · simp only [step, bb25, run_bind, hr, run_store_ptr_field h.region (i := 56) (by decide)
        (by decide), Callbacks.withAlloc, ha, Option.isNone_none, ↓reduceIte]
      rfl
  | some name =>
    refine Ends.mono (Ends.jump ?_ t) (by omega)
    simp only [step, bb18, run_bind, bits_simp, Bits.run_select, hr, hl, ha, callbackPtr,
      Option.elim, run_ptrEq (usable_fn m name) (usable_null m), Bits.run_branch,
      Callbacks.withAlloc, Option.isNone_some, chosen]
    rfl

theorem free_slots (E : Env) {m : Mem} {s : Address} {c : Callbacks} (h : StreamPre m s c)
    (a2 v w : Bits 32) {n : Nat} {out : Bits 32 × Mem}
    (t : Ends E n (.bb33 s.ptr a2 v w) (c.installed m s) out) :
    Ends E (n + 2) (.bb27 s.ptr a2 v w) (c.withAlloc m s) out := by
  have hg : Region (c.withAlloc m s) s 80 := by
    unfold Callbacks.withAlloc
    split
    · exact h.region.after_write _ _ _
    · exact h.region
  have hf : readPtr (c.withAlloc m s) s 64 = some (callbackPtr c.free) := by
    unfold Callbacks.withAlloc
    split
    · exact readPtr_write_apart h.region (by decide) (by rw [encodePtr_length]; omega) h.free
    · exact h.free
  unfold Callbacks.installed at t
  generalize c.withAlloc m s = pre at *
  have hr := run_gep_field hg (i := 64) (by decide)
  have hl := run_load_field hg (i := 64) (by decide) (by decide) hf
  cases ha : c.free with
  | none =>
    simp only [ha, Option.isNone_none, ↓reduceIte] at t
    refine Ends.jump (l' := .bb31 s.ptr a2 v w) (m' := pre) ?_ (Ends.jump ?_ t)
    · simp only [step, bb27, run_bind, hr, hl, ha, callbackPtr, Option.elim,
        run_ptrEq (usable_null pre) (usable_null pre), Bits.run_branch, beq_self_eq_true,
        ↓reduceIte]
      rfl
    · simp only [step, bb31, run_bind, hr, run_store_ptr_field hg (i := 64) (by decide)
        (by decide)]
      rfl
  | some name =>
    simp only [ha, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at t
    refine Ends.mono (Ends.jump ?_ t) (by omega)
    simp only [step, bb27, run_bind, hr, hl, ha, callbackPtr, Option.elim,
      run_ptrEq (usable_fn pre name) (usable_null pre), Bits.run_branch]
    rfl

/-! ## The allocations -/

theorem noOverflow_one (items : BitVec 32) : Fn.default_bzalloc.NoOverflow items 1 := by
  unfold Fn.default_bzalloc.NoOverflow
  rw [show (1 : BitVec 32).toInt = 1 by decide, Int.mul_one]
  exact ⟨by have := BitVec.le_toInt items; simpa using this,
    by have := BitVec.toInt_lt (x := items); simpa using this⟩

/-- `BZALLOC(items)` through the stream's callback. -/
theorem alloc_run {E : Env} (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    {m : Mem} {s : Address} {c : Callbacks} {items : BitVec 32} {l : Ledger} {r : Allocation}
    (hs : StackRoom E m 0) (h : StreamPre m s (full c)) (ha : Attempt E c items l m r) :
    (callInd E (.fn c.allocName) [.ptr c.context, .int 32 (Bits.ofBitVec items),
      .int 32 (Bits.ofBitVec (1 : BitVec 32))]).run m = .ok (.ptr r.ptr, r.memory) := by
  rw [run_callInd]
  · have hcall := ha.call
    unfold Allocates at hcall
    split at hcall
    · rename_i hn
      rw [hn]
      obtain ⟨p, out, hrun, hm⟩ := hd c.context (Bits.ofBitVec items)
        (Bits.ofBitVec (1 : BitVec 32)) m hs rfl rfl (noOverflow_one items) ⟨_, _, hcall⟩
      have hm' : Fn.default_bzalloc.Malloc E items 1 m p out := hm
      unfold Fn.default_bzalloc.Malloc at hm' hcall
      rw [hcall] at hm'
      cases hm'
      exact hrun
    · exact hcall
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h.contextUsable
    · rfl
    · rfl

theorem ptr_null_iff (r : Allocation) : (r.ptr == Ptr.null) = r.target.isNone := by
  cases h : r.target <;> simp [Allocation.ptr, h, Address.ptr]

/-- The state's allocation (`bzlib.c:168-169`). -/
theorem state_step {E : Env} (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    {m : Mem} {s : Address} {c : Callbacks} {l : Ledger} {r : Allocation}
    (hs : StackRoom E m 0) (h : StreamPre m s (full c)) (ha : Attempt E c 55768 l m r)
    (hu : Usable r.memory r.ptr) (a2 v w : Bits 32) :
    (step E (.bb33 s.ptr a2 v w)).run m =
      .ok (.jump (if r.target.isNone = true then .bb161 (Bits.ofBitVec (BitVec.ofInt 32 (-3)))
        else .bb42 s.ptr a2 v w r.ptr), r.memory) := by
  simp only [step, bb33, run_bind, run_gep_field h.region (i := 56) (by decide),
    run_gep_field h.region (i := 72) (by decide),
    run_load_field h.region (i := 56) (by decide) (by decide) h.alloc,
    run_load_field h.region (i := 72) (by decide) (by decide) h.context]
  have hrun := alloc_run hd hs h ha
  simp only [full, callbackPtr, Option.elim, hrun, Val.run_asPtr,
    run_ptrEq hu (usable_null r.memory), Bits.run_branch, ptr_null_iff]
  split <;> rfl

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
