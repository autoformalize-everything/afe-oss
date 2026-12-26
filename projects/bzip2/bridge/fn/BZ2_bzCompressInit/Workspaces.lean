import fn.BZ2_bzCompressInit.Run

/-!
# Compressor initializer: the workspaces, the frees and the success stores

`workspaces_step` runs the block that links the state and makes the three workspace allocations
(`bzlib.c:170-179`). `frees_end` runs the failure path (`bzlib.c:181-187`), with a free for each
workspace that was allocated. `success_step` runs the stores of `bzlib.c:189-209`, with `init_RL`
and `prepare_new_block` through their contracts.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre run_gep_field
  run_load_field run_store_ptr_field run_store_int_field run_gep_base stackRoom_write usable_write
  callbackPtr readPtr_write_ptr)

/-! ## Sizes -/

/-- The `int` tests of `bzlib.c:160-161` are the Oracle's tests of the values modulo `2 ^ 32`. -/
theorem badParams_iff (level wf : BitVec 32) :
    badParams level wf = true ↔ level.toNat < 1 ∨ 9 < level.toNat ∨ 250 < wf.toNat := by
  have hl := BitVec.toInt_eq_toNat_cond level
  have hw := BitVec.toInt_eq_toNat_cond wf
  have := level.isLt
  have := wf.isLt
  simp only [badParams, Bool.or_eq_true, BitVec.slt, decide_eq_true_eq,
    show (1 : BitVec 32).toInt = 1 by decide, show (9 : BitVec 32).toInt = 9 by decide,
    show (0 : BitVec 32).toInt = 0 by decide, show (250 : BitVec 32).toInt = 250 by decide]
  split_ifs at hl hw <;> omega

theorem level_range {level wf : BitVec 32} (h : badParams level wf = false) :
    1 ≤ level.toNat ∧ level.toNat ≤ 9 ∧ wf.toNat ≤ 250 := by
  have hn := (badParams_iff level wf).not
  rw [h] at hn
  simp only [Bool.false_eq_true, not_false_eq_true, true_iff, not_or] at hn
  omega

theorem level_cases {level : BitVec 32} (h : 1 ≤ level.toNat ∧ level.toNat ≤ 9) :
    level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨
      level = 8 ∨ level = 9 := by
  obtain ⟨n, hn, rfl⟩ : ∃ n, n ≤ 9 ∧ level = BitVec.ofNat 32 n :=
    ⟨level.toNat, h.2, (BitVec.ofNat_toNat 32 level).symm ▸ by simp⟩
  interval_cases n <;> first | decide | exact absurd h.1 (by decide)

/-- What the code computes from an accepted level, without overflow. -/
structure Sizes (level : BitVec 32) : Prop where
  mul : BitVec.smulOverflow (100000 : BitVec 32) level = false
  add : BitVec.saddOverflow ((100000 : BitVec 32) * level) (34 : BitVec 32) = false
  sub : BitVec.ssubOverflow ((100000 : BitVec 32) * level) (19 : BitVec 32) = false
  arr1 : (((100000 : BitVec 32) * level).signExtend 64 * (4 : BitVec 64)).setWidth 32 =
    arr1Items level
  arr2 : (((100000 : BitVec 32) * level + (34 : BitVec 32)).signExtend 64 *
    (4 : BitVec 64)).setWidth 32 = arr2Items level
  limit : (100000 : BitVec 32) * level - (19 : BitVec 32) =
    BitVec.ofNat 32 (Bzip2.Oracle.Compress.Blocks.nblockMax level.toNat)

theorem sizes {level : BitVec 32} (h : 1 ≤ level.toNat ∧ level.toNat ≤ 9) : Sizes level := by
  rcases level_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem run_mul_plain {a b : BitVec 64} {m : Mem} :
    (mul false false (Bits.ofBitVec a) (Bits.ofBitVec b)).run m = .ok (Bits.ofBitVec (a * b), m) :=
  run_mul (by simp) (by simp)

/-! ## The three workspace allocations -/

theorem run_gep_zero {m : Mem} {d : Address} {n : Nat} (h : Region m d n) :
    (gep d.ptr []).run m = .ok (.mem d.block (d.offset + (0 : Int)), m) := by
  simpa only [Int.add_zero, Address.ptr] using run_gep_base h

theorem slots_prepared {m : Mem} {s d : Address} (h : Region m d 55768) :
    Slots (prepared m s d) s d .null .null .null := by
  have h0 := h.after_write d 0 (encodePtr s.ptr)
  have h1 := h0.after_write d 24 (encodePtr .null)
  have h2 := h1.after_write d 32 (encodePtr .null)
  unfold prepared
  exact {
    region := h2.after_write _ _ _
    back := readPtr_write_apart h2 (by decide) (by rw [encodePtr_length]; omega)
      (readPtr_write_apart h1 (by decide) (by rw [encodePtr_length]; omega)
        (readPtr_write_apart h0 (by decide) (by rw [encodePtr_length]; omega)
          (readPtr_write_ptr h (by decide) _)))
    arr1 := readPtr_write_apart h2 (by decide) (by rw [encodePtr_length]; omega)
      (readPtr_write_apart h1 (by decide) (by rw [encodePtr_length]; omega)
        (readPtr_write_ptr h0 (by decide) _))
    arr2 := readPtr_write_apart h2 (by decide) (by rw [encodePtr_length]; omega)
      (readPtr_write_ptr h1 (by decide) _)
    ftab := readPtr_write_ptr h2 (by decide) _ }

/-- A store in the state leaves the stream as it was. -/
theorem stream_state {m : Mem} {s d : Address} {c : Callbacks} (h : StreamPre m s c)
    (hs : Separate s 80 d 55768) {i : Nat} {bs : List Byte} (hi : i + bs.length ≤ 55768) :
    StreamPre (write m d i bs) s c :=
  stream_write h (by unfold Separate at hs; omega)

theorem stream_prepared {m : Mem} {s d : Address} {c : Callbacks} (h : StreamPre m s c)
    (hs : Separate s 80 d 55768) : StreamPre (prepared m s d) s c := by
  unfold prepared
  exact stream_state (stream_state (stream_state (stream_state h hs (by simp [encodePtr])) hs
    (by simp [encodePtr])) hs (by simp [encodePtr])) hs (by simp [encodePtr])

theorem room_prepared {E : Env} {m : Mem} {s d : Address} (h : StackRoom E m 0) :
    StackRoom E (prepared m s d) 0 := by
  unfold prepared
  exact stackRoom_write (stackRoom_write (stackRoom_write (stackRoom_write h _ _ _) _ _ _) _ _ _)
    _ _ _

theorem Space.usable {m : Mem} {p : Address} {n : Nat} (h : Space m p n) : Usable m p.ptr := by
  obtain ⟨o, ho, hr⟩ := h
  exact usable_mem ho hr.live

theorem target_usable {m : Mem} {r : Allocation} {n : Nat}
    (h : ∀ p, r.target = some p → Space m p n) : Usable m r.ptr := by
  cases hr : r.target with
  | none => simp only [Allocation.ptr, hr, Option.elim]; exact usable_null m
  | some p => simp only [Allocation.ptr, hr, Option.elim]; exact (h p hr).usable

theorem linked_eq (r : Allocation) (d : Address) (i : Nat) :
    write r.memory d i (encodePtr r.ptr) = r.linked d i := rfl

section workspaces
variable {E : Env} {c : Callbacks} {level : BitVec 32} {s d : Address} {l : Ledger} {o : Outcome}

theorem Outcome.Workspaces.stream (w : o.Workspaces E c level s d l) :
    StreamPre (o.ftab.linked d 40) s (full c) :=
  stream_state w.stream3 w.separate (by simp [encodePtr])

theorem Outcome.Workspaces.slots (w : o.Workspaces E c level s d l) :
    Slots (o.ftab.linked d 40) s d o.arr1.ptr o.arr2.ptr o.ftab.ptr :=
  slots_ftab w.slots3 _

theorem Outcome.Workspaces.room (w : o.Workspaces E c level s d l)
    (h : StackRoom E o.state.memory 0) : StackRoom E (o.ftab.linked d 40) 0 :=
  have h1 : StackRoom E (o.arr1.linked d 24) 0 :=
    stackRoom_write ((room_prepared h).of_same w.arr1.same) _ _ _
  have h2 : StackRoom E (o.arr2.linked d 32) 0 := stackRoom_write (h1.of_same w.arr2.same) _ _ _
  stackRoom_write (h2.of_same w.ftab.same) _ _ _

/-- Linking the state and the three calls (`bzlib.c:170-179`), up to the first test of
`bzlib.c:181`. -/
theorem workspaces_step (hd : Fn.default_bzalloc.Spec E (E.call "default_bzalloc"))
    (hl : 1 ≤ level.toNat ∧ level.toNat ≤ 9) (hs : StackRoom E o.state.memory 0)
    (w : o.Workspaces E c level s d l) (v f : Bits 32) :
    (step E (.bb42 s.ptr (Bits.ofBitVec level) v f d.ptr)).run o.state.memory =
      .ok (.jump (if o.arr1.target.isNone = true then .bb87 s.ptr d.ptr
        else .bb79 s.ptr (Bits.ofBitVec level) v f d.ptr), o.ftab.linked d 40) := by
  have z := sizes hl
  have hp := stream_prepared w.stream0 w.separate
  have hq := (slots_prepared (s := s) w.region).region
  have r1 := room_prepared (s := s) (d := d) hs
  have hp2 : StreamPre (o.arr1.linked d 24) s (full c) :=
    stream_state w.stream1 w.separate (by simp [encodePtr])
  have hq2 : Region (o.arr1.linked d 24) d 55768 := w.slots1.region.after_write _ _ _
  have r2 : StackRoom E (o.arr1.linked d 24) 0 :=
    stackRoom_write (r1.of_same w.arr1.same) _ _ _
  have hp3 : StreamPre (o.arr2.linked d 32) s (full c) :=
    stream_state w.stream2 w.separate (by simp [encodePtr])
  have hq3 : Region (o.arr2.linked d 32) d 55768 := w.slots2.region.after_write _ _ _
  have r3 : StackRoom E (o.arr2.linked d 32) 0 := stackRoom_write (r2.of_same w.arr2.same) _ _ _
  have hf := w.slots
  have hu : Usable (o.ftab.linked d 40) o.arr1.ptr := usable_write (target_usable w.space1) _ _ _
  have c1 := alloc_run hd r1 hp w.arr1
  have c2 := alloc_run hd r2 hp2 w.arr2
  have c3 := alloc_run hd r3 hp3 w.ftab
  have pre : (do
      let i43 ← gep d.ptr []
      storePtr s.ptr i43 8
      let i44 ← gep d.ptr [24]
      storePtr Ptr.null i44 8
      let i45 ← gep d.ptr [32]
      storePtr Ptr.null i45 8
      let i46 ← gep d.ptr [40]
      storePtr Ptr.null i46 8 : M Unit).run o.state.memory =
        .ok ((), prepared o.state.memory s d) := by
    have h0 := w.region
    simp (disch := first | (repeat apply Region.after_write); assumption | decide) only
      [run_bind, run_gep_zero, run_gep_field, run_store_ptr_field]
    rfl
  have e : bb42 E s.ptr (Bits.ofBitVec level) v f d.ptr = (do
      (do
        let i43 ← gep d.ptr []
        storePtr s.ptr i43 8
        let i44 ← gep d.ptr [24]
        storePtr Ptr.null i44 8
        let i45 ← gep d.ptr [32]
        storePtr Ptr.null i45 8
        let i46 ← gep d.ptr [40]
        storePtr Ptr.null i46 8 : M Unit)
      let i47 ← mul true false (Bits.ofBitVec (100000 : BitVec 32)) (Bits.ofBitVec level)
      let i49 ← loadPtr (← gep s.ptr [56]) 8
      let i51 ← loadPtr (← gep s.ptr [72]) 8
      let i53 ← mul false false (i47.signExtend 64) (Bits.ofBitVec (4 : BitVec 64))
      let i55 ← callInd E i49 [.ptr i51, .int 32 (i53.setWidth 32),
        .int 32 (Bits.ofBitVec (1 : BitVec 32))] >>= Val.asPtr
      storePtr i55 (← gep d.ptr [24]) 8
      let i59 ← loadPtr (← gep s.ptr [56]) 8
      let i61 ← loadPtr (← gep s.ptr [72]) 8
      let i62 ← add true false i47 (Bits.ofBitVec (34 : BitVec 32))
      let i64 ← mul false false (i62.signExtend 64) (Bits.ofBitVec (4 : BitVec 64))
      let i66 ← callInd E i59 [.ptr i61, .int 32 (i64.setWidth 32),
        .int 32 (Bits.ofBitVec (1 : BitVec 32))] >>= Val.asPtr
      storePtr i66 (← gep d.ptr [32]) 8
      let i70 ← loadPtr (← gep s.ptr [56]) 8
      let i72 ← loadPtr (← gep s.ptr [72]) 8
      let i73 ← callInd E i70 [.ptr i72, .int 32 (Bits.ofBitVec (262148 : BitVec 32)),
        .int 32 (Bits.ofBitVec (1 : BitVec 32))] >>= Val.asPtr
      storePtr i73 (← gep d.ptr [40]) 8
      let i77 ← loadPtr (← gep d.ptr [24]) 8
      let i78 ← ptrEq E i77 Ptr.null
      if (← i78.branch) then pure (.jump (.bb87 s.ptr d.ptr))
      else pure (.jump (.bb79 s.ptr (Bits.ofBitVec level) v f d.ptr))) := by
    simp only [bb42, bind_assoc]
  have mulRun (m : Mem) := run_mul (m := m) (nsw := true) (nuw := false) (a := (100000 : BitVec 32))
    (b := level) (fun _ => Bool.eq_false_iff.mp z.mul) (by simp)
  have addRun (m : Mem) := run_add_nsw (m := m) (a := (100000 : BitVec 32) * level)
    (b := (34 : BitVec 32)) (Bool.eq_false_iff.mp z.add)
  simp only [step, e]
  rw [run_bind, pre]
  simp only [run_bind, mulRun, bits_simp, run_mul_plain, z.arr1,
    run_gep_field hp.region (i := 56) (by decide), run_gep_field hp.region (i := 72) (by decide),
    run_load_field hp.region (i := 56) (by decide) (by decide) hp.alloc,
    run_load_field hp.region (i := 72) (by decide) (by decide) hp.context]
  simp only [full, callbackPtr, Option.elim, c1, Val.run_asPtr,
    run_gep_field w.slots1.region (i := 24) (by decide),
    run_store_ptr_field w.slots1.region (i := 24) (by decide) (by decide), Int.reduceToNat]
  simp only [linked_eq, addRun, bits_simp, run_mul_plain, z.arr2,
    run_gep_field hp2.region (i := 56) (by decide), run_gep_field hp2.region (i := 72) (by decide),
    run_load_field hp2.region (i := 56) (by decide) (by decide) hp2.alloc,
    run_load_field hp2.region (i := 72) (by decide) (by decide) hp2.context]
  simp only [full, callbackPtr, Option.elim, c2, Val.run_asPtr,
    run_gep_field w.slots2.region (i := 32) (by decide),
    run_store_ptr_field w.slots2.region (i := 32) (by decide) (by decide), Int.reduceToNat]
  simp only [linked_eq,
    run_gep_field hp3.region (i := 56) (by decide), run_gep_field hp3.region (i := 72) (by decide),
    run_load_field hp3.region (i := 56) (by decide) (by decide) hp3.alloc,
    run_load_field hp3.region (i := 72) (by decide) (by decide) hp3.context]
  simp only [full, callbackPtr, Option.elim, c3, Val.run_asPtr,
    run_gep_field w.slots3.region (i := 40) (by decide),
    run_store_ptr_field w.slots3.region (i := 40) (by decide) (by decide), Int.reduceToNat]
  simp only [linked_eq, run_gep_field hf.region (i := 24) (by decide),
    run_load_field hf.region (i := 24) (by decide) (by decide) hf.arr1,
    run_ptrEq hu (usable_null _), Bits.run_branch, ptr_null_iff]
  split <;> rfl

/-- The other two tests of `bzlib.c:181`: the success block, or the frees. -/
theorem tests_end (w : o.Workspaces E c level s d l) (a2 v f : Bits 32) {n : Nat}
    {out : Bits 32 × Mem}
    (t : Ends E n (if o.complete = true then .bb132 s.ptr a2 v f d.ptr else .bb87 s.ptr d.ptr)
      (o.ftab.linked d 40) out) :
    Ends E (n + 2) (if o.arr1.target.isNone = true then .bb87 s.ptr d.ptr
      else .bb79 s.ptr a2 v f d.ptr) (o.ftab.linked d 40) out := by
  have hf := w.slots
  have u2 : Usable (o.ftab.linked d 40) o.arr2.ptr := usable_write (target_usable w.space2) _ _ _
  have u3 : Usable (o.ftab.linked d 40) o.ftab.ptr := usable_write (target_usable w.space3) _ _ _
  have b79 : (step E (.bb79 s.ptr a2 v f d.ptr)).run (o.ftab.linked d 40) =
      .ok (.jump (if o.arr2.target.isNone = true then .bb87 s.ptr d.ptr
        else .bb83 s.ptr a2 v f d.ptr), o.ftab.linked d 40) := by
    simp only [step, bb79, run_bind, run_gep_field hf.region (i := 32) (by decide),
      run_load_field hf.region (i := 32) (by decide) (by decide) hf.arr2,
      run_ptrEq u2 (usable_null _), Bits.run_branch, ptr_null_iff]
    split <;> rfl
  have b83 : (step E (.bb83 s.ptr a2 v f d.ptr)).run (o.ftab.linked d 40) =
      .ok (.jump (if o.ftab.target.isNone = true then .bb87 s.ptr d.ptr
        else .bb132 s.ptr a2 v f d.ptr), o.ftab.linked d 40) := by
    simp only [step, bb83, run_bind, run_gep_field hf.region (i := 40) (by decide),
      run_load_field hf.region (i := 40) (by decide) (by decide) hf.ftab,
      run_ptrEq u3 (usable_null _), Bits.run_branch, ptr_null_iff]
    split <;> rfl
  unfold Outcome.complete at t
  cases h1 : o.arr1.target with
  | none =>
    simp only [h1, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at t
    exact t.mono (by omega)
  | some p1 =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    cases h2 : o.arr2.target with
    | none =>
      simp only [h2, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at t
      rw [h2] at b79
      exact (Ends.jump b79 t).mono (by omega)
    | some p2 =>
      rw [h2] at b79
      refine Ends.jump b79 (Ends.jump b83 ?_)
      cases h3 : o.ftab.target with
      | none =>
        simpa only [h3, Option.isSome_none, Option.isNone_none, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
          using t
      | some p3 =>
        simpa only [h1, h2, h3, Option.isSome_some, Bool.and_true, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte] using t

end workspaces

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
