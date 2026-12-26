import fn.BZ2_bzCompressInit.Workspaces

/-!
# Compressor initializer: the failure path and the success block

`frees_end` runs the guarded frees (`bzlib.c:181-187`), one for each workspace that was allocated
and one for the state. `success_step` runs the stores of `bzlib.c:189-209`, with `init_RL` and
`prepare_new_block` through their contracts.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State init)
open BZ2_bzDecompressInit (Address Region readPtr write Callbacks StreamPre run_gep_field
  run_load_field run_store_ptr_field run_store_int_field stackRoom_write usable_write callbackPtr)

/-! ## The frees -/

section frees
variable {E : Env} {c : Callbacks} {s d : Address} {o : Outcome}

theorem Outcome.Releases.usable {m : Mem} {p : Address} (h : o.Releases E c m p) :
    Usable m p.ptr :=
  callExt_args h (.ptr p.ptr) (by simp)

theorem release_usable {m : Mem} {r : Allocation}
    (h : ∀ p, r.target = some p → o.Releases E c m p) : Usable m r.ptr := by
  cases hr : r.target with
  | none => simp only [Allocation.ptr, hr, Option.elim]; exact usable_null m
  | some p => simp only [Allocation.ptr, hr, Option.elim]; exact (h p hr).usable

theorem ne_null_iff (r : Allocation) : (r.ptr != Ptr.null) = r.target.isSome := by
  cases h : r.target <;> simp [Allocation.ptr, h, Address.ptr]

/-- A guard and the free it guards, as two blocks or one: `guard` tests the pointer `r.ptr` and
`free` calls the callback with it. -/
theorem guarded {m : Mem} {r : Allocation} {guard free next : Label} {n : Nat}
    {out : Bits 32 × Mem}
    (hg : (step E guard).run m = .ok (.jump (if r.target.isSome = true then free else next), m))
    (hf : ∀ p, r.target = some p →
      (step E free).run m = .ok (.jump next, o.free (owner p) m))
    (t : Ends E n next (o.release r.target m) out) : Ends E (n + 2) guard m out := by
  cases hr : r.target with
  | none =>
    rw [hr] at hg t
    exact (Ends.jump hg t).mono (by omega)
  | some p =>
    rw [hr] at hg t
    exact Ends.jump hg (Ends.jump (hf p hr) t)

/-- The failure path returns `BZ_MEM_ERROR` with everything obtained given back. -/
theorem frees_end {a1 : Ptr} (h0 : StreamPre (o.ftab.linked d 40) s (full c))
    (hq : Region (o.ftab.linked d 40) d 55768)
    (h1 : readPtr (o.ftab.linked d 40) d 24 = some a1) (e1 : a1 = o.arr1.ptr)
    (f : o.Frees E c s d) :
    Ends E 9 (.bb87 s.ptr d.ptr) (o.ftab.linked d 40)
      (Bits.ofBitVec (BitVec.ofInt 32 (-3)), o.freed d) := by
  subst e1
  refine guarded (o := o) (r := o.arr1) (free := .bb91 s.ptr d.ptr) (next := .bb99 s.ptr d.ptr)
    ?_ ?_ (guarded (o := o) (r := o.arr2) (free := .bb103 s.ptr d.ptr)
      (next := .bb111 s.ptr d.ptr) ?_ ?_ (guarded (o := o) (r := o.ftab)
        (free := .bb115 s.ptr d.ptr) (next := .bb123 s.ptr d.ptr) ?_ ?_
          (Ends.jump (l' := .bb125 s.ptr d.ptr) (m' := o.freed3 d) ?_
            (Ends.jump ?_ (ends_exit E (o.freed d) _)))))
  · simp only [step, bb87, run_bind, run_gep_field hq (i := 24) (by decide),
      run_load_field hq (i := 24) (by decide) (by decide) h1,
      run_ptrNe (release_usable f.arr1) (usable_null _), Bits.run_branch, ne_null_iff]
    split <;> rfl
  · intro p hp
    have hr : (callInd E (.fn (freeName c)) [.ptr c.context, .ptr o.arr1.ptr]).run
        (o.ftab.linked d 40) = .ok (.void, o.free (owner p) (o.ftab.linked d 40)) := by
      rw [show o.arr1.ptr = p.ptr by simp only [Allocation.ptr, hp, Option.elim]]
      exact f.arr1 p hp
    simp only [step, bb91, run_bind, run_gep_field hq (i := 24) (by decide),
      run_load_field hq (i := 24) (by decide) (by decide) h1,
      run_gep_field h0.region (i := 64) (by decide), run_gep_field h0.region (i := 72) (by decide),
      run_load_field h0.region (i := 64) (by decide) (by decide) h0.free,
      run_load_field h0.region (i := 72) (by decide) (by decide) h0.context]
    simp only [full, callbackPtr, Option.elim, hr]
    rfl
  · change (step E (.bb99 s.ptr d.ptr)).run (o.freed1 d) = .ok (.jump _, o.freed1 d)
    simp only [step, bb99, run_bind, run_gep_field f.region1 (i := 32) (by decide),
      run_load_field f.region1 (i := 32) (by decide) (by decide) f.slot2,
      run_ptrNe (release_usable f.arr2) (usable_null _), Bits.run_branch, ne_null_iff]
    split <;> rfl
  · intro p hp
    change (step E (.bb103 s.ptr d.ptr)).run (o.freed1 d) = .ok (.jump _, o.free _ (o.freed1 d))
    have hr : (callInd E (.fn (freeName c)) [.ptr c.context, .ptr o.arr2.ptr]).run
        (o.freed1 d) = .ok (.void, o.free (owner p) (o.freed1 d)) := by
      rw [show o.arr2.ptr = p.ptr by simp only [Allocation.ptr, hp, Option.elim]]
      exact f.arr2 p hp
    have h := f.stream1
    simp only [step, bb103, run_bind, run_gep_field f.region1 (i := 32) (by decide),
      run_load_field f.region1 (i := 32) (by decide) (by decide) f.slot2,
      run_gep_field h.region (i := 64) (by decide), run_gep_field h.region (i := 72) (by decide),
      run_load_field h.region (i := 64) (by decide) (by decide) h.free,
      run_load_field h.region (i := 72) (by decide) (by decide) h.context]
    simp only [full, callbackPtr, Option.elim, hr]
    rfl
  · change (step E (.bb111 s.ptr d.ptr)).run (o.freed2 d) = .ok (.jump _, o.freed2 d)
    simp only [step, bb111, run_bind, run_gep_field f.region2 (i := 40) (by decide),
      run_load_field f.region2 (i := 40) (by decide) (by decide) f.slot3,
      run_ptrNe (release_usable f.ftab) (usable_null _), Bits.run_branch, ne_null_iff]
    split <;> rfl
  · intro p hp
    change (step E (.bb115 s.ptr d.ptr)).run (o.freed2 d) = .ok (.jump _, o.free _ (o.freed2 d))
    have hr : (callInd E (.fn (freeName c)) [.ptr c.context, .ptr o.ftab.ptr]).run
        (o.freed2 d) = .ok (.void, o.free (owner p) (o.freed2 d)) := by
      rw [show o.ftab.ptr = p.ptr by simp only [Allocation.ptr, hp, Option.elim]]
      exact f.ftab p hp
    have h := f.stream2
    simp only [step, bb115, run_bind, run_gep_field f.region2 (i := 40) (by decide),
      run_load_field f.region2 (i := 40) (by decide) (by decide) f.slot3,
      run_gep_field h.region (i := 64) (by decide), run_gep_field h.region (i := 72) (by decide),
      run_load_field h.region (i := 64) (by decide) (by decide) h.free,
      run_load_field h.region (i := 72) (by decide) (by decide) h.context]
    simp only [full, callbackPtr, Option.elim, hr]
    rfl
  · change (step E (.bb123 s.ptr d.ptr)).run (o.freed3 d) = _
    have hn : (d.ptr != Ptr.null) = true := by simp [Address.ptr]
    simp only [step, bb123, run_bind, run_ptrNe f.state.usable (usable_null _), hn,
      Bits.run_branch, ↓reduceIte, run_pure]
  · have hr : (callInd E (.fn (freeName c)) [.ptr c.context, .ptr d.ptr]).run
        (o.freed3 d) = .ok (.void, o.freed d) := f.state
    have h := f.stream3
    simp only [step, bb125, run_bind,
      run_gep_field h.region (i := 64) (by decide), run_gep_field h.region (i := 72) (by decide),
      run_load_field h.region (i := 64) (by decide) (by decide) h.free,
      run_load_field h.region (i := 72) (by decide) (by decide) h.context]
    simp only [full, callbackPtr, Option.elim, hr]
    rfl

end frees

/-! ## The success block -/

/-- The Oracle's state after a successful Init. -/
def firstState (level wf : BitVec 32) : State where
  level := level.toNat
  workFactor := if wf.toNat == 0 then 30 else wf.toNat

theorem chosen_eq (wf : BitVec 32) :
    chosen wf = BitVec.ofNat 32 (if wf.toNat == 0 then 30 else wf.toNat) := by
  unfold chosen
  by_cases h : wf = 0
  · subst h; rfl
  · have hn : wf.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
    simp only [beq_iff_eq, h, hn, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Stores between the slots, and after them, leave them as they were. -/
theorem slots_fields {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3)
    {i : Nat} {bs : List Byte} (hi : 8 ≤ i ∧ i + bs.length ≤ 24 ∨ 48 ≤ i) :
    Slots (write m d i bs) s d a1 a2 a3 where
  region := h.region.after_write _ _ _
  back := readPtr_write_apart h.region (by decide) (by omega) h.back
  arr1 := readPtr_write_apart h.region (by decide) (by omega) h.arr1
  arr2 := readPtr_write_apart h.region (by decide) (by omega) h.arr2
  ftab := readPtr_write_apart h.region (by decide) (by omega) h.ftab

theorem slots_stateFields {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3)
    (v : BitVec 32) (st : State) : Slots (stateFields m d v st) s d a1 a2 a3 := by
  unfold stateFields
  repeat refine slots_fields ?_ (by simp [encode])
  exact h

theorem fields_run {level : BitVec 32} (hl : 1 ≤ level.toNat ∧ level.toNat ≤ 9) {m : Mem}
    {d : Address} (hq : Region m d 55768) (v wf : BitVec 32) :
    (do
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep d.ptr [660]) 4
      store (Bits.ofBitVec (2 : BitVec 32)) (← gep d.ptr [12]) 4
      store (Bits.ofBitVec (2 : BitVec 32)) (← gep d.ptr [8]) 8
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep d.ptr [652]) 4
      store (Bits.ofBitVec level) (← gep d.ptr [664]) 8
      let i138 ← mul true false (Bits.ofBitVec (100000 : BitVec 32)) (Bits.ofBitVec level)
      let i139 ← sub true false i138 (Bits.ofBitVec (19 : BitVec 32))
      store i139 (← gep d.ptr [112]) 8
      store (Bits.ofBitVec v) (← gep d.ptr [656]) 8
      store (Bits.ofBitVec (chosen wf)) (← gep d.ptr [88]) 8 : M Unit).run m =
      .ok ((), stateFields m d v (firstState level wf)) := by
  have z := sizes hl
  have ha := hq.1
  have mulRun (m : Mem) := run_mul (m := m) (nsw := true) (nuw := false) (a := (100000 : BitVec 32))
    (b := level) (fun _ => Bool.eq_false_iff.mp z.mul) (by simp)
  have subRun (m : Mem) := run_sub_nsw (m := m) (a := (100000 : BitVec 32) * level)
    (b := (19 : BitVec 32)) (Bool.eq_false_iff.mp z.sub)
  simp (disch := first | (repeat apply Region.after_write); assumption | decide | omega) only
    [run_bind, mulRun, subRun, run_gep_field, run_store_int_field]
  simp only [Int.reduceToNat, stateFields, firstState, z.limit, chosen_eq, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rfl

theorem aliases_run {m : Mem} {s d : Address} {a1 a2 a3 : Ptr} (h : Slots m s d a1 a2 a3) :
    (do
      let i144 ← loadPtr (← gep d.ptr [32]) 8
      storePtr i144 (← gep d.ptr [64]) 8
      let i148 ← loadPtr (← gep d.ptr [24]) 8
      storePtr i148 (← gep d.ptr [72]) 8
      storePtr Ptr.null (← gep d.ptr [80]) 8
      let i153 ← loadPtr (← gep d.ptr [24]) 8
      storePtr i153 (← gep d.ptr [56]) 8 : M Unit).run m = .ok ((), aliases m d a1 a2) := by
  have h1 := slots_fields h (i := 64) (bs := encodePtr a2) (by omega)
  have h2 := slots_fields h1 (i := 72) (bs := encodePtr a1) (by omega)
  have h3 := slots_fields h2 (i := 80) (bs := encodePtr .null) (by omega)
  simp only [run_bind, run_gep_field h.region (i := 32) (by decide),
    run_load_field h.region (i := 32) (by decide) (by decide) h.arr2,
    run_gep_field h.region (i := 64) (by decide),
    run_store_ptr_field h.region (i := 64) (by decide) (by decide), Int.reduceToNat,
    run_gep_field h1.region (i := 24) (by decide),
    run_load_field h1.region (i := 24) (by decide) (by decide) h1.arr1,
    run_gep_field h1.region (i := 72) (by decide),
    run_store_ptr_field h1.region (i := 72) (by decide) (by decide),
    run_gep_field h2.region (i := 80) (by decide),
    run_store_ptr_field h2.region (i := 80) (by decide) (by decide),
    run_gep_field h3.region (i := 24) (by decide),
    run_load_field h3.region (i := 24) (by decide) (by decide) h3.arr1,
    run_gep_field h3.region (i := 56) (by decide),
    run_store_ptr_field h3.region (i := 56) (by decide) (by decide)]
  rfl

theorem attached_run {m : Mem} {s d : Address} (h : Region m s 80) :
    (do
      storePtr d.ptr (← gep s.ptr [48]) 8
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [12]) 4
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [16]) 8
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [36]) 4
      store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [40]) 8 : M Unit).run m =
      .ok ((), attached m s d) := by
  have ha := h.1
  simp (disch := first | (repeat apply Region.after_write); assumption | decide | omega) only
    [run_bind, run_gep_field, run_store_ptr_field, run_store_int_field]
  rfl

theorem region_stateFields {m : Mem} {a d : Address} {n : Nat} (h : Region m a n)
    (v : BitVec 32) (st : State) : Region (stateFields m d v st) a n := by
  unfold stateFields
  repeat apply Region.after_write
  exact h

theorem region_aliases {m : Mem} {a d : Address} {n : Nat} (h : Region m a n) (a1 a2 : Ptr) :
    Region (aliases m d a1 a2) a n := by
  unfold aliases
  repeat apply Region.after_write
  exact h

theorem region_attached {m : Mem} {a s d : Address} {n : Nat} (h : Region m a n) :
    Region (attached m s d) a n := by
  unfold attached
  repeat apply Region.after_write
  exact h

theorem room_fields {E : Env} {m : Mem} {s d : Address} (h : StackRoom E m 0) (v : BitVec 32)
    (st : State) (a1 a2 : Ptr) :
    StackRoom E (attached (aliases (stateFields m d v st) d a1 a2) s d) 0 := by
  unfold attached aliases stateFields
  dsimp only
  iterate 17 refine stackRoom_write ?_ _ _ _
  exact h

/-- A field of the state that only the state's own integer stores write. -/
theorem field_kept {m : Mem} {s d : Address} (hq : Region m d 55768)
    (hs : Separate s 80 d 55768) (a1 a2 : Ptr) {i : Nat} (hi : i + 4 ≤ 668)
    (hi' : i + 4 ≤ 56 ∨ 88 ≤ i) :
    field (attached (aliases m d a1 a2) s d) d i 4 = field m d i 4 := by
  unfold Separate at hs
  unfold attached aliases
  dsimp only
  iterate 9 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by omega)
    (by simp only [encodePtr_length, bsW.encode32_length]; omega)]

/-- The success block: the exact memory, with the Oracle's first state in it. -/
theorem success_step {E : Env} (hi : Fn.init_RL.Spec E (E.call "init_RL"))
    (hn : Fn.prepare_new_block.Spec E (E.call "prepare_new_block")) {level : BitVec 32}
    (hl : 1 ≤ level.toNat ∧ level.toNat ≤ 9) {m : Mem} {s d : Address} {a1 a2 a3 : Ptr}
    (hs : StackRoom E m 0) (hg : Region m s 80) (hd : Separate s 80 d 55768)
    (h : Slots m s d a1 a2 a3) (v wf : BitVec 32) :
    (step E (.bb132 s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf))
      d.ptr)).run m = .ok (.jump (.bb161 (Bits.ofBitVec (0 : BitVec 32))),
        initialized m s d a1 a2 v (firstState level wf)) := by
  have p1 := fields_run hl h.region v wf
  have h1 := slots_stateFields h v (firstState level wf)
  have p2 := aliases_run h1
  have hg2 := region_aliases (d := d) (region_stateFields (d := d) hg v (firstState level wf)) a1 a2
  have p3 := attached_run (d := d) hg2
  have r3 := room_fields (s := s) (d := d) hs v (firstState level wf) a1 a2
  have hq3 := region_attached (s := s) (d := d) (region_aliases (d := d) h1.region a1 a2)
  have f3 : field (attached (aliases (stateFields m d v (firstState level wf)) d a1 a2) s d)
      d 660 4 = some (encode 32 (0 : BitVec 32)) := by
    rw [field_kept h1.region hd a1 a2 (by decide) (by decide)]
    have hq := h.region
    unfold stateFields
    dsimp only
    iterate 7 rw [field_write_other (by (repeat apply Region.after_write); exact hq) (by decide)
      (by simp only [bsW.encode32_length]; omega)]
    exact field_write_int hq (by decide) _
  have e : bb132 E s.ptr (Bits.ofBitVec level) (Bits.ofBitVec v) (Bits.ofBitVec (chosen wf)) d.ptr =
      (do
        (do
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep d.ptr [660]) 4
          store (Bits.ofBitVec (2 : BitVec 32)) (← gep d.ptr [12]) 4
          store (Bits.ofBitVec (2 : BitVec 32)) (← gep d.ptr [8]) 8
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep d.ptr [652]) 4
          store (Bits.ofBitVec level) (← gep d.ptr [664]) 8
          let i138 ← mul true false (Bits.ofBitVec (100000 : BitVec 32)) (Bits.ofBitVec level)
          let i139 ← sub true false i138 (Bits.ofBitVec (19 : BitVec 32))
          store i139 (← gep d.ptr [112]) 8
          store (Bits.ofBitVec v) (← gep d.ptr [656]) 8
          store (Bits.ofBitVec (chosen wf)) (← gep d.ptr [88]) 8 : M Unit)
        (do
          let i144 ← loadPtr (← gep d.ptr [32]) 8
          storePtr i144 (← gep d.ptr [64]) 8
          let i148 ← loadPtr (← gep d.ptr [24]) 8
          storePtr i148 (← gep d.ptr [72]) 8
          storePtr Ptr.null (← gep d.ptr [80]) 8
          let i153 ← loadPtr (← gep d.ptr [24]) 8
          storePtr i153 (← gep d.ptr [56]) 8 : M Unit)
        (do
          storePtr d.ptr (← gep s.ptr [48]) 8
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [12]) 4
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [16]) 8
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [36]) 4
          store (Bits.ofBitVec (0 : BitVec 32)) (← gep s.ptr [40]) 8 : M Unit)
        let _ ← E.call "init_RL" [.ptr d.ptr]
        let _ ← E.call "prepare_new_block" [.ptr d.ptr]
        pure (.jump (.bb161 (Bits.ofBitVec (0 : BitVec 32))))) := by
    simp only [bb132, bind_assoc]
  unfold initialized
  generalize attached (aliases (stateFields m d v (firstState level wf)) d a1 a2) s d = w
    at p3 r3 hq3 f3 ⊢
  -- `init_RL`
  obtain ⟨obj, ho, hlive, hw, hsize⟩ := hq3.2
  have hy : Fn.init_RL.Hyps w d.block d.offset obj := ⟨ho, hlive, hw, hq3.1, by omega⟩
  obtain ⟨x, w1, hrun1, hpost1⟩ := hi [.ptr d.ptr] w r3 ⟨d.block, d.offset, obj, rfl, hy⟩
  obtain ⟨-, rfl⟩ := hpost1 d.block d.offset obj rfl hy
  have ew : init_RL.after w d.block d.offset obj = runFields w d (firstState level wf) :=
    init_RL_after ho
  rw [ew] at hrun1
  -- `prepare_new_block`
  have hq4 : Region (runFields w d (firstState level wf)) d 55768 :=
    (hq3.after_write _ _ _).after_write _ _ _
  have r4 : StackRoom E (runFields w d (firstState level wf)) 0 :=
    stackRoom_write (stackRoom_write r3 _ _ _) _ _ _
  have f4 : field (runFields w d (firstState level wf)) d 660 4 =
      some (encode 32 (0 : BitVec 32)) := by
    unfold runFields
    dsimp only
    rw [field_write_other (hq3.after_write _ _ _) (by decide)
      (by simp only [bsW.encode32_length]; omega), field_write_other hq3 (by decide)
      (by simp only [bsW.encode32_length]; omega), f3]
  generalize runFields w d (firstState level wf) = w2 at hrun1 hq4 r4 f4 ⊢
  obtain ⟨obj2, ho2, hlive2, hw2, hsize2⟩ := hq4.2
  have hb : readBytes obj2.bytes (d.offset + 660) 4 = encode 32 (0 : BitVec 32) := by
    simpa only [field, ho2, Option.map_some, Option.some.injEq] using f4
  have hy2 : Fn.prepare_new_block.Hyps w2 d.block d.offset obj2
      { firstState level wf with blockNo := 0 } :=
    ⟨ho2, hlive2, hw2, hq4.1, by omega, hb, show 0 + 1 < 2 ^ 31 by decide⟩
  obtain ⟨y, w3, hrun2, hpost2⟩ := hn [.ptr d.ptr] w2 r4 ⟨d.block, d.offset, obj2, _, rfl, hy2⟩
  obtain ⟨-, rfl⟩ := hpost2 d.block d.offset obj2 _ rfl hy2
  have em : prepare_new_block.after w2 d.block d.offset obj2
      (State.prepareNewBlock { firstState level wf with blockNo := 0 }) =
      w2.modify d.block fun o =>
        { o with bytes := prepare_new_block.est o.bytes d.offset (firstState level wf) } := by
    have hlt := bsW.lt_size_of_get? ho2
    have hget : w2[d.block] = obj2 := by simpa [hlt] using ho2
    apply Array.ext
    · simp [prepare_new_block.after]
    · intro i h1 h2
      simp only [prepare_new_block.after, Array.set!, Array.getElem_modify,
        Array.getElem_setIfInBounds (show i < w2.size by simpa using h2)]
      by_cases hi : d.block = i
      · subst hi
        simp only [↓reduceIte, hget]
        rfl
      · simp only [hi, ↓reduceIte]
  rw [em] at hrun2
  simp only [step, e]
  rw [run_bind, p1]
  dsimp only
  rw [run_bind, p2]
  dsimp only
  rw [run_bind, p3]
  dsimp only
  rw [run_bind, hrun1]
  dsimp only
  rw [run_bind, hrun2]
  rfl

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
