import fn.BZ2_bzCompressEnd.Lifted
import fn.BZ2_bzCompressEnd.Spec
import fn.BZ2_bzCompressEnd.CmpDeadPtr
import Bzip2.Bridge.Proofs.Ops

/-!
# Verification of `BZ2_bzCompressEnd`

The lifted error paths return `BZ_PARAM_ERROR` without a store or a callback
(`bzlib.c:471-474`). On success the proof follows the three guarded frees, the state free,
and the store of null (`bzlib.c:476-483`). With the four allocations from successful Init,
the resulting live allocation count is the one computed by `Compress.close`.

The theorems above the last section hold in every `Env`, whatever `E.quirks` is. The last section
is about the owner check on a dead owner (`CmpDeadPtr.lean`), and its two theorems assume the
quirk `cmpDeadPtr`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State close)

private theorem run_loadPtr {m : Mem} {obj : Obj} {b off : Nat} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj off p) :
    (loadPtr (.mem b off) 8).run m = .ok (p, m) := by
  have hsize : (off : Int) + 8 ≤ obj.bytes.size := by exact_mod_cast h.fits
  have halign : (off : Int) % 8 = 0 := by exact_mod_cast h.aligned
  exact Bzip2.Bridge.run_loadPtr hobj h.live (by omega) hsize halign
    (by simpa only [Int.toNat_natCast] using h.value)

private theorem gep_field {m : Mem} {obj : Obj} {b off : Nat} {field : Int}
    (hobj : m[b]? = some obj) (h : Slot obj (off + field.toNat)) (hd : 0 ≤ field) :
    (gep (.mem b off) [field]).run m =
      .ok (.mem b ((off + field.toNat : Nat) : Int), m) := by
  have hs := h.fits
  rw [run_gep hobj h.live (by simp [inbounds]; omega)]
  simp [Int.toNat_of_nonneg hd]

private theorem gep_base {m : Mem} {obj : Obj} {b off : Nat} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj off p) :
    (gep (.mem b off) []).run m = .ok (.mem b off, m) := by
  have hs := h.fits
  rw [run_gep hobj h.live (by simp [inbounds]; omega)]
  simp

private theorem modify_at {m : Mem} {b : Nat} {obj : Obj}
    (h : m[b]? = some obj) (f : Obj → Obj) :
    m.modify b f = m.set! b (f obj) := by
  obtain ⟨hb, ho⟩ := Array.getElem?_eq_some_iff.mp h
  apply Array.toList_inj.mp
  simp [Array.set!, Array.setIfInBounds, hb, List.modify_eq_set, ho]

private theorem store_state_null {m : Mem} {d : Layout} {obj : Obj}
    (hobj : m[d.stream.block]? = some obj) (hw : obj.writable = true)
    (h : Slot obj (d.stream.offset + 48)) :
    (storePtr .null (.mem d.stream.block ((d.stream.offset + 48 : Nat) : Int)) 8).run m =
      .ok ((), d.clearState m) := by
  have hs := h.fits
  have ha : ((d.stream.offset + 48 : Nat) : Int) % 8 = 0 := by exact_mod_cast h.aligned
  rw [storePtr, run_storeBytes hobj h.live hw (by omega) (by simp [encodePtr]; omega) ha]
  rw [Int.toNat_natCast, Layout.clearState, modify_at hobj]

/-- Each parameter error returns `BZ_PARAM_ERROR` and preserves memory. -/
theorem BZ2_bzCompressEnd_param_error (E : Env) {m : Mem} {arg : Ptr}
    (h : BadParameter m arg) (_hs : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 4) arg).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | nullStream =>
    simp only [lifted, run_step_succ, step, bb, bb57, run_bind,
      run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, bits_simp, Bits.run_branch, ↓reduceIte, run_pure]
  | nullState ho hp =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb57, run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m), run_ptrEq (usable_null m) (usable_null m),
      bits_simp, Bits.run_branch, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, BEq.rfl]
  | wrongOwner ho hp hs hb hu hne =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, bb57, run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m),
      run_ptrEq (usable_mem hs hb.live) (usable_null m),
      run_ptrNe hu (usable_mem ho hp.live),
      bits_simp, Bits.run_branch, beq_iff_eq, bne_iff_ne, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_base hs hb, run_loadPtr hs hb, ite_eq_left hne]

/-- Block steps consumed by a guarded free. -/
private def freeSteps (target : Option Address) : Nat := if target.isSome then 2 else 1

section Blocks

variable {E : Env} {s : AllocatorState} {a : Allocator} {d : Layout} (fuel : Nat)

private theorem run_arr1 {target : Option Address}
    (hp : ReadsPtr s.memory d.state 24 (workspacePtr target))
    (hfree : ∀ p, target = some p → FreeSpec E d a s p) (hin : a.Represents s) :
    (Step.run (step E) (fuel + freeSteps target) (.bb13 d.arg d.state.ptr)).run s.memory =
      (Step.run (step E) fuel (.bb25 d.arg d.state.ptr)).run (a.release s target).memory ∧
    a.Represents (a.release s target) := by
  obtain ⟨obj, ho, hp⟩ := hp
  cases target with
  | none =>
    refine ⟨?_, hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb13, run_bind, run_pure,
      Allocator.release, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
      Address.ptr,
      run_ptrNe (usable_null s.memory) (usable_null s.memory), bits_simp, Bits.run_branch,
      bne_self_eq_false,gep_field (field := 24) ho hp.toSlot (by decide), run_loadPtr ho hp,
      workspacePtr]
  | some p =>
    have h := hfree p rfl
    obtain ⟨name, context, _, ⟨fo, hfo, hf⟩, ⟨co, hco, hc⟩, hcall⟩ := h.callback hin
    have hu : Usable s.memory (Address.ptr p) :=
      callExt_args hcall (.ptr (Address.ptr p)) (by simp)
    simp only [Address.ptr] at hcall hu
    refine ⟨?_, h.preserves hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb13, bb17, run_bind, run_pure,
      Layout.arg, Address.ptr, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, run_ptrNe hu (usable_null s.memory), bits_simp,
      Bits.run_branch, gep_field (field := 24) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_arr2 {target : Option Address}
    (hp : ReadsPtr s.memory d.state 32 (workspacePtr target))
    (hfree : ∀ p, target = some p → FreeSpec E d a s p) (hin : a.Represents s) :
    (Step.run (step E) (fuel + freeSteps target) (.bb25 d.arg d.state.ptr)).run s.memory =
      (Step.run (step E) fuel (.bb37 d.arg d.state.ptr)).run (a.release s target).memory ∧
    a.Represents (a.release s target) := by
  obtain ⟨obj, ho, hp⟩ := hp
  cases target with
  | none =>
    refine ⟨?_, hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb25, run_bind, run_pure,
      Allocator.release, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
      Address.ptr,
      run_ptrNe (usable_null s.memory) (usable_null s.memory), bits_simp, Bits.run_branch,
      bne_self_eq_false,gep_field (field := 32) ho hp.toSlot (by decide), run_loadPtr ho hp,
      workspacePtr]
  | some p =>
    have h := hfree p rfl
    obtain ⟨name, context, _, ⟨fo, hfo, hf⟩, ⟨co, hco, hc⟩, hcall⟩ := h.callback hin
    have hu : Usable s.memory (Address.ptr p) :=
      callExt_args hcall (.ptr (Address.ptr p)) (by simp)
    simp only [Address.ptr] at hcall hu
    refine ⟨?_, h.preserves hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb25, bb29, run_bind, run_pure,
      Layout.arg, Address.ptr, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, run_ptrNe hu (usable_null s.memory), bits_simp,
      Bits.run_branch, gep_field (field := 32) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_ftab {target : Option Address}
    (hp : ReadsPtr s.memory d.state 40 (workspacePtr target))
    (hfree : ∀ p, target = some p → FreeSpec E d a s p) (hin : a.Represents s) :
    (Step.run (step E) (fuel + freeSteps target) (.bb37 d.arg d.state.ptr)).run s.memory =
      (Step.run (step E) fuel (.bb49 d.arg)).run (a.release s target).memory ∧
    a.Represents (a.release s target) := by
  obtain ⟨obj, ho, hp⟩ := hp
  cases target with
  | none =>
    refine ⟨?_, hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb37, run_bind, run_pure,
      Allocator.release, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
      Address.ptr,
      run_ptrNe (usable_null s.memory) (usable_null s.memory), bits_simp, Bits.run_branch,
      bne_self_eq_false,gep_field (field := 40) ho hp.toSlot (by decide), run_loadPtr ho hp,
      workspacePtr]
  | some p =>
    have h := hfree p rfl
    obtain ⟨name, context, _, ⟨fo, hfo, hf⟩, ⟨co, hco, hc⟩, hcall⟩ := h.callback hin
    have hu : Usable s.memory (Address.ptr p) :=
      callExt_args hcall (.ptr (Address.ptr p)) (by simp)
    simp only [Address.ptr] at hcall hu
    refine ⟨?_, h.preserves hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb37, bb41, run_bind, run_pure,
      Layout.arg, Address.ptr, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, run_ptrNe hu (usable_null s.memory), bits_simp,
      Bits.run_branch, gep_field (field := 40) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_finish (hp : ReadsPtr s.memory d.stream 48 d.state.ptr)
    (hfree : FreeSpec E d a s d.state) (hin : a.Represents s)
    (hclear : ∃ obj, (a.release s (some d.state)).memory[d.stream.block]? = some obj ∧
      Slot obj (d.stream.offset + 48) ∧ obj.writable = true) :
    (Step.run (step E) (fuel + 2) (.bb49 d.arg)).run s.memory =
      .ok (0, d.clearState (a.release s (some d.state)).memory) := by
  obtain ⟨obj, ho, hp⟩ := hp
  obtain ⟨name, context, _, ⟨fo, hfo, hf⟩, ⟨co, hco, hc⟩, hcall⟩ := hfree.callback hin
  simp only [Address.ptr] at hcall
  obtain ⟨out, hout, hslot, hw⟩ := hclear
  simp only [run_step_succ, Int.reduceToNat, step, bb49, bb57, run_bind, run_pure,
    Layout.arg, Address.ptr, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
    gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc,
    gep_field (field := 48) ho hp.toSlot (by decide), run_loadPtr ho hp, callInd, hcall,
    gep_field (field := 48) hout hslot (by decide), store_state_null hout hw hslot]
  rfl

end Blocks

private theorem run_success (E : Env) {d : Layout} {a : Allocator} {s : AllocatorState}
    (h : ClosePre d a s) (hfree : TeardownSpec E d a s) (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run s.memory = .ok (0, (d.closedState a s).memory) ∧
      a.Represents (d.closedState a s) := by
  obtain ⟨obj, ho, hp⟩ := h.state
  obtain ⟨stateObj, hs, hb⟩ := h.back
  have hb' : PtrSlot stateObj d.state.offset d.arg := by simpa only [Nat.add_zero] using hb
  have hsteps (p : Option Address) : freeSteps p ≤ 2 := by cases p <;> simp [freeSteps]
  -- The three parameter checks and the final free and return take five blocks.
  let extra := fuel + 6 - (freeSteps d.arr1 + freeSteps d.arr2 + freeSteps d.ftab)
  have he : fuel + 11 =
      extra + 2 + freeSteps d.ftab + freeSteps d.arr2 + freeSteps d.arr1 + 1 + 1 + 1 := by
    dsimp [extra]
    have := hsteps d.arr1
    have := hsteps d.arr2
    have := hsteps d.ftab
    omega
  obtain ⟨r1, hr1⟩ := run_arr1
    (extra + 2 + freeSteps d.ftab + freeSteps d.arr2) h.arr1 hfree.arr1 hfree.initial
  obtain ⟨r2, hr2⟩ := run_arr2 (extra + 2 + freeSteps d.ftab) h.arr2 hfree.arr2 hr1
  obtain ⟨r3, hr3⟩ := run_ftab (extra + 2) h.ftab hfree.ftab hr2
  refine ⟨?_, hfree.clear (hfree.state.preserves hr3)⟩
  rw [he]
  simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, Layout.arg, Address.ptr,
    run_bind, run_pure, beq_iff_eq, reduceCtorEq, ↓reduceIte,
    gep_field (field := 48) ho hp.toSlot (by decide), run_loadPtr ho hp, gep_base hs hb',
    run_loadPtr hs hb', run_ptrEq (usable_mem ho hp.live) (usable_null s.memory),
    run_ptrEq (usable_mem hs hb'.live) (usable_null s.memory),
    run_ptrNe (usable_mem ho hp.live) (usable_mem ho hp.live), bits_simp, Bits.run_branch,
    bne_self_eq_false]
  exact r1.trans (r2.trans (r3.trans (run_finish extra h.finalState hfree.state hr3 h.clear)))

private theorem view_release {a : Allocator} {s : AllocatorState} {p : Address}
    (h : p ∈ s.owned) : (a.release s (some p)).view = s.view.give := by
  simp [Allocator.release, AllocatorState.view, Bzip2.Oracle.Stream.Alloc.give,
    List.length_erase_of_mem h]

private theorem view_close {E : Env} {a : Allocator} {s : AllocatorState} {d : Layout}
    (h : TeardownSpec E d a s) (hw : HasWorkspaces d) (state : State) :
    (d.closedState a s).view = close state s.view := by
  obtain ⟨arr1, h1⟩ := Option.isSome_iff_exists.mp hw.1
  obtain ⟨arr2, h2⟩ := Option.isSome_iff_exists.mp hw.2.1
  obtain ⟨ftab, h3⟩ := Option.isSome_iff_exists.mp hw.2.2
  have v1 : (d.afterArr1 a s).view = s.view.give := by
    simpa only [Layout.afterArr1, h1] using view_release (a := a) (h.arr1 arr1 h1).owned
  have v2 : (d.afterArr2 a s).view = (d.afterArr1 a s).view.give := by
    simpa only [Layout.afterArr2, h2] using view_release (a := a) (h.arr2 arr2 h2).owned
  have v3 : (d.afterFtab a s).view = (d.afterArr2 a s).view.give := by
    simpa only [Layout.afterFtab, h3] using view_release (a := a) (h.ftab ftab h3).owned
  change (d.afterFrees a s).view = close state s.view
  rw [Layout.afterFrees, view_release h.state.owned, v3, v2, v1]
  rfl

/-- The lift returns `BZ_OK` with the exact memory from the callback effects and null store.
With all three workspaces present, its new allocation state refines the Oracle. -/
theorem BZ2_bzCompressEnd_refines (E : Env) {d : Layout} {a : Allocator} {s : AllocatorState}
    (h : ClosePre d a s) (hfree : TeardownSpec E d a s) (_hs : StackRoom E s.memory 0)
    (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run s.memory = .ok (0, (d.closedState a s).memory) ∧
      a.Represents (d.closedState a s) ∧
      (HasWorkspaces d → ∀ state : State, (d.closedState a s).view = close state s.view) :=
  let ⟨run, represents⟩ := run_success E h hfree fuel
  ⟨run, represents, view_close hfree⟩

/-- Callers can use the contract at any fuel budget of at least eleven blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hf : 11 ≤ fuel) : Spec E (entry E fuel) := by
  constructor
  · intro m arg hs h
    have e := BZ2_bzCompressEnd_param_error E h hs (fuel - 4)
    rw [show fuel - 4 + 4 = fuel by omega] at e
    simp only [entry, Val.asPtr, run_bind, run_pure, e]
  · intro d a s hs h hfree
    obtain ⟨e, hpost⟩ := BZ2_bzCompressEnd_refines E h hfree hs (fuel - 11)
    rw [show fuel - 11 + 11 = fuel by omega] at e
    refine ⟨?_, hpost⟩
    simp only [entry, Val.asPtr, run_bind, run_pure, e]

/-! ## A dead owner, under the quirk `cmpDeadPtr`

Without the quirk the owner check (`bzlib.c:474`) of a copy whose original was freed is undefined
behaviour, and the strict theorems above ask for an owner that may be used. With
`E.quirks.cmpDeadPtr = true` it compares addresses, so there are two cases, one for each theorem:
the copy lives at another address than the original did, or, because the allocator reused the
original's memory, at the same one. -/

/-- **A dead owner at another address: `BZ_PARAM_ERROR`.** Under the quirk `cmpDeadPtr`, if the
owner the state holds points into an object whose lifetime ended and its address differs from the
stream's, the function returns `BZ_PARAM_ERROR` and leaves memory as it was (a comparison of two
different addresses, `bzlib.c:474`). The same call is undefined behaviour without the quirk
(`Example.lean`). -/
theorem BZ2_bzCompressEnd_param_error_dead_owner (E : Env) (hq : E.quirks.cmpDeadPtr = true)
    {m : Mem} {arg : Ptr} (h : BadParameterDead E m arg) (_hs : StackRoom E m 0) (fuel : Nat) :
    (lifted E (fuel + 4) arg).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | deadOwner ho hp hs hb hdead hdiff =>
    rename_i b off s stateOff obj stateObj owner
    obtain ⟨b', o', obj', rfl, hb', hlive⟩ := Ptr.dead_exists hdead
    have e1 : (Ptr.mem b' o').addr? E m = some (((E.addr m b' : Nat) : Int) + o') := by
      simp [Ptr.addr?, hb']
    have e2 : (Ptr.mem b off).addr? E m = some (((E.addr m b : Nat) : Int) + off) := by
      simp [Ptr.addr?, ho]
    have hne : (((E.addr m b' : Nat) : Int) + o') ≠ ((E.addr m b : Nat) : Int) + off := by
      intro hh
      apply hdiff
      rw [e1, e2, hh]
    have hsame : ptrSame E m (.mem b' o') (.mem b off) = false := by
      rw [ptrSame_dead_addr E hdead e1 e2]
      simp [hne]
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, bb57, run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m),
      run_ptrEq (usable_mem hs hb.live) (usable_null m),
      run_ptrNe_cmp (Comparable.of_quirk hq hb') (Comparable.of_usable (usable_mem ho hp.live)),
      hsame, Bool.not_false,
      bits_simp, Bits.run_branch, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_base hs hb, run_loadPtr hs hb]

/-- The teardown's last three effects, step by step, in the order of `Layout.released`: the
allocations it frees. -/
theorem owned_afterFrees (a : Allocator) (s : AllocatorState) (d : Layout) :
    (d.afterFrees a s).owned = d.released.foldl List.erase s.owned := by
  cases h1 : d.arr1 <;> cases h2 : d.arr2 <;> cases h3 : d.ftab <;>
    simp [Layout.afterFrees, Layout.afterFtab, Layout.afterArr2, Layout.afterArr1,
      Allocator.release, Layout.released, h1, h2, h3]

/-- The memory the callbacks leave: `bzfree` runs on the released allocations, in order. -/
theorem memory_afterFrees (a : Allocator) (s : AllocatorState) (d : Layout) :
    (d.afterFrees a s).memory = d.released.foldl (fun mem p => a.free p mem) s.memory := by
  cases h1 : d.arr1 <;> cases h2 : d.arr2 <;> cases h3 : d.ftab <;>
    simp [Layout.afterFrees, Layout.afterFtab, Layout.afterArr2, Layout.afterArr1,
      Allocator.release, Layout.released, h1, h2, h3]

private theorem run_success_dead (E : Env) (hq : E.quirks.cmpDeadPtr = true) {d : Layout}
    {a : Allocator} {s : AllocatorState} {owner : Ptr} (h : ClosePreDead E d a s owner)
    (hfree : TeardownSpec E d a s) (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run s.memory = .ok (0, (d.closedState a s).memory) ∧
      a.Represents (d.closedState a s) := by
  obtain ⟨obj, ho, hp⟩ := h.state
  obtain ⟨stateObj, hs, hb⟩ := h.back
  have hb' : PtrSlot stateObj d.state.offset owner := by simpa only [Nat.add_zero] using hb
  have hsteps (p : Option Address) : freeSteps p ≤ 2 := by cases p <;> simp [freeSteps]
  let extra := fuel + 6 - (freeSteps d.arr1 + freeSteps d.arr2 + freeSteps d.ftab)
  have he : fuel + 11 =
      extra + 2 + freeSteps d.ftab + freeSteps d.arr2 + freeSteps d.arr1 + 1 + 1 + 1 := by
    dsimp [extra]
    have := hsteps d.arr1
    have := hsteps d.arr2
    have := hsteps d.ftab
    omega
  obtain ⟨r1, hr1⟩ := run_arr1
    (extra + 2 + freeSteps d.ftab + freeSteps d.arr2) h.arr1 hfree.arr1 hfree.initial
  obtain ⟨r2, hr2⟩ := run_arr2 (extra + 2 + freeSteps d.ftab) h.arr2 hfree.arr2 hr1
  obtain ⟨r3, hr3⟩ := run_ftab (extra + 2) h.ftab hfree.ftab hr2
  refine ⟨?_, hfree.clear (hfree.state.preserves hr3)⟩
  -- The owner check: a dead owner at the stream's address, compared as addresses.
  obtain ⟨b', o', obj', hbo, hb'', hlive⟩ := Ptr.dead_exists h.dead
  have e1 : owner.addr? E s.memory = some (((E.addr s.memory b' : Nat) : Int) + o') := by
    rw [hbo]; simp [Ptr.addr?, hb'']
  have e2 : d.arg.addr? E s.memory =
      some (((E.addr s.memory d.stream.block : Nat) : Int) + d.stream.offset) := by
    simp [Layout.arg, Address.ptr, Ptr.addr?, ho]
  have hsame : ptrSame E s.memory owner d.arg = true := by
    rw [ptrSame_dead_addr E h.dead e1 e2]
    have := h.sameAddress
    rw [e1, e2] at this
    simp [Option.some.inj this]
  have hcmp : Comparable E s.memory owner := by
    rw [hbo]; exact Comparable.of_quirk hq hb''
  simp only [Layout.arg, Address.ptr] at hsame
  rw [he]
  simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, Layout.arg, Address.ptr,
    run_bind, run_pure, beq_iff_eq, reduceCtorEq, ↓reduceIte,
    gep_field (field := 48) ho hp.toSlot (by decide), run_loadPtr ho hp, gep_base hs hb',
    run_loadPtr hs hb', run_ptrEq (usable_mem ho hp.live) (usable_null s.memory),
    run_ptrEq (usable_mem hs hb'.live) (usable_null s.memory),
    run_ptrNe_cmp hcmp (Comparable.of_usable (usable_mem ho hp.live)), hsame, Bool.not_true,
    bits_simp, Bits.run_branch]
  exact r1.trans (r2.trans (r3.trans (run_finish extra h.finalState hfree.state hr3 h.clear)))

/-- **A dead owner at the stream's address: the check passes, and the teardown goes on.** Under the
quirk `cmpDeadPtr`, if the owner the state holds points into an object whose lifetime ended, and
its address is the stream's (the allocator gave the stream the address the original had), then the
comparison of `bzlib.c:474` is an equality of addresses and the function does not return
`BZ_PARAM_ERROR`: it tears the state down as if the stream were the one the state was made for.
It calls `bzfree` on the workspaces that are not null and then on the state, in this order (the
allocations of `Layout.released`: the owned list loses exactly these, and the callbacks run on them
in turn), stores null in the stream's `state` field, and returns `BZ_OK`. This is the hazard of
the quirk: the owner is a different object, and the library cannot tell. -/
theorem BZ2_bzCompressEnd_dead_owner_passes (E : Env) (hq : E.quirks.cmpDeadPtr = true)
    {d : Layout} {a : Allocator} {s : AllocatorState} {owner : Ptr}
    (h : ClosePreDead E d a s owner) (hfree : TeardownSpec E d a s)
    (_hs : StackRoom E s.memory 0) (fuel : Nat) :
    owner ≠ d.arg ∧
      (lifted E (fuel + 11) d.arg).run s.memory = .ok (0, (d.closedState a s).memory) ∧
      a.Represents (d.closedState a s) ∧
      (d.closedState a s).owned = d.released.foldl List.erase s.owned ∧
      (d.afterFrees a s).memory = d.released.foldl (fun mem p => a.free p mem) s.memory := by
  obtain ⟨obj, ho, hp⟩ := h.state
  refine ⟨?_, (run_success_dead E hq h hfree fuel).1, (run_success_dead E hq h hfree fuel).2,
    owned_afterFrees a s d, memory_afterFrees a s d⟩
  intro heq
  have h1 := h.dead
  rw [heq] at h1
  have h2 := Ptr.dead_of_usable (usable_mem (b := d.stream.block) (o := (d.stream.offset : Int))
    ho hp.live)
  simp only [Layout.arg, Address.ptr] at h1 h2
  rw [h1] at h2
  cases h2

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd
