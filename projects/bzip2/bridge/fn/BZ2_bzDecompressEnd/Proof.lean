import fn.BZ2_bzDecompressEnd.Lifted
import fn.BZ2_bzDecompressEnd.Spec
import Bzip2.Bridge.Proofs.Ops

/-!
# Verification of `BZ2_bzDecompressEnd`

The parameter checks return `BZ_PARAM_ERROR` without modifying memory (`bzlib.c:865-868`).
The success proof composes the three guarded workspace frees, the state free and the store of
null (`bzlib.c:870-877`). Each callback is checked in the memory where C invokes it. The
allocator view refines `Decompress.close` when the Oracle flags describe those workspaces.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressEnd

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Decompress (State close)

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
theorem BZ2_bzDecompressEnd_param_error (E : Env) {m : Mem} {arg : Ptr}
    (_hs : StackRoom E m 0) (h : BadParameter m arg) (fuel : Nat) :
    (lifted E (fuel + 4) arg).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | nullStream =>
    simp only [lifted, run_step_succ, step, bb, bb56, run_bind,
      run_ptrEq (usable_null m) (usable_null m),
      BEq.rfl, bits_simp, Bits.run_branch, ↓reduceIte, run_pure]
  | nullState ho hp =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb56, run_bind, run_pure,
      run_ptrEq (usable_mem ho hp.live) (usable_null m), run_ptrEq (usable_null m) (usable_null m),
      bits_simp, Bits.run_branch, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      gep_field (field := 48) ho hp.toSlot (by decide),
      run_loadPtr ho hp, BEq.rfl]
  | wrongOwner ho hp hs hb hu hne =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, bb56, run_bind, run_pure,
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

private theorem run_tt {target : Option Address}
    (hp : ReadsPtr s.memory d.state 3152 (workspacePtr target))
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
      bne_self_eq_false, gep_field (field := 3152) ho hp.toSlot (by decide), run_loadPtr ho hp,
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
      Bits.run_branch, gep_field (field := 3152) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_ll16 {target : Option Address}
    (hp : ReadsPtr s.memory d.state 3160 (workspacePtr target))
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
      bne_self_eq_false, gep_field (field := 3160) ho hp.toSlot (by decide), run_loadPtr ho hp,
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
      Bits.run_branch, gep_field (field := 3160) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_ll4 {target : Option Address}
    (hp : ReadsPtr s.memory d.state 3168 (workspacePtr target))
    (hfree : ∀ p, target = some p → FreeSpec E d a s p) (hin : a.Represents s) :
    (Step.run (step E) (fuel + freeSteps target) (.bb37 d.arg d.state.ptr)).run s.memory =
      (Step.run (step E) fuel (.bb48 d.arg)).run (a.release s target).memory ∧
    a.Represents (a.release s target) := by
  obtain ⟨obj, ho, hp⟩ := hp
  cases target with
  | none =>
    refine ⟨?_, hin⟩
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb37, run_bind, run_pure,
      Allocator.release, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none,
      Address.ptr,
      run_ptrNe (usable_null s.memory) (usable_null s.memory), bits_simp, Bits.run_branch,
      bne_self_eq_false, gep_field (field := 3168) ho hp.toSlot (by decide), run_loadPtr ho hp,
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
      Bits.run_branch, gep_field (field := 3168) ho hp.toSlot (by decide),
      run_loadPtr ho hp, gep_field (field := 64) hfo hf.toSlot (by decide), run_loadPtr hfo hf,
      gep_field (field := 72) hco hc.toSlot (by decide), run_loadPtr hco hc, workspacePtr,
      callInd, hcall]

private theorem run_finish (hp : ReadsPtr s.memory d.stream 48 d.state.ptr)
    (hfree : FreeSpec E d a s d.state) (hin : a.Represents s)
    (hclear : ∃ obj, (a.release s (some d.state)).memory[d.stream.block]? = some obj ∧
      Slot obj (d.stream.offset + 48) ∧ obj.writable = true) :
    (Step.run (step E) (fuel + 2) (.bb48 d.arg)).run s.memory =
      .ok (0, d.clearState (a.release s (some d.state)).memory) := by
  obtain ⟨obj, ho, hp⟩ := hp
  obtain ⟨name, context, _, ⟨fo, hfo, hf⟩, ⟨co, hco, hc⟩, hcall⟩ := hfree.callback hin
  simp only [Address.ptr] at hcall
  obtain ⟨out, hout, hslot, hw⟩ := hclear
  simp only [run_step_succ, Int.reduceToNat, step, bb48, bb56, run_bind, run_pure,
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
  let extra := fuel + 6 - (freeSteps d.tt + freeSteps d.ll16 + freeSteps d.ll4)
  have he : fuel + 11 =
      extra + 2 + freeSteps d.ll4 + freeSteps d.ll16 + freeSteps d.tt + 1 + 1 + 1 := by
    dsimp [extra]
    have := hsteps d.tt
    have := hsteps d.ll16
    have := hsteps d.ll4
    omega
  obtain ⟨r1, hr1⟩ := run_tt
    (extra + 2 + freeSteps d.ll4 + freeSteps d.ll16) h.tt hfree.tt hfree.initial
  obtain ⟨r2, hr2⟩ := run_ll16 (extra + 2 + freeSteps d.ll4) h.ll16 hfree.ll16 hr1
  obtain ⟨r3, hr3⟩ := run_ll4 (extra + 2) h.ll4 hfree.ll4 hr2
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

/-- A guarded release decrements the allocation count exactly when its guard is taken. -/
private theorem view_guarded_release {E : Env} {d : Layout} {a : Allocator}
    {s : AllocatorState} {target : Option Address}
    (hfree : ∀ p, target = some p → FreeSpec E d a s p) :
    (a.release s target).view = if target.isSome then s.view.give else s.view := by
  cases target with
  | none => rfl
  | some p => exact view_release (hfree p rfl).owned

private theorem view_close {E : Env} {a : Allocator} {s : AllocatorState} {d : Layout}
    (h : TeardownSpec E d a s) (state : State) (hw : WorkspaceMatches d state) :
    (d.closedState a s).view = close state s.view := by
  have v1 : (d.afterTt a s).view = if state.parser.hasTt then s.view.give else s.view := by
    simpa only [Layout.afterTt, hw.tt] using view_guarded_release h.tt
  have v2 : (d.afterLl16 a s).view =
      if state.parser.hasLl16 then (d.afterTt a s).view.give else (d.afterTt a s).view := by
    simpa only [Layout.afterLl16, hw.ll16] using view_guarded_release h.ll16
  have v3 : (d.afterLl4 a s).view =
      if state.parser.hasLl4 then (d.afterLl16 a s).view.give else (d.afterLl16 a s).view := by
    simpa only [Layout.afterLl4, hw.ll4] using view_guarded_release h.ll4
  change (d.afterFrees a s).view = close state s.view
  rw [Layout.afterFrees, view_release h.state.owned, v3, v2, v1]
  rfl

/-- With the workspace flags related to the reached pointer fields, teardown refines
`Decompress.close`. The lift returns `BZ_OK` with the exact callback effects and null store. -/
theorem BZ2_bzDecompressEnd_refines (E : Env) {d : Layout} {a : Allocator} {s : AllocatorState}
    (_hs : StackRoom E s.memory 0) (h : ClosePre d a s) (hfree : TeardownSpec E d a s)
    (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run s.memory = .ok (0, (d.closedState a s).memory) ∧
      a.Represents (d.closedState a s) ∧
      (∀ state : State, WorkspaceMatches d state →
        (d.closedState a s).view = close state s.view) :=
  let ⟨run, represents⟩ := run_success E h hfree fuel
  ⟨run, represents, view_close hfree⟩

/-- Callers can use the contract at any fuel budget of at least eleven blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hf : 11 ≤ fuel) : Spec E (entry E fuel) := by
  constructor
  · intro m arg hs h
    have e := BZ2_bzDecompressEnd_param_error E hs h (fuel - 4)
    rw [show fuel - 4 + 4 = fuel by omega] at e
    simp only [entry, Val.asPtr, run_bind, run_pure, e]
  · intro d a s hs h hfree
    obtain ⟨e, hpost⟩ := BZ2_bzDecompressEnd_refines E hs h hfree (fuel - 11)
    rw [show fuel - 11 + 11 = fuel by omega] at e
    refine ⟨?_, hpost⟩
    simp only [entry, Val.asPtr, run_bind, run_pure, e]

end Bzip2.Bridge.Fn.BZ2_bzDecompressEnd
