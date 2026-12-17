import fn.BZ2_bzCompressEnd.Lifted
import fn.BZ2_bzCompressEnd.Spec
import Bzip2.Bridge.Proofs.Ops

/-!
# Verification of `BZ2_bzCompressEnd`

The lifted error paths return `BZ_PARAM_ERROR` without a store or a callback
(`bzlib.c:471-474`). On success the proof follows the three guarded frees, the state free,
and the store of null (`bzlib.c:476-483`). With the four allocations from successful Init,
the resulting live allocation count is the one computed by `Compress.close`.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressEnd

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State close)

private theorem run_loadPtr {m : Mem} {obj : Obj} {b off : Nat} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj off p) :
    (loadPtr (.mem b off) 8).run m = .ok (p, m) := by
  have hsize : (off : Int) + 8 ≤ obj.bytes.size := by exact_mod_cast h.fits
  have halign : (off : Int) % 8 = 0 := by exact_mod_cast h.aligned
  rw [loadPtr, run_bind, run_access hobj h.live (by omega) hsize halign]
  simp only [Int.toNat_natCast, h.value, run_pure]

private theorem gep_field {m : Mem} {obj : Obj} {b off : Nat} {field : Int} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj (off + field.toNat) p) (hd : 0 ≤ field) :
    (gep (.mem b off) [field]).run m =
      .ok (.mem b ((off + field.toNat : Nat) : Int), m) := by
  have hs := h.fits
  rw [run_gep hobj h.live (by simp [inbounds]; omega)]
  simp [Int.toNat_of_nonneg hd]

private theorem gep_state_field {m : Mem} {obj : Obj} {b : Nat} {field : Int} {p : Ptr}
    (hobj : m[b]? = some obj) (h : PtrSlot obj field.toNat p) (hd : 0 ≤ field) :
    (gep (.mem b 0) [field]).run m = .ok (.mem b (field.toNat : Int), m) := by
  simpa using gep_field (off := 0) hobj (by simpa using h) hd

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
    (hobj : m[d.stream]? = some obj) (hw : obj.writable = true)
    (h : PtrSlot obj (d.offset + 48) (.mem d.state 0)) :
    (storePtr .null (.mem d.stream ((d.offset + 48 : Nat) : Int)) 8).run m =
      .ok ((), d.clearState m) := by
  have hs := h.fits
  have ha : ((d.offset + 48 : Nat) : Int) % 8 = 0 := by exact_mod_cast h.aligned
  rw [storePtr, run_storeBytes hobj h.live hw (by omega) (by simp [encodePtr]; omega) ha]
  rw [Int.toNat_natCast, Layout.clearState, modify_at hobj]

private theorem lookup_release {m : Mem} {b : Nat} {a : Option Nat} (hn : a ≠ some b) :
    (release m a)[b]? = m[b]? := by
  cases a <;> simp_all [release, Array.getElem?_modify]

private theorem release_head {m : Mem} {b stream : Nat} {rest : List (Option Nat)}
    (h : CanRelease m stream (some b :: rest)) : LiveHeap m b := by
  exact h.2.2 b (by simp)

private theorem release_tail {m : Mem} {stream : Nat} {a : Option Nat}
    {rest : List (Option Nat)} (h : CanRelease m stream (a :: rest)) :
    CanRelease (release m a) stream rest := by
  cases a with
  | none => simpa [CanRelease, release] using h
  | some a =>
    simp only [CanRelease, List.filterMap_cons, id, List.nodup_cons, List.mem_cons,
      not_or] at h
    obtain ⟨hn, hs, hl⟩ := h
    refine ⟨hn.2, hs.2, fun b hb => ?_⟩
    obtain ⟨obj, ho, hk, hLive⟩ := hl b (Or.inr hb)
    have hne : some a ≠ some b := by
      intro e
      exact hn.1 (Option.some.inj e ▸ hb)
    exact ⟨obj, (lookup_release hne).trans ho, hk, hLive⟩

private theorem lookup_stream {m : Mem} {stream : Nat} {a : Option Nat}
    {rest : List (Option Nat)} (h : CanRelease m stream (a :: rest)) :
    (release m a)[stream]? = m[stream]? :=
  lookup_release fun e => h.2.1 (by simp [e])

private theorem lookup_state {m : Mem} {stream state : Nat} {a : Option Nat}
    {rest : List (Option Nat)} (h : CanRelease m stream (a :: rest))
    (hs : some state ∈ rest) : (release m a)[state]? = m[state]? := by
  apply lookup_release
  intro e
  have hn := h.1
  rw [e] at hn
  have hn' : (state :: rest.filterMap id).Nodup := by simpa only
    [List.filterMap_cons, id] using hn
  exact (List.nodup_cons.mp hn').1 (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)

private theorem run_free {E : Env} {m : Mem} {d : Layout} {b : Nat}
    (h : FreeSpec (E.call d.bzfree) d.context) (hl : LiveHeap m b) :
    (callInd E (.fn d.bzfree) [.ptr d.context, .ptr (.mem b 0)]).run m =
      .ok (.void, release m (some b)) := h m b hl

/-- Each parameter error returns `BZ_PARAM_ERROR` and preserves memory. -/
theorem BZ2_bzCompressEnd_param_error (E : Env) {m : Mem} {arg : Ptr}
    (h : BadParameter m arg) (fuel : Nat) :
    (lifted E (fuel + 4) arg).run m = .ok (BitVec.ofInt 32 (-2), m) := by
  cases h with
  | nullStream =>
    simp only [lifted, run_step_succ, step, bb, bb57, BEq.rfl, ↓reduceIte, run_pure]
  | nullState ho hp =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb57, run_bind, run_pure,
      beq_iff_eq, reduceCtorEq, ↓reduceIte, gep_field (field := 48) ho hp (by decide),
      run_loadPtr ho hp]
  | wrongOwner ho hp hs hb hne =>
    simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, bb57, run_bind, run_pure,
      beq_iff_eq, bne_iff_ne, reduceCtorEq, ↓reduceIte, gep_field (field := 48) ho hp (by decide),
      run_loadPtr ho hp, gep_base hs hb, run_loadPtr hs hb, ite_eq_left hne]

/-- Block steps consumed by a guarded free. -/
private def freeSteps (a : Option Nat) : Nat := if a.isSome then 2 else 1

section Blocks

variable {E : Env} {m : Mem} {d : Layout} {obj stateObj : Obj}
  (ho : m[d.stream]? = some obj) (hs : m[d.state]? = some stateObj)
  (hf : PtrSlot obj (d.offset + 64) (.fn d.bzfree))
  (hc : PtrSlot obj (d.offset + 72) d.context)
  (hfree : FreeSpec (E.call d.bzfree) d.context) (fuel : Nat)

include ho hs hf hc hfree in
private theorem run_arr1 {a : Option Nat} {rest : List (Option Nat)}
    (hp : PtrSlot stateObj 24 (workspacePtr a)) (hr : CanRelease m d.stream (a :: rest)) :
    (Step.run (step E) (fuel + freeSteps a) (.bb13 d.arg (.mem d.state 0))).run m =
      (Step.run (step E) fuel (.bb25 d.arg (.mem d.state 0))).run (release m a) := by
  cases a with
  | none =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb13, run_bind, run_pure, release,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none, bne_iff_ne, ne_eq,
      not_true_eq_false, gep_state_field (field := 24) hs hp (by decide), run_loadPtr hs hp,
      workspacePtr]
  | some b =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb13, bb17, run_bind, run_pure,
      Layout.arg, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, gep_state_field (field := 24) hs hp (by decide),
      run_loadPtr hs hp, gep_field (field := 64) ho hf (by decide), run_loadPtr ho hf,
      gep_field (field := 72) ho hc (by decide), run_loadPtr ho hc, workspacePtr,
      run_free hfree (release_head hr)]

include ho hs hf hc hfree in
private theorem run_arr2 {a : Option Nat} {rest : List (Option Nat)}
    (hp : PtrSlot stateObj 32 (workspacePtr a)) (hr : CanRelease m d.stream (a :: rest)) :
    (Step.run (step E) (fuel + freeSteps a) (.bb25 d.arg (.mem d.state 0))).run m =
      (Step.run (step E) fuel (.bb37 d.arg (.mem d.state 0))).run (release m a) := by
  cases a with
  | none =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb25, run_bind, run_pure, release,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none, bne_iff_ne, ne_eq,
      not_true_eq_false, gep_state_field (field := 32) hs hp (by decide), run_loadPtr hs hp,
      workspacePtr]
  | some b =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb25, bb29, run_bind, run_pure,
      Layout.arg, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, gep_state_field (field := 32) hs hp (by decide),
      run_loadPtr hs hp, gep_field (field := 64) ho hf (by decide), run_loadPtr ho hf,
      gep_field (field := 72) ho hc (by decide), run_loadPtr ho hc, workspacePtr,
      run_free hfree (release_head hr)]

include ho hs hf hc hfree in
private theorem run_ftab {a : Option Nat} {rest : List (Option Nat)}
    (hp : PtrSlot stateObj 40 (workspacePtr a)) (hr : CanRelease m d.stream (a :: rest)) :
    (Step.run (step E) (fuel + freeSteps a) (.bb37 d.arg (.mem d.state 0))).run m =
      (Step.run (step E) fuel (.bb49 d.arg)).run (release m a) := by
  cases a with
  | none =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb37, run_bind, run_pure, release,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.elim_none, bne_iff_ne, ne_eq,
      not_true_eq_false, gep_state_field (field := 40) hs hp (by decide), run_loadPtr hs hp,
      workspacePtr]
  | some b =>
    simp only [freeSteps, run_step_succ, Int.reduceToNat, step, bb37, bb41, run_bind, run_pure,
      Layout.arg, Option.isSome_some, ↓reduceIte, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, Option.elim_some, gep_state_field (field := 40) hs hp (by decide),
      run_loadPtr hs hp, gep_field (field := 64) ho hf (by decide), run_loadPtr ho hf,
      gep_field (field := 72) ho hc (by decide), run_loadPtr ho hc, workspacePtr,
      run_free hfree (release_head hr)]

include ho hf hc hfree in
private theorem run_finish (hw : obj.writable = true)
    (hp : PtrSlot obj (d.offset + 48) (.mem d.state 0))
    (hr : CanRelease m d.stream [some d.state]) :
    (Step.run (step E) (fuel + 2) (.bb49 d.arg)).run m =
      .ok (0, d.clearState (release m (some d.state))) := by
  have ho' := (lookup_stream hr).trans ho
  simp only [run_step_succ, Int.reduceToNat, step, bb49, bb57, run_bind, run_pure, Layout.arg,
    gep_field (field := 64) ho hf (by decide), run_loadPtr ho hf,
    gep_field (field := 72) ho hc (by decide), run_loadPtr ho hc,
    gep_field (field := 48) ho hp (by decide), run_loadPtr ho hp, run_free hfree (release_head hr),
    gep_field (field := 48) ho' hp (by decide), store_state_null ho' hw hp]

end Blocks

private theorem run_success (E : Env) {m : Mem} {d : Layout}
    (h : ClosePre m d) (hfree : FreeSpec (E.call d.bzfree) d.context) (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run m = .ok (0, d.closedMemory m) := by
  obtain ⟨obj, ho, hw, hp, hf, hc⟩ := h.streamFields
  obtain ⟨stateObj, hs, hb, h1, h2, h3⟩ := h.stateFields
  have hr : CanRelease m d.stream [d.arr1, d.arr2, d.ftab, some d.state] := h.owned
  have hr1 := release_tail hr
  have hr2 := release_tail hr1
  have hr3 := release_tail hr2
  have ho1 := (lookup_stream hr).trans ho
  have ho2 := (lookup_stream hr1).trans ho1
  have ho3 := (lookup_stream hr2).trans ho2
  have hs1 := (lookup_state hr (by simp)).trans hs
  have hs2 := (lookup_state hr1 (by simp)).trans hs1
  have hsteps (a : Option Nat) : freeSteps a ≤ 2 := by cases a <;> simp [freeSteps]
  -- The three parameter checks and the final free and return take five blocks.
  let extra := fuel + 6 - (freeSteps d.arr1 + freeSteps d.arr2 + freeSteps d.ftab)
  have he : fuel + 11 =
      extra + 2 + freeSteps d.ftab + freeSteps d.arr2 + freeSteps d.arr1 + 1 + 1 + 1 := by
    dsimp [extra]
    have := hsteps d.arr1
    have := hsteps d.arr2
    have := hsteps d.ftab
    omega
  have hg : (gep (.mem d.state 0) []).run m = .ok (.mem d.state 0, m) := gep_base hs hb
  have hback : (loadPtr (.mem d.state 0) 8).run m = .ok (d.arg, m) := run_loadPtr hs hb
  rw [he]
  simp only [lifted, run_step_succ, Int.reduceToNat, step, bb, bb2, bb8, Layout.arg, run_bind,
    run_pure, beq_iff_eq, reduceCtorEq, ↓reduceIte, gep_field (field := 48) ho hp (by decide),
    run_loadPtr ho hp, hg, hback, bne_iff_ne, ne_eq, not_true_eq_false]
  exact (run_arr1 ho hs hf hc hfree _ h1 hr).trans
    ((run_arr2 ho1 hs1 hf hc hfree _ h2 hr1).trans
      ((run_ftab ho2 hs2 hf hc hfree _ h3 hr2).trans (run_finish ho3 hf hc hfree extra hw hp hr3)))

private theorem allocView_release {m : Mem} {b : Nat} (h : LiveHeap m b) (failIn : Option Nat) :
    allocView (release m (some b)) failIn = (allocView m failIn).give := by
  obtain ⟨obj, ho, hk, hl⟩ := h
  obtain ⟨hb, he⟩ := Array.getElem?_eq_some_iff.mp ho
  simp [release, modify_at ho, allocView, Bzip2.Oracle.Stream.Alloc.give, Array.set!,
    Array.setIfInBounds, hb, Array.countP_set hb, he, hk, hl]

private theorem allocView_clear {m : Mem} {d : Layout} {obj : Obj}
    (h : m[d.stream]? = some obj) (failIn : Option Nat) :
    allocView (d.clearState m) failIn = allocView m failIn := by
  obtain ⟨hb, he⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Layout.clearState, modify_at h]
  unfold allocView
  congr 1
  simp only [Array.set!, Array.setIfInBounds, hb, ↓reduceDIte, Array.countP_set hb, he]
  have hle := Array.boole_getElem_le_countP
    (p := fun obj : Obj => decide (obj.kind = .heap) && obj.live) (xs := m) hb
  rw [he] at hle
  omega

private theorem allocView_close (m : Mem) (d : Layout) (h : ClosePre m d)
    (hw : HasWorkspaces d) (s : State) (failIn : Option Nat) :
    allocView (d.closedMemory m) failIn = close s (allocView m failIn) := by
  obtain ⟨obj, ho, _⟩ := h.streamFields
  have hr : CanRelease m d.stream [d.arr1, d.arr2, d.ftab, some d.state] := h.owned
  obtain ⟨a1, h1⟩ := Option.isSome_iff_exists.mp hw.1
  obtain ⟨a2, h2⟩ := Option.isSome_iff_exists.mp hw.2.1
  obtain ⟨ftab, h3⟩ := Option.isSome_iff_exists.mp hw.2.2
  rw [h1, h2, h3] at hr
  have hr1 := release_tail hr
  have hr2 := release_tail hr1
  have hr3 := release_tail hr2
  simp only [Layout.closedMemory, Layout.targets, h1, h2, h3, List.foldl_cons, List.foldl_nil]
  rw [allocView_clear
        ((lookup_stream hr3).trans ((lookup_stream hr2).trans ((lookup_stream hr1).trans
          ((lookup_stream hr).trans ho)))),
    allocView_release (release_head hr3), allocView_release (release_head hr2),
    allocView_release (release_head hr1), allocView_release (release_head hr)]
  rfl

/-- With enough fuel the success path returns `BZ_OK` with the exact teardown memory.
For a stream with all three workspace allocations, the allocator view refines the Oracle. -/
theorem BZ2_bzCompressEnd_refines (E : Env) {m : Mem} {d : Layout}
    (h : ClosePre m d) (hfree : FreeSpec (E.call d.bzfree) d.context) (fuel : Nat) :
    (lifted E (fuel + 11) d.arg).run m = .ok (0, d.closedMemory m) ∧
      (HasWorkspaces d → ∀ (s : State) failIn,
        allocView (d.closedMemory m) failIn = close s (allocView m failIn)) :=
  ⟨run_success E h hfree fuel, allocView_close m d h⟩

/-- Callers can use the contract at any fuel budget of at least eleven blocks. -/
theorem entry_spec (E : Env) (fuel : Nat) (hf : 11 ≤ fuel) : Spec E (entry E fuel) := by
  constructor
  · intro m arg h
    have e := BZ2_bzCompressEnd_param_error E h (fuel - 4)
    rw [show fuel - 4 + 4 = fuel by omega] at e
    simp only [entry, Val.asPtr, run_bind, run_pure, e]
  · intro m d h hfree
    obtain ⟨e, hclose⟩ := BZ2_bzCompressEnd_refines E h hfree (fuel - 11)
    rw [show fuel - 11 + 11 = fuel by omega] at e
    refine ⟨d.closedMemory m, ?_, rfl, hclose⟩
    simp only [entry, Val.asPtr, run_bind, run_pure, e]

end Bzip2.Bridge.Fn.BZ2_bzCompressEnd
