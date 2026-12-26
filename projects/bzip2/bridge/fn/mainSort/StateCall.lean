import fn.mainSort.RadixMem
import Bzip2.Bridge.Proofs.Stack

/-!
# `mainSort`: the memory of `LoopAt` over a call of the main loop

`LoopAt.memory` is the memory of the call of `mainSort`, then the dead stack objects that the calls
made so far have left: a call with a frame (`mainQSort3`, `blocksort.c:897-900`) pushes its local
arrays, and they stay in memory, dead, when it returns. This module proves that the form survives
such a call (`killStack_call`), and that the dead objects take no stack, so that during the loop
the live stack objects are those of the caller and the four local arrays (`LoopAt.stackUse`).
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort

theorem mem_size (E : Env) (m : Mem) (A : Args) (X : Bytes) : (mem E m A X).size = m.size + 4 := by
  simp [mem, allocs_size]

/-- The return of a frame that was entered in `mm` kills the stack objects pushed since, and
leaves `mm`'s objects as they are. -/
theorem killStack_append (mm new : Mem) (hn : ∀ o ∈ new, o.kind = .stack) :
    killStack mm.size (mm ++ new) = mm ++ new.map (fun o => { o with live := false }) := by
  apply Array.ext_getElem?
  intro i
  unfold killStack
  rw [Array.getElem?_mapIdx, Array.getElem?_append, Array.getElem?_append]
  split
  · rename_i hi
    rw [Array.getElem?_eq_getElem hi, Option.map_some, ite_eq_right (by omega)]
  · rename_i hi
    rw [Array.getElem?_map]
    cases ho : new[i - mm.size]? with
    | none => rfl
    | some o =>
      have hk : o.kind = .stack := hn o (Array.mem_of_getElem? ho)
      rw [Option.map_some, Option.map_some, ite_eq_left ⟨by omega, hk⟩]

/-- **The memory of the loop keeps its form over a call with a frame.** The call is entered in
`mem E m A X ++ dead`; before it returns, it has changed bytes of the objects `mainSort` writes
(`X'`) and pushed its own stack objects `new`. -/
theorem killStack_call (E : Env) (m : Mem) (A : Args) (X X' : Bytes) {dead new : Mem}
    (hd : DeadStack dead) (hn : ∀ o ∈ new, o.kind = .stack) :
    ∃ dead', DeadStack dead' ∧
      killStack (mem E m A X ++ dead).size (mem E m A X' ++ dead ++ new) =
        mem E m A X' ++ dead' := by
  refine ⟨dead ++ new.map (fun o => { o with live := false }), fun o ho => ?_, ?_⟩
  · rcases Array.mem_append.mp ho with ho | ho
    · exact hd o ho
    · obtain ⟨o', ho', rfl⟩ := Array.mem_map.mp ho
      exact ⟨hn o' ho', rfl⟩
  · have hsize : (mem E m A X ++ dead).size = (mem E m A X' ++ dead).size := by
      simp only [Array.size_append, mem_size]
    rw [hsize, killStack_append _ _ hn, Array.append_assoc]

/-! ## The stack during the loop -/

/-- Dead stack objects after `mm` change nothing that the stack's accounting looks at. -/
theorem stackSize_append_dead (mm : Mem) {dead : Mem} (hd : DeadStack dead) (c : Nat) :
    Mem.stackSize (mm ++ dead) c = Mem.stackSize mm c := by
  rcases Nat.lt_or_ge c mm.size with hc | hc
  · unfold Mem.stackSize
    rw [Array.getElem?_append_left hc]
  · rw [Mem.stackSize_of_ge hc]
    unfold Mem.stackSize
    rw [Array.getElem?_append_right hc]
    cases ho : dead[c - mm.size]? with
    | none => rfl
    | some o =>
      have hl : o.live = false := (hd o (Array.mem_of_getElem? ho)).2
      simp [hl]

/-- `mm` has the objects of `m0`, each with the size, kind and lifetime it has there. -/
private def Shape (m0 mm : Mem) : Prop :=
  ∀ c : Nat, mm[c]?.map (fun o => (o.bytes.size, o.live, o.kind)) =
    m0[c]?.map (fun o => (o.bytes.size, o.live, o.kind))

private theorem shape_upd {m0 mm : Mem} (h : Shape m0 mm) {b : Nat} {B : Array Byte}
    (hb : m0[b]?.map (fun o => o.bytes.size) = some B.size) : Shape m0 (upd mm b B) := by
  intro c
  rw [upd_getElem?]
  split
  · rename_i hbc
    subst hbc
    rw [← h b]
    have hs := congrArg (Option.map Prod.fst) (h b)
    simp only [Option.map_map, Function.comp_def] at hs
    rw [hb] at hs
    cases hm : mm[b]? with
    | none => rfl
    | some o =>
      rw [hm] at hs
      simp only [Option.map_some, Option.some.injEq] at hs ⊢
      rw [hs]
  · exact h c

private theorem stackSize_shape {m0 mm : Mem} (h : Shape m0 mm) (c : Nat) :
    Mem.stackSize mm c = Mem.stackSize m0 c := by
  have hc := h c
  unfold Mem.stackSize
  cases h1 : mm[c]? with
  | none =>
    cases h0 : m0[c]? with
    | none => rfl
    | some o0 => simp [h1, h0] at hc
  | some o =>
    cases h0 : m0[c]? with
    | none => simp [h1, h0] at hc
    | some o0 =>
      simp only [h1, h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨hs, hl, hk⟩ := hc
      simp only [hs, hl, hk]

/-- The four local arrays take `frameBytes`. -/
theorem stackUse_allocs (E : Env) (m : Mem) :
    Mem.stackUse (allocs E m) = Mem.stackUse m + frameBytes := by
  unfold allocs
  dsimp only
  rw [Mem.stackUse_push_stack _ _ rfl rfl, Mem.stackUse_push_stack _ _ rfl rfl,
    Mem.stackUse_push_stack _ _ rfl rfl, Mem.stackUse_push_stack _ _ rfl rfl]
  simp only [local_, Array.size_replicate, Mem.reserve, frameBytes]

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-- **The stack during the loop**: the live stack objects of `m` and the four local arrays. -/
theorem stackUse_mem (h : Hyps E m A O w wf) {s : Model.MainState} {X : Bytes}
    (hX : Holds O w A s X) {dead : Mem} (hd : DeadStack dead) :
    Mem.stackUse (mem E m A X ++ dead) = Mem.stackUse m + frameBytes := by
  have d := h.distinct
  have := d.pb_lt; have := d.bb_lt; have := d.fb_lt; have := d.kb_lt
  have old : ∀ {b : Nat} {o : Obj} {B : Array Byte}, m[b]? = some o → B.size = o.bytes.size →
      (allocs E m)[b]?.map (fun o => o.bytes.size) = some B.size := by
    intro b o B ho hB
    rw [allocs_old E m (lt_size_of_get? ho), ho, Option.map_some, hB]
  have loc : ∀ k < 4, ∀ B : Array Byte, B.size = (if k = 1 then 256 else 1024) →
      (allocs E m)[m.size + k]?.map (fun o => o.bytes.size) = some B.size := by
    intro k hk B hB
    obtain ⟨o, ho, -, -, hb⟩ := has_allocs_local E m k hk
    rw [ho, Option.map_some, hb, Array.size_replicate, hB]
  have shape : Shape (allocs E m) (mem E m A X) := by
    unfold mem
    refine shape_upd (shape_upd (shape_upd (shape_upd (shape_upd (shape_upd (shape_upd (shape_upd
      (fun _ => rfl) (old h.ptr_obj hX.p_outside.1) ) (old h.block_obj hX.block_outside.1))
      (old h.ftab_obj hX.ftab_outside.1)) (old h.budget_obj hX.budget_outside.1))
      (loc 0 (by omega) _ hX.order_size)) (loc 1 (by omega) _ hX.bigDone_size))
      (loc 2 (by omega) _ hX.copyStart_size)) (loc 3 (by omega) _ hX.copyEnd_size)
  rw [← stackUse_allocs E m]
  apply Mem.stackUse_congr
  intro c
  rw [stackSize_append_dead _ hd, stackSize_shape shape]

/-- When a trip begins, `mainSort`'s four local arrays are all the stack it has taken, so a
callee that needs `X` bytes of stack has them if the call of `mainSort` had
`frameBytes + X`. -/
theorem LoopAt.stackUse (h : Hyps E m A O w wf) {i q : Nat} {s : Model.MainState} {mm : Mem}
    (hl : LoopAt E m A O w wf i q s mm) : Mem.stackUse mm = Mem.stackUse m + frameBytes := by
  obtain ⟨X, dead, rfl, hd, hX⟩ := hl.memory
  exact stackUse_mem h hX hd

theorem LoopAt.stackRoom (h : Hyps E m A O w wf) {i q : Nat} {s : Model.MainState} {mm : Mem}
    (hl : LoopAt E m A O w wf i q s mm) {X : Nat} (hX : StackRoom E m (frameBytes + X)) :
    StackRoom E mm X := by
  unfold StackRoom at hX ⊢
  rw [hl.stackUse h]
  omega

end

end Bzip2.Bridge.Fn.mainSort
