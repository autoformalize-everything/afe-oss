import fn.BZ2_bzReadClose.Contract

/-!
# `BZ2_bzReadClose`: the frees (`bzlib.c:1157-1159`)

`BZ2_bzDecompressEnd` frees the block arrays and the `DState` (`bzlib.c:870-874`), each with
`default_bzfree`, and clears `strm->state` (`bzlib.c:875`). Then `free` ends the `bzFile`.

* `teardown`: `TeardownSpec` for that call, from the contract of `free` alone. The theorem of the
  same name in `fn/BZ2_bzBuffToBuffDecompress/Teardown.lean` takes `Heap`, which is about `malloc`
  too.
* `run_end`: the call returns, and leaves `ended`.
* `blocks`: the objects freed. `mem_blocks`: they are the objects of the handle.
* `gone`: the memory when all of them have ended. `gone_block`, `gone_other`: each object there.
  `gone_at`: the bytes.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadClose

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg PState)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Object Closeable Distinct HeapBase HeapObject endLayout
  allocated)
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (Layout Address Allocator AllocatorState FreeSpec
  TeardownSpec ClosePre)
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (Held allocator targets freed freeAll owned
  set!_freed freed_get freed_other freeAll_get closed_memory targets_length held_of_heapArrays
  free_spares)

/-- **One free of `BZ2_bzDecompressEnd`** (`bzlib.c:870-874`): `default_bzfree`, through its `Spec`,
on an owned block. -/
theorem freeSpec {E : Env} (free : Frees E)
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) {d : Layout} {st : AllocatorState}
    {p : Address} (hp : p ∈ st.owned) : FreeSpec E d (allocator E d.stream) st p := by
  refine ⟨hp, fun h => Held.release h hp, fun h => ⟨"default_bzfree", .null, h.free, h.context, ?_⟩⟩
  obtain ⟨o, ho, hk, hl⟩ := Held.live h p hp
  have e : p.ptr = .mem p.block 0 := by
    unfold Address.ptr
    rw [Held.base h p hp]
    rfl
  have us : Usable st.memory p.ptr := by rw [e]; exact usable_mem ho hl
  have fr : default_bzfree.Free E p.ptr st.memory (freed p.block st.memory) := by
    unfold default_bzfree.Free
    rw [e, free _ _ o ho hk hl, set!_freed ho]
  rw [run_callExt]
  · exact dfree.2 .null p.ptr _ _ h.room (by rw [e]; exact fun c => by cases c) us fr
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact usable_null st.memory
    · exact us

/-- **`TeardownSpec`, for every combination of workspaces**, from the contract of `free`. -/
theorem teardown {E : Env} (free : Frees E)
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) {d : Layout} {st : AllocatorState}
    (own : st.owned = targets d) (held : Held E d.stream st) :
    TeardownSpec E d (allocator E d.stream) st := by
  have nd := held.nodup
  have clear : (allocator E d.stream).Represents (d.afterFrees (allocator E d.stream) st) →
      (allocator E d.stream).Represents (d.closedState (allocator E d.stream) st) :=
    fun h => Held.clear (d := d) h
  obtain ⟨stream, state, tt, ll16, ll4⟩ := d
  rw [own] at nd
  refine
    { initial := held, distinct := held.nodup
      tt := fun p hp => freeSpec free dfree ?_
      ll16 := fun p hp => freeSpec free dfree ?_
      ll4 := fun p hp => freeSpec free dfree ?_
      state := freeSpec free dfree ?_
      clear := clear }
  all_goals
    cases tt <;> cases ll16 <;> cases ll4 <;>
      simp_all [targets, Layout.afterTt, Layout.afterLl16, Layout.afterLl4, Allocator.release,
        List.nodup_cons, Ne.symm]

variable {Y : BZ2_decompress.Layout} {p : PState} {m : Mem}

/-- What `BZ2_bzDecompressEnd` leaves of `m`. -/
def ended (Y : BZ2_decompress.Layout) (p : PState) (m : Mem) : Mem :=
  (endLayout Y p).clearState (freeAll (targets (endLayout Y p)) m)

/-- **The call of `BZ2_bzDecompressEnd`** (`bzlib.c:1158`), whichever block arrays there are. -/
theorem run_end {E : Env} (free : Frees E)
    (dfree : default_bzfree.Spec E (E.call "default_bzfree"))
    (dend : BZ2_bzDecompressEnd.Spec E (E.call "BZ2_bzDecompressEnd"))
    (c : Closeable Y p m) (distinct : Distinct Y p) (base : HeapBase Y.owns)
    (state : HeapObject m Y.db Y.d 64144) (room : StackRoom E m 0)
    (bzfree : At m Y.sb (Y.s + 64) (encodePtr (.fn "default_bzfree")))
    (context : At m Y.sb (Y.s + 72) (encodePtr .null)) :
    (E.call "BZ2_bzDecompressEnd" [.ptr (.mem Y.sb (Y.s : Int))]).run m =
      .ok (.int 32 0, ended Y p m) := by
  have arrays := c.heapArrays distinct base
  have held := held_of_heapArrays E Y p m arrays state room
    (BZ2_bzDecompress.readsPtr_of_at (n := 80) c.sreg c.salign (by decide) bzfree)
    (BZ2_bzDecompress.readsPtr_of_at (n := 80) c.sreg c.salign (by decide) context)
  have spare : BZ2_bzDecompress.FreesSpare Y p (allocator E ⟨Y.sb, Y.s⟩) (owned Y p m) :=
    free_spares (fun e => e.elim (fun e => (arrays.tt e).2) fun e => (arrays.ll16 e).2)
      (fun e => (arrays.ll4 e).2) arrays.state
  have r := (dend.2 (endLayout Y p) (allocator E ⟨Y.sb, Y.s⟩) (owned Y p m) room
    (Closeable.closePre (st := owned Y p m) c spare)
    (teardown (d := endLayout Y p) free dfree rfl held)).1
  rw [closed_memory] at r
  exact r

/-! ## The objects freed -/

/-- The objects that a call on a read handle frees, in its order: the block arrays, the `DState` and
the `bzFile`. -/
def blocks (hb : Nat) (Y : BZ2_decompress.Layout) (p : PState) : List Nat :=
  (targets (endLayout Y p)).map (·.block) ++ [hb]

theorem mem_targets {b : Nat} : b ∈ (targets (endLayout Y p)).map (·.block) ↔
    b = Y.db ∨ ((p.hasTt = true ∨ p.hasLl16 = true) ∧ b = Y.tb) ∨ (p.hasLl4 = true ∧ b = Y.lb) := by
  unfold targets endLayout
  cases p.hasTt <;> cases p.hasLl16 <;> cases p.hasLl4 <;> simp <;> tauto

theorem mem_blocks {hb b : Nat} (e : Y.sb = hb) : b ∈ blocks hb Y p ↔ Object Y p b := by
  unfold blocks Object
  rw [List.mem_append, mem_targets, List.mem_singleton, e]
  tauto

theorem blocks_length (hb : Nat) : (blocks hb Y p).length = 2 + allocated p := by
  unfold blocks
  rw [List.length_append, List.length_map, targets_length, List.length_singleton]
  omega

/-- Each is freed once. -/
theorem blocks_nodup {hb : Nat} (e : Y.sb = hb) (arrays : BZ2_bzDecompress.HeapArrays Y p m) :
    (blocks hb Y p).Nodup := by
  have tt := arrays.tt
  have ll16 := arrays.ll16
  have ll4 := arrays.ll4
  have one := arrays.one
  have pair := arrays.pair
  have ds := arrays.state
  unfold blocks targets endLayout
  subst e
  cases h1 : p.hasTt <;> cases h2 : p.hasLl16 <;> cases h3 : p.hasLl4 <;>
    simp_all [List.nodup_cons]

/-! ## The memory after them -/

/-- What `BZ2_bzDecompressEnd` and then `free` leave of `m`. -/
def gone (hb : Nat) (Y : BZ2_decompress.Layout) (p : PState) (m : Mem) : Mem :=
  freed hb (ended Y p m)

theorem ended_get (b : Nat) (h : b ≠ Y.sb) : (ended Y p m)[b]? =
    if b ∈ (targets (endLayout Y p)).map (·.block)
    then m[b]?.map fun o => { o with live := false } else m[b]? := by
  unfold ended Layout.clearState
  rw [show (endLayout Y p).stream.block = Y.sb from rfl, Array.getElem?_modify,
    ite_eq_right (Ne.symm h), freeAll_get]

/-- The `bzFile` between the two: only `strm->state` has changed. -/
theorem ended_file {x : Obj} (hx : m[Y.sb]? = some x)
    (h : Y.sb ∉ (targets (endLayout Y p)).map (·.block)) :
    ∃ y, (ended Y p m)[Y.sb]? = some y ∧ y.live = x.live ∧ y.kind = x.kind := by
  unfold ended Layout.clearState
  rw [show (endLayout Y p).stream.block = Y.sb from rfl, Array.getElem?_modify, ite_eq_left rfl,
    freeAll_get, ite_eq_right h, hx]
  exact ⟨_, rfl, rfl, rfl⟩

theorem freeAll_size (l : List Address) (m : Mem) : (freeAll l m).size = m.size := by
  induction l generalizing m with
  | nil => rfl
  | cons p l ih => exact (ih _).trans (by simp [freed])

theorem gone_size (hb : Nat) : (gone hb Y p m).size = m.size := by
  unfold gone freed ended Layout.clearState
  rw [Array.size_modify, Array.size_modify, freeAll_size]

theorem gone_other {hb b : Nat} (e : Y.sb = hb) (h : b ∉ blocks hb Y p) :
    (gone hb Y p m)[b]? = m[b]? := by
  unfold blocks at h
  rw [List.mem_append, List.mem_singleton, not_or] at h
  unfold gone
  rw [freed_other h.2, ended_get b (e ▸ h.2), ite_eq_right h.1]

theorem gone_block {hb b : Nat} {x : Obj} (e : Y.sb = hb) (h : b ∈ blocks hb Y p)
    (hx : m[b]? = some x) :
    ∃ y, (gone hb Y p m)[b]? = some y ∧ y.live = false := by
  unfold gone
  rw [freed_get]
  by_cases c : hb = b
  · have lt : b < (ended Y p m).size := by
      unfold ended Layout.clearState
      rw [Array.size_modify, freeAll_size]
      exact (Array.getElem?_eq_some_iff.mp hx).1
    rw [ite_eq_left c, Array.getElem?_eq_getElem lt]
    exact ⟨_, rfl, rfl⟩
  · unfold blocks at h
    rw [List.mem_append, List.mem_singleton] at h
    have h := h.resolve_right (Ne.symm c)
    rw [ite_eq_right c, ended_get b (fun d => c (e ▸ d.symm)), ite_eq_left h, hx]
    exact ⟨_, rfl, rfl⟩

/-- The frees write no byte but `strm->state`. -/
theorem gone_at {hb b o : Nat} {bs : List Byte} (e : Y.sb = hb) (h : At m b o bs) (ne : b ≠ hb) :
    At (gone hb Y p m) b o bs := by
  obtain ⟨x, hx, le, r⟩ := h
  unfold gone
  have g := ended_get (p := p) (m := m) b (e ▸ ne)
  by_cases c : b ∈ (targets (endLayout Y p)).map (·.block)
  · rw [ite_eq_left c, hx] at g
    exact ⟨_, (freed_other ne).trans g, le, r⟩
  · rw [ite_eq_right c, hx] at g
    exact ⟨_, (freed_other ne).trans g, le, r⟩

end Bzip2.Bridge.Fn.BZ2_bzReadClose
