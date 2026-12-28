import fn.BZ2_bzBuffToBuffDecompress.Heap
import fn.BZ2_bzDecompress.HeapArrays

/-!
# The frees of `BZ2_bzDecompressEnd`, from the contract of `malloc` and `free`

`BZ2_bzDecompressEnd` frees `tt`, `ll16` and `ll4` when they are not null, and then the `DState`
(`bzlib.c:870-874`), each with `default_bzfree`, which calls `free` (`bzlib.c:111`).

`Held E s st` is the allocator's side of it: each block that `st` owns is the base of a live heap
object, no two are the same, none is the stream's object, and the stream has `default_bzfree` and
a null `opaque`. `Held.release`: a free of an owned block keeps it. `teardown`: with `Held` for the
blocks of `d` (`targets d`), whichever of the three workspaces there are, `TeardownSpec` holds.
`free_spares`: and the frees leave the `DState` and the stream alone.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (PState At Reg)
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (Layout Address Allocator AllocatorState FreeSpec
  TeardownSpec ReadsPtr)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (FreesSpare Spared endLayout)

/-- `m` with the lifetime of object `b` ended. -/
def freed (b : Nat) (m : Mem) : Mem := m.modify b fun o => { o with live := false }

theorem freed_get (b : Nat) (m : Mem) (b' : Nat) : (freed b m)[b']? =
    if b = b' then m[b']?.map fun o => { o with live := false } else m[b']? := by
  unfold freed
  rw [Array.getElem?_modify]

theorem freed_other {b b' : Nat} {m : Mem} (h : b' ≠ b) : (freed b m)[b']? = m[b']? := by
  rw [freed_get, ite_eq_right (Ne.symm h)]

theorem set!_freed {m : Mem} {b : Nat} {obj : Obj} (h : m[b]? = some obj) :
    m.set! b { obj with live := false } = freed b m := by
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  refine Array.ext_getElem? fun i => ?_
  rw [freed_get, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases e : b = i
  · subst e; simp [lt]
  · simp [e]

/-- A write keeps the bytes outside it. -/
theorem writeBytes_other {a : Array Byte} {o : Nat} {bs : List Byte} {k : Nat}
    (h : ¬ (o ≤ k ∧ k < o + bs.length)) : (writeBytes a o bs)[k]? = a[k]? := by
  have size := BZ2_hbCreateDecodeTables.writeBytes_size a o bs
  by_cases hk : k < a.size
  · have e := BZ2_hbCreateDecodeTables.writeBytes_get! a o bs k hk
    rw [ite_eq_right h, getElem!_pos _ k (by omega), getElem!_pos _ k hk] at e
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hk, e]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- And a read of bytes outside it. -/
theorem readBytes_writeBytes {a : Array Byte} {o i n : Nat} {bs : List Byte}
    (h : o + bs.length ≤ i ∨ i + n ≤ o) : readBytes (writeBytes a o bs) i n = readBytes a i n :=
  BZ2_bzDecompress.readBytes_congr (BZ2_hbCreateDecodeTables.writeBytes_size a o bs)
    fun _ _ _ => writeBytes_other fun _ => by omega

/-- And a pointer slot outside it, in the object written. -/
theorem readsPtr_write {m : Mem} {s : Address} {o f : Nat} {q : Ptr} {bs : List Byte}
    (h : o + bs.length ≤ s.offset + f ∨ s.offset + f + 8 ≤ o) (r : ReadsPtr m s f q) :
    ReadsPtr (m.modify s.block fun x => { x with bytes := writeBytes x.bytes o bs }) s f q := by
  obtain ⟨x, hx, ⟨⟨l, a, z⟩, v⟩⟩ := r
  refine ⟨{ x with bytes := writeBytes x.bytes o bs },
    by rw [Array.getElem?_modify, ite_eq_left rfl, hx, Option.map_some], ⟨⟨l, a, ?_⟩, ?_⟩⟩
  · rw [BZ2_hbCreateDecodeTables.writeBytes_size]; exact z
  · rw [← v]
    exact congrArg decodePtr (readBytes_writeBytes h)

/-- A write leaves the live stack objects as they are. -/
theorem same_write (m : Mem) (b o : Nat) (bs : List Byte) :
    Mem.Same m (m.modify b fun x => { x with bytes := writeBytes x.bytes o bs }) :=
  ⟨by simp, Mem.stackSize_modify m b (fun x => { x with bytes := writeBytes x.bytes o bs })
    fun _ => ⟨rfl, rfl, BZ2_hbCreateDecodeTables.writeBytes_size _ _ _⟩⟩

/-- Memory with every block of `st` still allocated, for the stream at `s`. -/
structure Held (E : Env) (s : Address) (st : AllocatorState) : Prop where
  base : ∀ p ∈ st.owned, p.offset = 0
  live : ∀ p ∈ st.owned, ∃ o, st.memory[p.block]? = some o ∧ o.kind = .heap ∧ o.live = true
  nodup : st.owned.Nodup
  apart : ∀ p ∈ st.owned, p.block ≠ s.block
  room : StackRoom E st.memory 0
  free : ReadsPtr st.memory s 64 (.fn "default_bzfree")
  context : ReadsPtr st.memory s 72 .null

/-- `malloc` and `free` as `BZ2_bzDecompressEnd`'s `Allocator`. -/
def allocator (E : Env) (s : Address) : Allocator :=
  { free := fun p m => freed p.block m, Represents := Held E s }

theorem stackRoom_freed {E : Env} {m : Mem} {b : Nat} {o : Obj} {X : Nat} (h : StackRoom E m X)
    (ho : m[b]? = some o) (heap : o.kind = .heap) : StackRoom E (freed b m) X := by
  refine h.of_same ⟨by simp [freed], fun i => ?_⟩
  unfold Mem.stackSize
  by_cases e : i = b
  · subst e
    rw [freed_get, ite_eq_left rfl, ho]
    simp [heap]
  · rw [freed_other e]

/-- **A free of an owned block** leaves the others allocated. -/
theorem Held.release {E : Env} {s : Address} {st : AllocatorState} (h : Held E s st) {p : Address}
    (hp : p ∈ st.owned) : Held E s ((allocator E s).release st (some p)) := by
  have keep : ∀ {b'}, b' ≠ p.block → (freed p.block st.memory)[b']? = st.memory[b']? := freed_other
  have sub : ∀ q ∈ st.owned.erase p, q ∈ st.owned ∧ q.block ≠ p.block := by
    intro q hq
    have ⟨ne, mem⟩ := (h.nodup.mem_erase_iff).mp hq
    refine ⟨mem, fun e => ne ?_⟩
    have o1 := h.base q mem
    have o2 := h.base p hp
    cases p; cases q
    simp_all
  obtain ⟨o, ho, hk, _⟩ := h.live p hp
  have ns : s.block ≠ p.block := (h.apart p hp).symm
  refine
    { base := fun q hq => h.base q (sub q hq).1
      live := fun q hq => by
        obtain ⟨x, hx, r⟩ := h.live q (sub q hq).1
        exact ⟨x, (keep (sub q hq).2).trans hx, r⟩
      nodup := h.nodup.erase p
      apart := fun q hq => h.apart q (sub q hq).1
      room := stackRoom_freed h.room ho hk
      free := ?_, context := ?_ }
  · obtain ⟨x, hx, r⟩ := h.free
    exact ⟨x, (keep ns).trans hx, r⟩
  · obtain ⟨x, hx, r⟩ := h.context
    exact ⟨x, (keep ns).trans hx, r⟩

/-- **One guarded free** (`bzlib.c:870-874`): `default_bzfree`, through its `Spec`, on an owned
block. -/
theorem Held.freeSpec {E : Env} {m0 : Mem} (heap : Heap E m0)
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) {d : Layout} {st : AllocatorState}
    {p : Address} (hp : p ∈ st.owned) : FreeSpec E d (allocator E d.stream) st p := by
  refine ⟨hp, fun h => Held.release h hp,
    fun h => ⟨"default_bzfree", .null, Or.inl rfl, h.free, h.context, ?_⟩⟩
  obtain ⟨o, ho, hk, hl⟩ := Held.live h p hp
  have e : p.ptr = .mem p.block 0 := by
    unfold Address.ptr
    rw [Held.base h p hp]
    rfl
  have us : Usable st.memory p.ptr := by rw [e]; exact usable_mem ho hl
  have fr : default_bzfree.Free E p.ptr st.memory (freed p.block st.memory) := by
    unfold default_bzfree.Free
    rw [e, heap.free _ _ o ho hk hl, set!_freed ho]
  rw [run_callExt]
  · exact dfree.2 .null p.ptr _ _ h.room (by rw [e]; exact fun c => by cases c) us fr
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact usable_null st.memory
    · exact us

/-- `strm->state = NULL` (`bzlib.c:875`) keeps it. -/
theorem Held.clear {E : Env} {d : Layout} {st : AllocatorState} (h : Held E d.stream st) :
    Held E d.stream { st with memory := d.clearState st.memory } := by
  obtain ⟨m, owned, fail⟩ := st
  have get : ∀ b, b ≠ d.stream.block → (d.clearState m)[b]? = m[b]? := by
    intro b hb
    unfold Layout.clearState
    rw [Array.getElem?_modify, ite_eq_right (Ne.symm hb)]
  have slot : ∀ f q, (f = 64 ∨ f = 72) → ReadsPtr m d.stream f q →
      ReadsPtr (d.clearState m) d.stream f q := fun f q hf r => by
    unfold Layout.clearState
    exact readsPtr_write (by rw [BZ2_decompress.encodePtr_length]; omega) r
  exact
    { base := h.base
      live := fun p hp => by
        obtain ⟨o, ho, r⟩ := h.live p hp
        exact ⟨o, (get _ (h.apart p hp)).trans ho, r⟩
      nodup := h.nodup, apart := h.apart
      room := h.room.of_same (same_write m _ _ _)
      free := slot 64 _ (Or.inl rfl) h.free
      context := slot 72 _ (Or.inr rfl) h.context }

/-- The blocks that `BZ2_bzDecompressEnd` frees, in its order. -/
def targets (d : Layout) : List Address :=
  d.tt.toList ++ d.ll16.toList ++ d.ll4.toList ++ [d.state]

/-- The new ownership postcondition supplies the live block bases needed for teardown. -/
theorem held_of_heapArrays (E : Env) (L : BZ2_decompress.Layout) (p : PState) (m : Mem)
    (arrays : BZ2_bzDecompress.HeapArrays L p m)
    (state : BZ2_bzDecompress.HeapObject m L.db L.d 64144)
    (room : StackRoom E m 0)
    (free : ReadsPtr m ⟨L.sb, L.s⟩ 64 (.fn "default_bzfree"))
    (context : ReadsPtr m ⟨L.sb, L.s⟩ 72 .null) :
    Held E ⟨L.sb, L.s⟩
      ⟨m, targets (endLayout L p), none⟩ := by
  have tt := arrays.tt
  have ll16 := arrays.ll16
  have ll4 := arrays.ll4
  have one := arrays.one
  have pair := arrays.pair
  have ds := arrays.state
  have liveObj {b o n : Nat} (h : BZ2_bzDecompress.HeapObject m b o n) :
      ∃ obj, m[b]? = some obj ∧ obj.kind = .heap ∧ obj.live = true := by
    obtain ⟨_, obj, hb, hl, _, hk, _⟩ := h
    exact ⟨obj, hb, hk, hl⟩
  have stateLive := liveObj state
  have ttLive : p.hasTt = true → ∃ obj, m[L.tb]? = some obj ∧
      obj.kind = .heap ∧ obj.live = true := fun e => liveObj (arrays.tt e).1
  have ll16Live : p.hasLl16 = true → ∃ obj, m[L.tb]? = some obj ∧
      obj.kind = .heap ∧ obj.live = true := fun e => liveObj (arrays.ll16 e).1
  have ll4Live : p.hasLl4 = true → ∃ obj, m[L.lb]? = some obj ∧
      obj.kind = .heap ∧ obj.live = true := fun e => liveObj (arrays.ll4 e).1
  refine ⟨?_, ?_, ?_, ?_, room, free, context⟩
  all_goals
    simp only [targets, endLayout, Option.toList] at *
    cases ht : p.hasTt <;> cases h16 : p.hasLl16 <;> cases h4 : p.hasLl4 <;>
      simp_all [BZ2_bzDecompress.HeapObject, List.nodup_cons, List.mem_cons]

/-- **`TeardownSpec`, for every combination of workspaces.** -/
theorem teardown {E : Env} {m0 : Mem} (heap : Heap E m0)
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
      tt := fun p hp => Held.freeSpec heap dfree ?_
      ll16 := fun p hp => Held.freeSpec heap dfree ?_
      ll4 := fun p hp => Held.freeSpec heap dfree ?_
      state := Held.freeSpec heap dfree ?_
      clear := clear }
  all_goals
    cases tt <;> cases ll16 <;> cases ll4 <;>
      simp_all [targets, Layout.afterTt, Layout.afterLl16, Layout.afterLl4, Allocator.release,
        List.nodup_cons, Ne.symm]

/-! ## The frees and the two objects that are read between them -/

theorem spared_freed {m : Mem} {b b' o n : Nat} (h : b ≠ b') : Spared m (freed b' m) b o n where
  reg := fun ⟨x, hx, r⟩ => ⟨x, (freed_other h).trans hx, r⟩
  at_ := fun _ _ ⟨x, hx, r⟩ _ _ => ⟨x, (freed_other h).trans hx, r⟩

/-- **The frees leave the `DState` and the stream alone** (`FreesSpare`), when the workspaces are
in other objects than those two. -/
theorem free_spares {E : Env} {L : BZ2_decompress.Layout} {p : PState} {st : AllocatorState}
    (tb : p.hasTt = true ∨ p.hasLl16 = true → L.tb ≠ L.db ∧ L.tb ≠ L.sb)
    (lb : p.hasLl4 = true → L.lb ≠ L.db ∧ L.lb ≠ L.sb) (ds : L.db ≠ L.sb) :
    FreesSpare L p (allocator E ⟨L.sb, L.s⟩) st := by
  have one : ∀ (c : Bool) (b o : Nat) (x : AllocatorState),
      (c = true → b ≠ L.db ∧ b ≠ L.sb) →
      Spared x.memory ((allocator E ⟨L.sb, L.s⟩).release x
        (if c then some ⟨b, o⟩ else none)).memory L.db L.d 64144 ∧
      Spared x.memory ((allocator E ⟨L.sb, L.s⟩).release x
        (if c then some ⟨b, o⟩ else none)).memory L.sb L.s 80 := by
    intro c b o x h
    cases c
    · exact ⟨Spared.refl _ _ _ _, Spared.refl _ _ _ _⟩
    · exact ⟨spared_freed (h rfl).1.symm, spared_freed (h rfl).2.symm⟩
  exact ⟨one _ _ _ _ fun e => tb (Or.inl e), one _ _ _ _ fun e => tb (Or.inr e),
    one _ _ _ _ lb, spared_freed ds.symm⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
