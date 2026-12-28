import fn.BZ2_bzBuffToBuffCompress.Heap
import fn.BZ2_bzBuffToBuffCompress.Call

/-! Compressor teardown with the default allocator (bzlib.c:471-483).
The two End contracts use different Address and AllocatorState types.
Adapt the buffer decompressor's ownership invariant to the compression types. -/
namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzCompressEnd (Address AllocatorState ReadsPtr Allocator FreeSpec Layout TeardownSpec
  ClosePre)
open BZ2_bzBuffToBuffDecompress (freed freed_other freed_get set!_freed stackRoom_freed
  same_write readBytes_writeBytes)

theorem readsPtr_write {m : Mem} {s : Address} {o f : Nat} {q : Ptr} {bs : List Byte}
    (h : o + bs.length ≤ s.offset + f ∨ s.offset + f + 8 ≤ o) (r : ReadsPtr m s f q) :
    ReadsPtr (m.modify s.block fun x => { x with bytes := writeBytes x.bytes o bs }) s f q := by
  obtain ⟨x, hx, ⟨⟨l, a, z⟩, v⟩⟩ := r
  refine ⟨{ x with bytes := writeBytes x.bytes o bs },
    by rw [Array.getElem?_modify, ite_eq_left rfl, hx, Option.map_some], ⟨⟨l, a, ?_⟩, ?_⟩⟩
  · rw [BZ2_hbCreateDecodeTables.writeBytes_size]; exact z
  · rw [← v]
    exact congrArg decodePtr (readBytes_writeBytes h)

/-- The live blocks still owned by this stream and its installed callback. -/
structure Held (E : Env) (s : Address) (st : AllocatorState) : Prop where
  base : ∀ p ∈ st.owned, p.offset = 0
  live : ∀ p ∈ st.owned, ∃ o, st.memory[p.block]? = some o ∧ o.kind = .heap ∧ o.live = true
  nodup : st.owned.Nodup
  apart : ∀ p ∈ st.owned, p.block ≠ s.block
  room : StackRoom E st.memory 0
  free : ReadsPtr st.memory s 64 (.fn "default_bzfree")
  context : ReadsPtr st.memory s 72 .null

def allocator (E : Env) (s : Address) : Allocator :=
  { free := fun p m => freed p.block m, Represents := Held E s }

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

/-- **One guarded free** (`bzlib.c:476-479`): `default_bzfree`, through its `Spec`, on an owned
block. -/
theorem Held.freeSpec {E : Env} {m0 : Mem} (heap : Heap E m0)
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
    rw [e, heap.free _ _ o ho hk hl, set!_freed ho]
  rw [run_callExt]
  · exact dfree.2 .null p.ptr _ _ h.room (by rw [e]; exact fun c => by cases c) us fr
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact usable_null st.memory
    · exact us

/-- `strm->state = NULL` (`bzlib.c:481`) keeps it. -/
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
    exact readsPtr_write (by rw [BZ2_bzCompressInit.encodePtr_length]; omega) r
  exact
    { base := h.base
      live := fun p hp => by
        obtain ⟨o, ho, r⟩ := h.live p hp
        exact ⟨o, (get _ (h.apart p hp)).trans ho, r⟩
      nodup := h.nodup, apart := h.apart
      room := h.room.of_same (same_write m _ _ _)
      free := slot 64 _ (Or.inl rfl) h.free
      context := slot 72 _ (Or.inr rfl) h.context }


def localAddr (m : Mem) (i : Nat) : Address := ⟨m.size + i, 0⟩

def ending (m : Mem) : Layout :=
  ⟨localAddr m 0, localAddr m 1, some (localAddr m 2), some (localAddr m 3), some (localAddr m 4)⟩

def owned (m u : Mem) : AllocatorState :=
  ⟨u, [localAddr m 2, localAddr m 3, localAddr m 4, localAddr m 1], none⟩

def released (m u : Mem) : Mem :=
  freed (m.size + 1) (freed (m.size + 4) (freed (m.size + 3) (freed (m.size + 2) u)))

def closed (m u : Mem) := (ending m).clearState (released m u)

variable {E : Env} {m t u w : Mem} {a : Args}

theorem teardown (heap : Heap E m) (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (h : Held E (localAddr m 0) (owned m u)) :
    TeardownSpec E (ending m) (allocator E (localAddr m 0)) (owned m u) := by
  refine ⟨h, h.nodup, ?_, ?_, ?_, ?_, fun x => Held.clear (d := ending m) x⟩
  · rintro p hp
    obtain rfl : localAddr m 2 = p := Option.some.inj hp
    exact Held.freeSpec heap df (by simp [owned])
  · rintro p hp
    obtain rfl : localAddr m 3 = p := Option.some.inj hp
    apply Held.freeSpec heap df
    simp [Layout.afterArr1, ending, Allocator.release, owned]
  · rintro p hp
    obtain rfl : localAddr m 4 = p := Option.some.inj hp
    apply Held.freeSpec heap df
    simp [Layout.afterArr2, Layout.afterArr1, ending, Allocator.release, owned]
  · apply Held.freeSpec heap df
    simp [Layout.afterFtab, Layout.afterArr2, Layout.afterArr1, ending, Allocator.release, owned]

/-- The length update, when present, changes only a caller object. -/
def Kept (m u w : Mem) : Prop := ∀ b, m.size ≤ b → w[b]? = u[b]?

theorem read_kept {b : Address} {i : Nat} {p : Ptr} (h : ReadsPtr u b i p)
    (eq : w[b.block]? = u[b.block]?) : ReadsPtr w b i p := by
  unfold ReadsPtr
  rw [eq]
  exact h

theorem close_pre (d : Done E m a t u) (k : Kept m u w) :
    ClosePre (ending m) (allocator E (localAddr m 0)) (owned m w) := by
  have s : w[m.size]? = u[m.size]? := k _ le_rfl
  have st := k (m.size + 1) (by omega)
  refine ⟨read_kept d.fields.state s, read_kept d.fields.back st,
    read_kept d.fields.arr1 st, read_kept d.fields.arr2 ?_, read_kept d.fields.ftab ?_,
    read_kept d.fields.state ?_, ?_⟩
  · change (freed (m.size + 2) w)[m.size + 1]? = _
    rw [freed_other (by omega)]
    exact st
  · change (freed (m.size + 3) (freed (m.size + 2) w))[m.size + 1]? = _
    rw [freed_other (by omega), freed_other (by omega)]
    exact st
  · change (freed (m.size + 4) (freed (m.size + 3) (freed (m.size + 2) w)))[m.size]? = _
    rw [freed_other (by omega), freed_other (by omega), freed_other (by omega)]
    exact s
  · obtain ⟨o, e, h⟩ := d.fields.clear
    refine ⟨o, ?_, h⟩
    change (released m w)[m.size]? = _
    unfold released
    rw [freed_other (by omega), freed_other (by omega), freed_other (by omega),
      freed_other (by omega), s]
    exact e

theorem Done.held (d : Done E m a t u) (k : Kept m u w) (room : StackRoom E w 0) :
    Held E (localAddr m 0) (owned m w) := by
  have live (b : Nat) (lo : m.size < b) (hi : b < m.size + 5) :
      ∃ o, w[b]? = some o ∧ o.kind = .heap ∧ o.live = true := by
    obtain ⟨x, e, hk, hl⟩ := d.made.heap b lo (by rw [d.size]; exact hi)
    obtain ⟨_, e', _⟩ := d.grown.old _ _ e
    exact ⟨_, (k b lo.le).trans e', hk, hl⟩
  have s := k m.size le_rfl
  refine ⟨?_, ?_, ?_, ?_, room, read_kept d.fields.free s, read_kept d.fields.context s⟩
  · simp [owned, localAddr]
  · simp only [owned, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      localAddr]
    exact ⟨live _ (by omega) (by omega), live _ (by omega) (by omega),
      live _ (by omega) (by omega), live _ (by omega) (by omega)⟩
  · simp [owned, localAddr]
  · simp [owned, localAddr]

theorem close_call (heap : Heap E m) (df : default_bzfree.Spec E (E.call "default_bzfree"))
    (he : BZ2_bzCompressEnd.Spec E (E.call "BZ2_bzCompressEnd"))
    (d : Done E m a t u) (k : Kept m u w) (room : StackRoom E w 0) :
    (E.call "BZ2_bzCompressEnd" [.ptr (base m.size).ptr]).run w =
      .ok (.int 32 (Bits.ofBitVec 0), closed m w) := by
  have td := teardown heap df (d.held k room)
  have ret := (he.2 (ending m) (allocator E (localAddr m 0)) (owned m w) room (close_pre d k) td).1
  simp only [Layout.closedState, Layout.afterFrees, Layout.afterFtab, Layout.afterArr2,
    Layout.afterArr1, Layout.arg, Allocator.release, allocator, ending, owned, localAddr,
    Option.elim, closed, released] at ret ⊢
  exact ret

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
