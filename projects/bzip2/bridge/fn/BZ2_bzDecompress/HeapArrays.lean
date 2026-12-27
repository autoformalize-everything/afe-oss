import fn.BZ2_bzDecompress.Spec

/-!
# `BZ2_bzDecompress`: with a heap allocator, what it leaves can be given to `free`

After a call `BZ2_bzDecompressEnd` frees `s->tt`, `s->ll16`, `s->ll4` and then the `DState`
(`bzlib.c:870-877`), and `free` is undefined on anything but the base of a live heap object
(`Libc.free`, `Bzip2/Bridge/Link.lean`). `Closeable.blocks` says of the arrays what the caller's
allocator says, `L.owns`. Here that is that it returns bases of heap objects (`HeapBase`), and the
allocator has no bytes of its own (`L.heap` is empty), as for `malloc` (`allocates_malloc`).

* `Closeable.heapArrays`: each array present is then the base of a live, writable heap object, and
  no two of the arrays, the `DState` and the stream are the same object (`HeapArrays`).
* It takes `Distinct`, which is not about the memory: the `DState` and the stream are two objects,
  no array is in either, the arrays are not empty, and `tt` exists only without the other two.
  It holds at the start (`Distinct.initial`: `BZ2_bzDecompressInit` allocates the `DState` when the stream
  exists, `Distinct.of_new`), and every call passes it on, errors included (`CallPost.distinct`).
* `BZ2_bzDecompress_heapArrays`: the two together, for a call of the lifted function.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState Reg Bytes Disj Shape OwnedRegion cap
  Placed)

/-- The allocator returns bases of heap objects. -/
def HeapBase (owns : Nat → Nat → Kind → Nat → Option Nat → Prop) : Prop :=
  ∀ b o kind size addr, owns b o kind size addr → o = 0 ∧ kind = .heap

/-- The pointer to byte `o` of object `b` is the base of a live, writable heap object of at least
`n` bytes: `free` is defined on it (`HeapObject.free`). -/
def HeapObject (m : Mem) (b o n : Nat) : Prop :=
  o = 0 ∧ ∃ obj, m[b]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧ obj.kind = .heap ∧
    n ≤ obj.bytes.size

/-- What is not about the memory: the objects of the `DState`, the stream and the arrays that `p`
has are apart, and the arrays have a `Shape`. -/
structure Distinct (L : Layout) (p : PState) : Prop where
  state : L.db ≠ L.sb
  arrays : ∀ b k, Arrays L p b k → b ≠ L.db ∧ b ≠ L.sb
  shape : Shape p

/-- **The arrays of the state `p`, for an allocator like `malloc`**: each that exists is the base of
a live heap object, and no two of the arrays, the `DState` and the stream are the same object. -/
structure HeapArrays (L : Layout) (p : PState) (m : Mem) : Prop where
  tt : p.hasTt = true → HeapObject m L.tb L.t (4 * cap p) ∧ L.tb ≠ L.db ∧ L.tb ≠ L.sb
  ll16 : p.hasLl16 = true → HeapObject m L.tb L.t (2 * cap p) ∧ L.tb ≠ L.db ∧ L.tb ≠ L.sb
  ll4 : p.hasLl4 = true → HeapObject m L.lb L.l ((1 + cap p) / 2) ∧ L.lb ≠ L.db ∧ L.lb ≠ L.sb
  /-- `tt` exists only without the other two. -/
  one : p.hasTt = true → p.hasLl16 = false ∧ p.hasLl4 = false
  pair : p.hasLl16 = true → p.hasLl4 = true → L.tb ≠ L.lb
  state : L.db ≠ L.sb

theorem HeapBase.object {owns} (h : HeapBase owns) {m b o n} (r : OwnedRegion owns m b o n) :
    HeapObject m b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := r
  obtain ⟨z, k⟩ := h _ _ _ _ _ ho
  exact ⟨z, obj, hb, hl, hw, k, by omega⟩

/-- `free` is defined on it. -/
theorem HeapObject.free {m : Mem} {b o n : Nat} (h : HeapObject m b o n) :
    ∃ obj, m[b]? = some obj ∧
      (Libc.free (.mem b (o : Int))).run m = .ok ((), m.set! b { obj with live := false }) := by
  obtain ⟨rfl, obj, hb, hl, _, hk, _⟩ := h
  refine ⟨obj, hb, ?_⟩
  simp only [Libc.free, run_bind, run_get, hb, hl, hk, Nat.cast_zero, and_self, ↓reduceIte]
  rfl

/-! ## `Distinct`, from call to call -/

/-- The first state has no array. -/
theorem Distinct.initial {L : Layout} (small : Bool) (state : L.db ≠ L.sb) :
    Distinct L (Bzip2.Bridge.Fn.BZ2_bzDecompressInit.initialState small).parser := by
  refine ⟨state, fun b k h => ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · rcases h with h | h | h <;> cases h
  · cases h

/-- A `DState` that an allocator without bytes of its own returned when the stream existed is
not in the stream's object. -/
theorem Distinct.of_new {L : Layout} {m : Mem} {n : Nat} (empty : ∀ b k, ¬ L.heap b k)
    (stream : L.sb < m.size) (new : Placed L m L.db L.d n) (hn : 0 < n) : L.db ≠ L.sb := by
  rcases new with h | h
  · omega
  · exact absurd (h L.d (Nat.le_refl _) (by omega)) (empty _ _)

/-- A call puts its arrays in new objects, or leaves those there were. -/
theorem Moved.distinct {L L' : Layout} {p p' : PState} {m : Mem} (h : Moved L L' p p' m)
    (d : Distinct L p) (empty : ∀ b k, ¬ L.heap b k) (db : L.db < m.size) (sb : L.sb < m.size) :
    Distinct L' p' := by
  refine ⟨by rw [h.db, h.sb]; exact d.state, fun b k a => ?_, h.shape d.shape⟩
  rw [h.db, h.sb]
  rcases Nat.lt_or_ge b m.size with c | c
  · rcases h.arrays b k c a with a | a
    · exact d.arrays b k a
    · exact absurd a (empty b k)
  · omega

/-- The caller's window for the next call (`Handle.window`) changes nothing of it. -/
theorem Distinct.window {L : Layout} {p : PState} (h : Distinct L p) (pb ib io st : Nat)
    (nx : List Byte) : Distinct (renewLayout L pb ib io st nx) p :=
  ⟨h.state, h.arrays, h.shape⟩

/-- **Every call passes `Distinct` on**, errors included. -/
theorem CallPost.distinct {E : Env}
    {L L' : Layout} {g g' : Ghost} {s : OState} {c : Call} {m m' : Mem}
    {r : Bzip2.Oracle.Stream.Step × OState × Alloc} {rb : Bits 32}
    (post : CallPost E L g s c m r rb L' g' m')
    (h : Handle L g s m) (d : Distinct L s.parser) (empty : ∀ b k, ¬ L.heap b k) :
    Distinct L' r.2.1.parser :=
  post.moved.distinct d empty (lt_of_reg h.closeable.dreg) (lt_of_reg h.closeable.sreg)

/-! ## The arrays -/

/-- **What `BZ2_bzDecompress` leaves can be given to `free`**, in every stage and after an error. -/
theorem Closeable.heapArrays {L : Layout} {p : PState} {m : Mem} (h : Closeable L p m)
    (d : Distinct L p) (base : HeapBase L.owns) : HeapArrays L p m := by
  have big : p.hasTt = true ∨ p.hasLl16 = true ∨ p.hasLl4 = true → 100000 ≤ cap p := fun e => by
    have := d.shape.level e
    unfold cap
    omega
  refine
    { tt := fun e => ⟨base.object (h.blocks.tt e), ?_⟩
      ll16 := fun e => ⟨base.object (h.blocks.ll16 e), ?_⟩
      ll4 := fun e => ⟨base.object (h.blocks.ll4 e), ?_⟩
      one := d.shape.one
      pair := fun e e4 same => ?_
      state := d.state }
  · have := big (Or.inl e)
    exact d.arrays L.tb L.t (Or.inl ⟨e, rfl, Nat.le_refl _, by omega⟩)
  · have := big (Or.inr (Or.inl e))
    exact d.arrays L.tb L.t (Or.inr (Or.inl ⟨e, rfl, Nat.le_refl _, by omega⟩))
  · have := big (Or.inr (Or.inr e))
    exact d.arrays L.lb L.l (Or.inr (Or.inr ⟨e, rfl, Nat.le_refl _, by omega⟩))
  · have := big (Or.inr (Or.inr e4))
    have t0 := (base.object (h.blocks.ll16 e)).1
    have l0 := (base.object (h.blocks.ll4 e4)).1
    have apart := h.blocks.apart e e4
    unfold Disj at apart
    omega

/-- **One call, with an allocator that returns bases of heap objects and has no bytes of its own**:
whatever the call returns, errors and a failed allocation included, each block array present is
the base of a live heap object, no two of the arrays, the `DState` and the stream are the same
object, and the next call starts from the same (`Distinct`). `Distinct L s.parser` holds for the
first call (`Distinct.initial`) and is given by the call before (`Distinct L' ..` here). -/
theorem BZ2_bzDecompress_heapArrays (E : Env) (specs : Specs E) (L : Layout) (g : Ghost)
    (s : OState) (c : Call) (m : Mem) (hstack : StackRoom E m 16) (h : CallPre E L g s c m)
    (base : HeapBase L.owns) (empty : ∀ b k, ¬ L.heap b k) (d : Distinct L s.parser) :
    ∃ k ≤ 32 * (c.inEnd - c.start) + 67, ∃ (rb : Bits 32) (L' : Layout) (g' : Ghost) (m' : Mem),
      (∀ fuel, (lifted E (fuel + k) L.sp).run m = .ok (rb, m')) ∧
      CallPost E L g s c m (stepAt s c.buf c.start c.avail c.room c.alloc) rb L' g' m' ∧
      HeapArrays L' (stepAt s c.buf c.start c.avail c.room c.alloc).2.1.parser m' ∧
      Distinct L' (stepAt s c.buf c.start c.avail c.room c.alloc).2.1.parser ∧
      HeapBase L'.owns ∧ ∀ b k, ¬ L'.heap b k := by
  obtain ⟨k, hk, rb, L', g', m', run, post⟩ := BZ2_bzDecompress_refines E specs L g s c m hstack h
  have d' := post.distinct h.handle d empty
  have base' : HeapBase L'.owns := by rw [post.moved.owns]; exact base
  exact ⟨k, hk, rb, L', g', m', run, post, post.close.heapArrays d' base', d', base', by
    rw [post.moved.heap]; exact empty⟩

end Bzip2.Bridge.Fn.BZ2_bzDecompress
