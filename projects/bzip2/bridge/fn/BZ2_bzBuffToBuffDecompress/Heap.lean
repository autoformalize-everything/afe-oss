import fn.BZ2_bzDecompress.Spec
import fn.BZ2_bzDecompressInit.Spec
import fn.BZ2_bzDecompressEnd.Spec
import fn.BZ2_decompress.StateEnv
import fn.default_bzfree.Spec

/-!
# One contract for `malloc` and `free`, and what the three callees ask of it

`BZ2_bzBuffToBuffDecompress` leaves `bzalloc` and `bzfree` null (`bzlib.c:1319-1321`), so
`BZ2_bzDecompressInit` installs `default_bzalloc` and `default_bzfree` (`bzlib.c:505-506`), which
call `malloc` and `free` (`bzlib.c:104`, `bzlib.c:111`).

`Heap E m0` is all that is assumed of the two, from the caller's memory `m0`:
* `malloc`, asked for at most 3,600,000 bytes (the largest block array, `decompress.c:218`), in any
  memory that can be made of `m0` the way this function makes its memories (`Later`), returns a new
  heap object of that size with no byte defined. So allocations succeed;
* `free` of the base of a live heap object ends its lifetime and changes nothing else.

From it:
* `init_allocation`: `Allocation.Call`, `Room` and `Matches`, for `BZ2_bzDecompressInit`;
* `header_call`: `HeaderCall` (`AllocationCalls` and `HeapApart`), for `BZ2_bzDecompress`, with no
  byte of the allocator's own (`L.heap` is empty);
* `teardown`: `TeardownSpec`, for `BZ2_bzDecompressEnd`, for every combination of workspaces, when
  each block is the base of a live heap object (`Owned`);
* `free_spares`: the same frees leave the `DState` and the stream alone (`FreesSpare`).

`heap_extAt`: the bridge's libc meets it wherever its placement is valid. `heap_default`
(`DefaultMalloc.lean`): with the default placements it is valid in every memory that `Later`
describes.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Layout PState At Reg Preserves Frame GrowingFrame Allocates
  AllocationCalls HeapApart IntStorage IntBytes Own kept Disj BeforeAlloc frame_put)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Allocation Callbacks StreamPre Region)

/-- The most that one call of `malloc` is asked for: `4 * 900000` bytes, for `tt` at level 9
(`decompress.c:218`). -/
def maxBlock : Nat := 3600000

/-- A new heap block of `n` bytes, none of them defined, at address `a`. -/
def block (n a : Nat) : Obj := { bytes := Array.replicate n .undef, kind := .heap, addr := some a }

/-- A new stack object of `n` bytes at address `a`, none of them defined (`alloca`). -/
def stackObj (n a : Nat) : Obj :=
  { bytes := Array.replicate n .undef, kind := .stack, addr := some a }

/-- A memory this function can call `malloc` in, from the caller's `m0`: `m0`, changed by
* stores (`frame`): every object keeps its size, kind, liveness and address;
* stack objects where `alloca` puts them, at `E.stackPlace m n` in the memory `m` before them
  (`stack`): the `bz_stream` and `pos`;
* blocks where `malloc` put them, each the result of a call of `E.call "malloc"` (`heap`): the
  `DState` and the block arrays.

At most five objects are new, of at most `maxBlock` bytes each (`Later.few`, `Later.small`). So the
address of every new object is one that `alloca` or `malloc` chose: none is at an address that
neither would give. -/
inductive Later (E : Env) (m0 : Mem) : Mem → Prop
  | refl : Later E m0 m0
  | frame {m m' : Mem} {W : Nat → Nat → Prop} : Later E m0 m → Frame W m m' → Later E m0 m'
  | stack {m : Mem} {n : Nat} : Later E m0 m → m.size < m0.size + 5 → n ≤ maxBlock →
      Later E m0 (m.push (stackObj n (E.stackPlace m n)))
  | heap {m : Mem} {n a : Nat} : Later E m0 m → m.size < m0.size + 5 → n ≤ maxBlock →
      (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
        .ok (.ptr (.mem m.size 0), m.push (block n a)) →
      Later E m0 (m.push (block n a))

/-- **The contract of `malloc` and `free`**, from the caller's memory `m0`. -/
structure Heap (E : Env) (m0 : Mem) : Prop where
  malloc : ∀ m n, Later E m0 m → n ≤ maxBlock → ∃ a,
    (E.call "malloc" [.int 64 (Bits.ofBitVec (BitVec.ofNat 64 n))]).run m =
      .ok (.ptr (.mem m.size 0), m.push (block n a))
  free : ∀ (m : Mem) b obj, m[b]? = some obj → obj.kind = .heap → obj.live = true →
    (E.call "free" [.ptr (.mem b 0)]).run m = .ok (.void, m.set! b { obj with live := false })

/-- **`Libc.extAt` meets the contract wherever its placement is valid**: whatever the placement,
if the address it gives is one C allows in each memory that `Later` speaks of. -/
theorem heap_extAt {E : Env} {m0 : Mem} {place : Placement} {base : Nat}
    {other : String → List Val → M Val}
    (hE : ∀ f args, f = "malloc" ∨ f = "free" → E.call f args = Libc.extAt place other f args base)
    (valid : ∀ m n, Later E m0 m → n ≤ maxBlock → Placement.valid base m n (place m n) = true) :
    Heap E m0 := by
  refine ⟨fun m n later hn => ⟨place m n, ?_⟩, fun m b obj hb hk hl => ?_⟩
  · have hz : (BitVec.ofNat 64 n).toNat = n := by
      unfold maxBlock at hn
      rw [BitVec.toNat_ofNat]
      omega
    have ok := valid m n later hn
    rw [hE _ _ (Or.inl rfl)]
    unfold Libc.extAt Libc.mallocAt
    simp only [Val.asInt, ↓reduceDIte, run_bind, run_pure,
      Bits.run_defd (a := Bits.ofBitVec _) _ _ rfl, Bits.ofBitVec_val, run_get, hz, ok]
    rfl
  · rw [hE _ _ (Or.inr rfl)]
    exact default_bzfree.libc_free_live other m b obj hb hk hl

/-! ## `Later` -/

/-- Pushing an object leaves the old ones. -/
theorem preserves_push (m : Mem) (obj : Obj) : Preserves (fun _ _ => True) m (m.push obj) :=
  fun b x hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨x, by rw [Array.getElem?_push, ite_eq_right (by omega), hb], rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl⟩

/-- The objects of `m0` have their metadata. -/
theorem Later.old {E : Env} {m0 m : Mem} (h : Later E m0 m) :
    Preserves (fun _ _ => True) m0 m := by
  induction h with
  | refl => exact (Frame.refl _ _).obj
  | frame _ F ih => exact ih.trans (F.mono fun _ _ _ => trivial).obj
  | stack _ _ _ ih => exact ih.trans (preserves_push _ _)
  | heap _ _ _ _ ih => exact ih.trans (preserves_push _ _)

/-- At most five objects are new. -/
theorem Later.few {E : Env} {m0 m : Mem} (h : Later E m0 m) : m.size ≤ m0.size + 5 := by
  induction h with
  | refl => omega
  | frame _ F ih => rw [F.size]; exact ih
  | stack _ few _ _ => rw [Array.size_push]; omega
  | heap _ few _ _ _ => rw [Array.size_push]; omega

/-- No new object is larger than `maxBlock`. -/
theorem Later.small {E : Env} {m0 m : Mem} (h : Later E m0 m) :
    ∀ b obj, m0.size ≤ b → m[b]? = some obj → obj.bytes.size ≤ maxBlock := by
  have push : ∀ (m : Mem) (o : Obj), o.bytes.size ≤ maxBlock →
      (∀ b obj, m0.size ≤ b → m[b]? = some obj → obj.bytes.size ≤ maxBlock) →
      ∀ b obj, m0.size ≤ b → (m.push o)[b]? = some obj → obj.bytes.size ≤ maxBlock := by
    intro m o ho ih b x h0 hb
    rw [Array.getElem?_push] at hb
    split at hb
    · cases hb; exact ho
    · exact ih b x h0 hb
  induction h with
  | refl =>
    intro b obj h hb
    rw [Array.getElem?_eq_none h] at hb
    cases hb
  | @frame m m' W _ F ih =>
    intro b obj h0 hb
    have lt : b < m.size := F.size ▸ (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨o', h2, _, _, _, s2, _⟩ := F.obj b m[b] (Array.getElem?_eq_getElem lt)
    rw [hb, Option.some.injEq] at h2
    subst h2
    rw [s2]
    exact ih b _ h0 (Array.getElem?_eq_getElem lt)
  | stack _ _ hn ih => exact push _ _ (by simpa [stackObj] using hn) ih
  | heap _ _ hn _ ih => exact push _ _ (by simpa [block] using hn) ih

/-! ## The allocations -/

/-- An allocation of the Oracle's allocator, when none is to fail. -/
theorem take_some {a : Bzip2.Oracle.Stream.Alloc} (h : a.failIn = none) :
    a.take = some { a with live := a.live + 1 } := by
  unfold Bzip2.Oracle.Stream.Alloc.take
  rw [h]

/-- The outcome of one `malloc(n)`. -/
def allocation (m : Mem) (n a : Nat) (o : Bzip2.Oracle.Stream.Alloc) : Allocation :=
  { memory := m.push (block n a), target := some ⟨m.size, 0⟩
    after := { o with live := o.live + 1 } }

/-- `malloc`, as `default_bzalloc` calls it (`bzlib.c:104`). While there is room for another new
object, the memory it leaves is again one of `Later`. -/
theorem Heap.default {E : Env} {m0 m : Mem} (h : Heap E m0) (later : Later E m0 m) {n : Nat}
    (hn : n ≤ maxBlock) : ∃ a, default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m (.mem m.size 0)
      (m.push (block n a)) ∧ (m.size < m0.size + 5 → Later E m0 (m.push (block n a))) := by
  obtain ⟨a, e⟩ := h.malloc m n later hn
  refine ⟨a, ?_, fun few => later.heap few hn e⟩
  have hb : default_bzalloc.bytes (BitVec.ofNat 32 n) 1 = BitVec.ofNat 64 n := by
    unfold default_bzalloc.bytes
    unfold maxBlock at hn
    rw [BZ2_hbCreateDecodeTables.toInt_ofNat32 n (by omega),
      show (1 : BitVec 32).toInt = 1 from rfl, Int.mul_one]
    exact BitVec.ofInt_natCast ..
  unfold default_bzalloc.Malloc
  rw [hb]
  exact e

/-- One allocation of `BZ2_decompress` (`decompress.c:212-218`): `Allocates`, and the bytes may be
loaded. -/
theorem Heap.allocates {E : Env} {m0 m : Mem} (h : Heap E m0) (later : Later E m0 m) {L : Layout}
    (name : L.allocName = "default_bzalloc")
    (owns : ∀ b n a, L.owns b 0 .heap n (some a))
    {a : Bzip2.Oracle.Stream.Alloc} (nf : a.failIn = none)
    {n : Nat} (hn : n ≤ maxBlock) :
    ∃ x, Allocates E L a n m (allocation m n x a) ∧ IntStorage (allocation m n x a) n ∧
      (m.size < m0.size + 5 → Later E m0 (allocation m n x a).memory) := by
  obtain ⟨x, run, next⟩ := h.default later hn
  refine ⟨x, ⟨Or.inl name, ?_, ?_, ⟨⟨by simp [allocation], fun b => ?_⟩, ?_⟩, ?_, ?_⟩,
    ?_, next⟩
  · rw [ite_eq_left name]
    exact run
  · unfold Allocation.Matches
    rw [take_some nf]
    exact ⟨rfl, rfl⟩
  · show Mem.stackSize (m.push (block n x)) b = _
    rw [Mem.stackSize_push]
    split
    · rename_i e
      rw [ite_eq_right (by simp [block]), e, Mem.stackSize_of_ge (le_refl _)]
    · rfl
  · intro b o hb
    have := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨o, by simp only [allocation]; rw [Array.getElem?_push, ite_eq_right (by omega), hb],
      rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  · rintro d ⟨⟩
    exact ⟨⟨rfl, block n x, Array.getElem?_push_size, rfl, rfl, by simp [block]⟩,
      Or.inl (le_refl _)⟩
  · rintro d ⟨⟩ obj hb
    have : obj = block n x := by
      exact (show block n x = obj by simpa [allocation] using hb).symm
    subst obj
    exact owns _ _ _
  · rintro d ⟨⟩ i hi
    refine ⟨.undef, ⟨block n x, Array.getElem?_push_size, by simp [block]; omega, ?_⟩, rfl⟩
    intro k hk
    have : k = 0 := by simp only [List.length_singleton] at hk; omega
    subst k
    simp [block, hi]

/-- The allocator slots as this function leaves them (`bzlib.c:1319-1321`): all null. -/
def callbacks : Callbacks := { alloc := none, free := none, context := .null }

theorem write_frame (m : Mem) (s : BZ2_bzDecompressInit.Address) (f : Nat) (bs : List Byte) :
    Frame (fun _ _ => True) m (BZ2_bzDecompressInit.write m s f bs) := by
  rw [BZ2_decompress.write_eq_putBytes]
  exact (frame_put m _ _ bs).mono fun _ _ _ => trivial

/-- **What `BZ2_bzDecompressInit` asks of the allocator** (`bzlib.c:508`), and the memory it
leaves is one of `Later`. -/
theorem init_allocation {E : Env} {m0 m : Mem} (h : Heap E m0) (later : Later E m0 m)
    (room : m.size < m0.size + 5) (s : BZ2_bzDecompressInit.Address) (hs : Region m s 80)
    {a : Bzip2.Oracle.Stream.Alloc} (nf : a.failIn = none) :
    ∃ x, let r := allocation (callbacks.installed m s) 64144 x a
      r.Call E callbacks s m ∧ r.Room s ∧ r.Matches a ∧ Later E m0 r.memory := by
  have F : Frame (fun _ _ => True) m (callbacks.installed m s) :=
    (write_frame m s 56 _).trans (write_frame _ s 64 _)
  obtain ⟨x, run, next⟩ := h.default (later.frame F) (n := 64144) (by unfold maxBlock; omega)
  obtain ⟨al, o, ho, live, wr, sz⟩ := hs
  obtain ⟨o', ho', l', w', _, z', _⟩ := F.obj s.block o ho
  have lt := (Array.getElem?_eq_some_iff.mp ho').1
  refine ⟨x, ?_, ?_, ?_, next (by rw [F.size]; exact room)⟩
  · refine ⟨Or.inl rfl, ?_⟩
    rw [ite_eq_left (show callbacks.allocName = "default_bzalloc" from rfl)]
    exact run
  · rintro d ⟨⟩
    refine ⟨⟨al, o', ?_, l'.trans live, w'.trans wr, by omega⟩,
      ⟨rfl, block 64144 x, Array.getElem?_push_size, rfl, rfl, by simp [block]⟩,
      Or.inl (Nat.ne_of_lt lt)⟩
    simp only [allocation]
    rw [Array.getElem?_push, ite_eq_right (by omega), ho']
  · unfold Allocation.Matches
    rw [take_some nf]
    exact ⟨rfl, rfl⟩

/-- **What `BZ2_bzDecompress` asks of the allocator** while the header is being read, in a memory
with at most two new objects (the `bz_stream` and the `DState`): the block arrays of
`decompress.c:211-220`, with no byte of the allocator's own. -/
theorem header_call {E : Env} {m0 m : Mem} (h : Heap E m0) (later : Later E m0 m)
    (few : m.size ≤ m0.size + 2) {L : Layout} (name : L.allocName = "default_bzalloc")
    (owns : ∀ b n a, L.owns b 0 .heap n (some a))
    (none_ : ∀ b k, ¬ L.heap b k) {p : PState} (nf : p.alloc.failIn = none) :
    BZ2_bzDecompress.HeaderCall E L p m := by
  refine ⟨fun p' m' F hk m1 level F1 _ l1 l9 _ => ?_,
    fun k c => (none_ _ _ c).elim, fun k c => (none_ _ _ c).elim, fun k c => (none_ _ _ c).elim,
    fun k _ _ c => none_ _ _ c⟩
  have nf' : p'.alloc.failIn = none := by
    have : p'.alloc = p.alloc := by
      unfold kept at hk
      simp only [Prod.mk.injEq] at hk
      exact hk.2.2.2.2.2.1
    rw [this]; exact nf
  have sz1 : m1.size = m.size + 1 := by rw [F1.size, F.size, Array.size_push]
  have later1 : Later E m0 m1 :=
    ((later.stack (n := 6) (by omega) (by unfold maxBlock; omega)).frame F).frame F1
  dsimp only
  split
  · obtain ⟨x1, al1, _, next⟩ := h.allocates later1 (L := { L with pb := m.size }) name owns nf'
      (n := 2 * (100000 * level)) (by unfold maxBlock; omega)
    let m2 := putBytes (allocation m1 (2 * (100000 * level)) x1 p'.alloc).memory L.db (L.d + 3160)
      (encodePtr (allocation m1 (2 * (100000 * level)) x1 p'.alloc).ptr)
    have sz2 : m2.size = m1.size + 1 := by simp [m2, putBytes, allocation]
    have later2 : Later E m0 m2 := (next (by omega)).frame (frame_put ..)
    obtain ⟨x2, al2, int, _⟩ := h.allocates later2 (L := { L with pb := m.size }) name owns
      (a := { p'.alloc with live := p'.alloc.live + 1 }) nf' (n := (1 + 100000 * level) / 2)
      (by unfold maxBlock; omega)
    refine ⟨_, _, al1, al2, int, ?_⟩
    rintro d1 d2 ⟨⟩ ⟨⟩
    exact Or.inl (by dsimp only; omega)
  · obtain ⟨x, al, _, _⟩ := h.allocates later1 (L := { L with pb := m.size }) name owns nf'
      (n := 4 * (100000 * level)) (by unfold maxBlock; omega)
    exact ⟨_, al⟩

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
