import fn.BZ2_bzBuffToBuffCompress.Prefix
import fn.BZ2_bzBuffToBuffDecompress.Init
import fn.BZ2_bzCompressInit.Default

/-! The memory at the four allocation sites, and the preconditions of Init.
The first object is the local stream. The next four are the state and workspaces. -/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region StreamPre write)
open BZ2_bzBuffToBuffDecompress (nullCallbacks cleared stream stack_stream_pre)
open BZ2_bzCompressInit
open BZ2_compressBlock (Layout)

abbrev base (b : Nat) : Address := ⟨b, 0⟩

def before (E : Env) (m : Mem) := cleared (m.push (stream E m)) (base m.size)

def installed (E : Env) (m : Mem) := nullCallbacks.installed (before E m) (base m.size)

theorem installed_size (E : Env) (m : Mem) : (installed E m).size = m.size + 1 := by
  simp only [installed, size_installed, before, cleared, size_write, Array.size_push]

theorem installed_old (E : Env) (m : Mem) {b : Nat} (hb : b < m.size) :
    (installed E m)[b]? = m[b]? := by
  have ne : (base m.size).block ≠ b := Nat.ne_of_gt hb
  unfold installed BZ2_bzDecompressInit.Callbacks.installed
    BZ2_bzDecompressInit.Callbacks.withAlloc before cleared
  simp only [nullCallbacks, Option.isNone_none, ↓reduceIte, get?_write_ne ne,
    Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hb)]

/-- One successful default allocation. -/
structure New (E : Env) (m : Mem) (n : Nat) (r : Allocation) (p : Address) : Prop where
  target : r.target = some p
  index : p.block = m.size
  zero : p.offset = 0
  mem : ∃ a, r.memory = m.push (heapObj n (some a))
  malloc : Fn.default_bzalloc.Malloc E (BitVec.ofNat 32 n) 1 m r.ptr r.memory

variable {E : Env} {m : Mem} {n : Nat} {r : Allocation} {p : Address}

theorem New.old (h : New E m n r p) {b : Nat} (hb : b < m.size) : r.memory[b]? = m[b]? := by
  obtain ⟨_, e⟩ := h.mem
  rw [e, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hb)]

theorem New.size (h : New E m n r p) : r.memory.size = m.size + 1 := by
  obtain ⟨_, e⟩ := h.mem
  rw [e, Array.size_push]

theorem New.obj (h : New E m n r p) : ∃ a, r.memory[p.block]? = some (heapObj n (some a)) := by
  obtain ⟨a, e⟩ := h.mem
  exact ⟨a, by rw [e, h.index, Array.getElem?_push_size]⟩

theorem New.space (h : New E m n r p) : Space r.memory p n := by
  obtain ⟨a, e⟩ := h.obj
  exact ⟨_, e, rfl, rfl, by simp [owner, h.zero], by simp [owner, h.zero, heapObj]⟩

theorem New.attempt (h : New E m n r p) {l : Ledger} (hl : owner p ∉ l.owned) :
    Attempt E nullCallbacks (BitVec.ofNat 32 n) l m r := by
  refine ⟨⟨Or.inl rfl, h.malloc⟩, ?_,
    fun q eq => by rw [Option.some.inj (eq.symm.trans h.target)]; exact hl⟩
  obtain ⟨a, e⟩ := h.mem
  rw [e]
  refine ⟨by simp, fun b => ?_⟩
  rw [Mem.stackSize_push]
  split
  · rename_i eq
    subst eq
    rw [ite_eq_right (by simp [heapObj]), Mem.stackSize_of_ge (Nat.le_refl _)]
  · rfl

abbrev stateAt (m : Mem) := base (m.size + 1)
abbrev oneAt (m : Mem) := base (m.size + 2)
abbrev twoAt (m : Mem) := base (m.size + 3)
abbrev tabAt (m : Mem) := base (m.size + 4)

structure Allocated (E : Env) (m : Mem) (lv : BitVec 32) (o : Outcome) : Prop where
  state : New E (installed E m) 55768 o.state (stateAt m)
  one : New E (prepared o.state.memory (base m.size) (stateAt m))
    (4 * (100000 * lv.toNat)) o.arr1 (oneAt m)
  two : New E (o.arr1.linked (stateAt m) 24)
    (BZ2_compressBlock.capacity lv.toNat) o.arr2 (twoAt m)
  tab : New E (o.arr2.linked (stateAt m) 32) 262148 o.ftab (tabAt m)

variable {lv : BitVec 32} {o : Outcome}

theorem Allocated.calls (h : Allocated E m lv o) :
    o.Calls E nullCallbacks lv (before E m) (base m.size) ⟨[], none⟩ := by
  refine ⟨h.state.attempt (by simp), fun d hd => ?_⟩
  obtain rfl := Option.some.inj (hd.symm.trans h.state.target)
  have z0 := h.state.size
  have z1 := h.one.size
  have z2 := h.two.size
  rw [installed_size] at z0
  rw [size_prepared, z0] at z1
  unfold Allocation.linked at z2
  rw [size_write, z1] at z2
  have p1 {b : Nat} := h.one.old (b := b)
  have p2 {b : Nat} := h.two.old (b := b)
  have p3 {b : Nat} := h.tab.old (b := b)
  simp only [size_prepared, Allocation.linked, size_write, z0, z1, z2] at p1 p2 p3
  have sep : Separate (base m.size) 80 (stateAt m) 55768 := .inl (by dsimp only; omega)
  have s0 := stream_same (stream_installed (stack_stream_pre E m)) rfl
    (h.state.old (by rw [installed_size]; exact Nat.lt_succ_self _))
  obtain ⟨a, ha⟩ := h.state.obj
  have r0 : Region o.state.memory (stateAt m) 55768 :=
    ⟨rfl, _, ha, rfl, rfl, by simp [heapObj]⟩
  have s1 := stream_same (stream_prepared s0 sep) rfl (p1 (by dsimp only; omega))
  have l1 := slots_same (slots_prepared (s := base m.size) r0) (p1 (by dsimp only; omega))
  have s2 := stream_same (stream_state s1 sep (i := 24) (bs := encodePtr o.arr1.ptr)
    (by rw [encodePtr_length]; decide)) rfl (p2 (by dsimp only; omega))
  have l2 := slots_same (slots_arr1 l1 o.arr1.ptr) (p2 (by dsimp only; omega))
  have s3 := stream_same (stream_state s2 sep (i := 32) (bs := encodePtr o.arr2.ptr)
    (by rw [encodePtr_length]; decide)) rfl (p3 (by dsimp only; omega))
  have l3 := slots_same (slots_arr2 l2 o.arr2.ptr) (p3 (by dsimp only; omega))
  refine ⟨s0, r0, sep, h.one.attempt ?_, s1, l1, h.two.attempt ?_, s2, l2,
    h.tab.attempt ?_, s3, l3, ?_, ?_, ?_⟩
  · simp [Ledger.next, h.state.target, owner]
  · simp [Ledger.next, h.state.target, h.one.target, owner, oneAt]
  · simp [Ledger.next, h.state.target, h.one.target, h.two.target, owner,
      oneAt, twoAt]
  · intro p e
    obtain rfl := Option.some.inj (e.symm.trans h.one.target)
    refine space_same h.one.space ?_
    rw [p3 (by dsimp only; omega), get?_write_ne (by dsimp only; omega),
      p2 (by dsimp only; omega), get?_write_ne (by dsimp only; omega)]
  · intro p e
    obtain rfl := Option.some.inj (e.symm.trans h.two.target)
    refine space_same h.two.space ?_
    rw [p3 (by dsimp only; omega), get?_write_ne (by dsimp only; omega)]
  · intro p e
    obtain rfl := Option.some.inj (e.symm.trans h.tab.target)
    exact h.tab.space

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
