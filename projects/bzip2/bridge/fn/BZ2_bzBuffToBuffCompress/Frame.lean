import fn.BZ2_bzBuffToBuffCompress.Init
import fn.BZ2_compressBlock.Grown
import fn.BZ2_compressBlock.Writes

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge
open BZ2_bzCompressInit
open BZ2_bzDecompressInit (Address write)
open BZ2_bzBuffToBuffDecompress (stream cleared nullCallbacks)
open BZ2_compressBlock (Reshaped Grown)

/-- The caller's objects are untouched. The local stream is the only new stack
object and the following objects are live heap allocations. -/
structure Made (E : Env) (m t : Mem) : Prop where
  old : ∀ b < m.size, t[b]? = m[b]?
  same : Mem.Same (m.push (stream E m)) t
  heap : ∀ b, m.size < b → b < t.size → ∃ x, t[b]? = some x ∧ x.kind = .heap ∧ x.live = true

variable {E : Env} {m t u : Mem}

theorem Made.change (h : Made E m t) (g : Reshaped t u)
    (old : ∀ b < m.size, u[b]? = t[b]?) : Made E m u where
  old b hb := (old b hb).trans (h.old b hb)
  same := h.same.trans (BZ2_compressBlock.same_of_bytes (by rw [g.1]) g.2
    fun _ hb => Mem.stackSize_of_ge (by rw [g.1]; exact hb))
  heap b lo hi := by
    obtain ⟨x, hx, hk, hl⟩ := h.heap b lo (by rw [g.1] at hi; exact hi)
    obtain ⟨_, e, _⟩ := g.2 _ _ hx
    exact ⟨_, e, hk, hl⟩

theorem reshape_modify (t : Mem) (b : Nat) (f : Array Byte → Array Byte)
    (sz : ∀ a, (f a).size = a.size) :
    Reshaped t (t.modify b fun x => { x with bytes := f x.bytes }) := by
  refine ⟨by simp, fun i x hx => ?_⟩
  rw [Array.getElem?_modify, hx]
  split
  · exact ⟨_, rfl, sz _⟩
  · exact ⟨_, rfl, rfl⟩

theorem reshape_write (t : Mem) (s : Address) (i : Nat) (bs : List Byte) :
    Reshaped t (write t s i bs) :=
  reshape_modify t s.block (fun a => writeBytes a (s.offset + i) bs) fun _ => bsW.writeBytes_size ..

theorem Made.write (h : Made E m t) {s : Address} (hs : m.size ≤ s.block)
    (i : Nat) (bs : List Byte) : Made E m (BZ2_bzDecompressInit.write t s i bs) :=
  h.change (reshape_write ..) (fun _ _ => get?_write_ne (by omega) _ _)

theorem Made.push (h : Made E m t) {n p r} (a : New E t n r p) : Made E m r.memory := by
  have z := h.same.1
  rw [Array.size_push] at z
  refine ⟨fun b hb => (a.old (by omega)).trans (h.old b hb), ?_, fun b lo hi => ?_⟩
  · obtain ⟨addr, he⟩ := a.mem
    rw [he]
    refine h.same.trans ⟨by simp, fun b => ?_⟩
    rw [Mem.stackSize_push]
    split
    · rename_i eq
      subst eq
      rw [ite_eq_right (by simp [heapObj]), Mem.stackSize_of_ge (Nat.le_refl _)]
    · rfl
  · rw [a.size] at hi
    by_cases hb : b < t.size
    · rw [a.old hb]
      exact h.heap b lo hb
    · obtain ⟨_, ho⟩ := a.obj
      rw [show b = p.block by rw [a.index]; omega]
      exact ⟨_, ho, rfl, rfl⟩

theorem made_before (E : Env) (m : Mem) : Made E m (before E m) := by
  have h : Made E m (m.push (stream E m)) := by
    refine ⟨fun b hb => ?_, .refl _, fun b h h' => ?_⟩
    · rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hb)]
    · rw [Array.size_push] at h'
      omega
  unfold before cleared
  repeat apply Made.write _ (le_refl _)
  exact h

variable {lv : BitVec 32} {o : Outcome}

theorem Allocated.made (h : Allocated E m lv o) : Made E m o.ftab.memory := by
  have i : Made E m (installed E m) := by
    unfold installed BZ2_bzDecompressInit.Callbacks.installed
      BZ2_bzDecompressInit.Callbacks.withAlloc
    simp only [nullCallbacks, Option.isNone_none, ↓reduceIte]
    iterate 2 apply Made.write _ (le_refl _)
    exact made_before E m
  have p : Made E m (prepared o.state.memory (base m.size) (stateAt m)) := by
    unfold prepared
    dsimp only
    repeat apply Made.write _ (Nat.le_succ _)
    exact i.push h.state
  exact (((p.push h.one).write (s := stateAt m) (Nat.le_succ _) _ _).push h.two
    |>.write (s := stateAt m) (Nat.le_succ _) _ _).push h.tab

theorem Allocated.size (h : Allocated E m lv o) : o.ftab.memory.size = m.size + 5 := by
  rw [h.tab.size, Allocation.linked, size_write, h.two.size, Allocation.linked, size_write,
    h.one.size, size_prepared, h.state.size, installed_size]

theorem reshape_trans (h : Reshaped m t) (g : Reshaped t u) : Reshaped m u :=
  ⟨g.1.trans h.1, (h.grown.trans g.grown).old⟩

def opened (m : Mem) (o : Outcome) (v : BitVec 32) (st : Oracle.Stream.Compress.State) :=
  initialized (o.ftab.linked (stateAt m) 40) (base m.size) (stateAt m) o.arr1.ptr o.arr2.ptr v st

theorem opened_shape (m : Mem) (o : Outcome) (v : BitVec 32) (st : Oracle.Stream.Compress.State) :
    Reshaped o.ftab.memory (opened m o v st) := by
  unfold opened initialized
  refine reshape_trans ?_ (reshape_modify _ (stateAt m).block
    (fun a => prepare_new_block.est a (stateAt m).offset st) (fun _ => prepare_new_block.est_size))
  unfold runFields attached aliases stateFields Allocation.linked
  dsimp only
  iterate 19 refine reshape_trans ?_ (reshape_write ..)
  exact reshape_write ..

theorem opened_other {b : Nat} (ns : m.size ≠ b) (nd : m.size + 1 ≠ b)
    (o : Outcome) (v : BitVec 32) (st : Oracle.Stream.Compress.State) :
    (opened m o v st)[b]? = o.ftab.memory[b]? := by
  unfold opened Allocation.linked
  rw [initialized_ne nd, filled_ne ns nd, get?_write_ne nd]

theorem Made.room (h : Made E m t) (hs : StackRoom E m 5408) : StackRoom E t 5312 := by
  apply StackRoom.of_same _ h.same
  unfold StackRoom at *
  rw [Mem.stackUse_push_stack m (stream E m) rfl rfl]
  have sz : Mem.reserve (stream E m).bytes.size = 96 := by simp [stream, Mem.reserve]
  omega

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
