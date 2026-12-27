import fn.BZ2_bzBuffToBuffDecompress.Heap

/-!
# No block is lost

`BZ2_bzDecompress`'s `Spec` says where the new objects of a call come from (`Made`): from calls of
the allocator, whose blocks are the block arrays of the next state. `supplied_blocks` adds that
`malloc` makes nothing but the block that it returns (`Heap`), so that the new objects are exactly
those blocks. `BZ2_bzDecompressEnd` frees them.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Supplied)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Alive)
open Bzip2.Bridge.Fn.BZ2_bzDecompressInit (Allocation)

/-- An allocation of the library's allocator under `Heap` is one new block. -/
theorem Heap.supplied {E : Env} {m0 m : Mem} (h : Heap E m0) (later : Later E m0 m) {L : Layout}
    (name : L.allocName = "default_bzalloc") {a : Bzip2.Oracle.Stream.Alloc} {n : Nat}
    (hn : n ≤ maxBlock) {r : Allocation} (ha : BZ2_decompress.Allocates E L a n m r) :
    ∃ x d, r.target = some d ∧ d.block = m.size ∧ r.memory = m.push (block n x) ∧
      (m.size < m0.size + 5 → Later E m0 r.memory) := by
  obtain ⟨x, run, next⟩ := h.default later hn
  have call := ha.call
  rw [ite_eq_left name] at call
  unfold default_bzalloc.Malloc at run call
  rw [run] at call
  simp only [Except.ok.injEq, Prod.mk.injEq, Val.ptr.injEq] at call
  obtain ⟨e1, e2⟩ := call
  cases ht : r.target with
  | none => simp [Allocation.ptr, ht] at e1
  | some d =>
    simp only [Allocation.ptr, ht, BZ2_bzDecompressInit.Address.ptr, Option.elim_some,
      Ptr.mem.injEq] at e1
    exact ⟨x, d, rfl, e1.1.symm, e2.symm, e2 ▸ next⟩

/-- **After stores and at most two allocations**, from a memory with at most three objects more
than the caller's (the `bz_stream`, the `DState` and `pos`), the new live objects are the blocks
that `malloc` returned. -/
theorem supplied_blocks {E : Env} {m0 m : Mem} (heap : Heap E m0) (later : Later E m0 m)
    (few : m.size ≤ m0.size + 3) {L : Layout} (name : L.allocName = "default_bzalloc")
    {bs : List Nat} {m' : Mem} (h : Supplied E L m bs m') : bs.length ≤ 2 →
    Later E m0 m' ∧ m'.size = m.size + bs.length ∧ ∀ b, m.size ≤ b → Alive m' b → b ∈ bs := by
  induction h with
  | start =>
    refine fun _ => ⟨later, rfl, fun b hb ⟨o, ho, _⟩ => ?_⟩
    rw [Array.getElem?_eq_none hb] at ho
    cases ho
  | store _ F ih =>
    intro two
    obtain ⟨l, s, new⟩ := ih two
    refine ⟨l.frame F, F.size.trans s, fun b hb a => new b hb ?_⟩
    have lt : b < _ := (Array.getElem?_eq_some_iff.mp a.choose_spec.1).1
    exact BZ2_bzDecompress.Made.old_alive F.obj (F.size ▸ lt) a
  | @alloc bs m₁ a n r _ hn ha ih =>
    intro two
    have two' : bs.length ≤ 2 := by
      refine le_trans ?_ two
      cases r.target <;> simp
    obtain ⟨l, s, new⟩ := ih two'
    obtain ⟨x, d, ht, hd, hr, next⟩ := heap.supplied l name hn ha
    rw [ht] at two ⊢
    simp only [Option.elim_some, List.length_cons] at two ⊢
    have l' := next (by omega)
    rw [hr] at l' ⊢
    refine ⟨l', by rw [Array.size_push]; omega, fun b hb ⟨o, ho, live⟩ => ?_⟩
    rw [Array.getElem?_push] at ho
    split at ho
    · rename_i e
      rw [e, hd]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (new b hb ⟨o, ho, live⟩)

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
