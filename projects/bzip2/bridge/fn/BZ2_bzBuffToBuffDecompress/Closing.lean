import fn.BZ2_bzBuffToBuffDecompress.Teardown

/-!
# `BZ2_bzDecompressEnd` after the decompression call

Whatever the one call returned, errors included, the function ends with `BZ2_bzDecompressEnd`
(`bzlib.c:1336`, `1342`, `1345`, `1349`). `closing` gives that call's two preconditions from what
`BZ2_bzDecompress` leaves (`Handle`, `Distinct`) and the contract of `malloc` and `free`. The
memory after it (`closed_memory`) is the memory before with every block freed (`freeAll`) and the
stream's `state` null.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Bytes)
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (Address AllocatorState ClosePre TeardownSpec)
open Bzip2.Bridge.Fn.BZ2_bzDecompress (Handle Distinct HeapBase HeapObject endLayout OState
  allocated)

/-- `m` with every block of `l` freed. -/
def freeAll (l : List Address) (m : Mem) : Mem := l.foldl (fun m p => freed p.block m) m

theorem freeAll_get (l : List Address) (m : Mem) (b : Nat) : (freeAll l m)[b]? =
    if b ∈ l.map (·.block) then m[b]?.map fun o => { o with live := false } else m[b]? := by
  induction l generalizing m with
  | nil => simp [freeAll]
  | cons p l ih =>
    have e : freeAll (p :: l) m = freeAll l (freed p.block m) := rfl
    have mem : b ∈ (p :: l).map (·.block) ↔ b = p.block ∨ b ∈ l.map (·.block) := by
      rw [List.map_cons, List.mem_cons]
    rw [e, ih, freed_get]
    by_cases c : p.block = b
    · rw [ite_eq_left c, ite_eq_left (mem.mpr (Or.inl c.symm))]
      split
      · rw [Option.map_map]; rfl
      · rfl
    · rw [ite_eq_right c]
      by_cases h : b ∈ l.map (·.block)
      · rw [ite_eq_left h, ite_eq_left (mem.mpr (Or.inr h))]
      · rw [ite_eq_right h, ite_eq_right fun d => (mem.mp d).elim (fun d => c d.symm) h]

/-- **The memory `BZ2_bzDecompressEnd` leaves**, whichever workspaces there are. -/
theorem closed_memory (E : Env) (s : Address) (d : BZ2_bzDecompressEnd.Layout)
    (st : AllocatorState) :
    (d.closedState (allocator E s) st).memory = d.clearState (freeAll (targets d) st.memory) := by
  obtain ⟨stream, state, tt, ll16, ll4⟩ := d
  cases tt <;> cases ll16 <;> cases ll4 <;> rfl

/-- The state of the allocator when `BZ2_bzDecompressEnd` is called: it owns what will be freed. -/
def owned (L : Layout) (p : PState) (m : Mem) : AllocatorState :=
  ⟨m, targets (endLayout L p), none⟩

/-- One block for the `DState`, and one for each workspace. -/
theorem targets_length (L : Layout) (p : PState) :
    (targets (endLayout L p)).length = 1 + allocated p := by
  unfold targets endLayout allocated
  cases p.hasTt <;> cases p.hasLl16 <;> cases p.hasLl4 <;> rfl

/-- **`BZ2_bzDecompressEnd` can be called**, in every stage and after every error, and each block
it frees is the base of a heap object of its own. -/
theorem closing {E : Env} {m0 : Mem} (heap : Heap E m0)
    (dfree : default_bzfree.Spec E (E.call "default_bzfree")) {L : Layout} {g : Ghost}
    {s : OState} {m : Mem} (h : Handle L g s m) (distinct : Distinct L s.parser)
    (base : HeapBase L.owns) (state : HeapObject m L.db L.d 64144) (room : StackRoom E m 0)
    (free : At m L.sb (L.s + 64) (encodePtr (.fn "default_bzfree")))
    (context : At m L.sb (L.s + 72) (encodePtr .null)) :
    let d := endLayout L s.parser
    ClosePre d (allocator E d.stream) (owned L s.parser m) ∧
      TeardownSpec E d (allocator E d.stream) (owned L s.parser m) ∧
      ((targets d).map (·.block)).Nodup ∧
      ∀ b ∈ (targets d).map (·.block), ∃ o, m[b]? = some o ∧ o.kind = .heap ∧ o.live = true := by
  have c := h.closeable
  have arrays := c.heapArrays distinct base
  have held := held_of_heapArrays E L s.parser m arrays state room
    (BZ2_bzDecompress.readsPtr_of_at (n := 80) c.sreg c.salign (by decide) free)
    (BZ2_bzDecompress.readsPtr_of_at (n := 80) c.sreg c.salign (by decide) context)
  have spare : BZ2_bzDecompress.FreesSpare L s.parser (allocator E ⟨L.sb, L.s⟩)
      (owned L s.parser m) :=
    free_spares (fun e => e.elim (fun e => (arrays.tt e).2) fun e => (arrays.ll16 e).2)
      (fun e => (arrays.ll4 e).2) arrays.state
  refine ⟨(Handle.closePre (st := owned L s.parser m) h spare).1, teardown heap dfree rfl held,
    ?_, fun b hb => ?_⟩
  · refine held.nodup.map_on fun p hp q hq e => ?_
    have o1 := held.base p hp
    have o2 := held.base q hq
    cases p; cases q
    simp_all
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact held.live p hp

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
