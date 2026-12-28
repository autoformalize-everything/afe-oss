import Bzip2.Bridge.Linked.BZ2_hbCreateDecodeTables
import Bzip2.Bridge.Linked.BZ2_indexIntoF
import Bzip2.Bridge.Linked.default_bzalloc
import Bzip2.Bridge.Linked.makeMaps_d
import fn.BZ2_decompress.Spec

/-! # The specification of linked `BZ2_decompress` -/

namespace Bzip2.Bridge.Linked.BZ2_decompress

open Fn.BZ2_decompress
open Library (link)

section Transport

variable (base : Env) (i j : Nat)

/-- The default allocator records the external malloc call. A caller-supplied
allocator records a call to its own external name. -/
private theorem allocates_link {L a n m r}
    (h : Allocates (link base (i + 1)) L a n m r) :
    Allocates (link base (j + 1)) L a n m r := by
  refine { h with call := ?_ }
  have run := h.call
  split at run
  · rename_i eq
    rwa [ite_eq_left eq, Fn.default_bzalloc.Malloc,
      call_link_eq base (Nat.succ_pos j) (Nat.succ_pos i) "malloc" (fun _ _ _ => rfl)]
  · rename_i ne
    rwa [ite_eq_right ne,
      call_link_eq base (Nat.succ_pos j) (Nat.succ_pos i) L.allocName (h.name.resolve_left ne)]

/-- The allocation outcomes offered at the level byte are valid at either positive depth. -/
theorem allocationCalls_link {L s m} (h : AllocationCalls (link base (i + 1)) L s m) :
    AllocationCalls (link base (j + 1)) L s m := by
  have iff_alloc (L a n m r) : Allocates (link base (i + 1)) L a n m r ↔
      Allocates (link base (j + 1)) L a n m r :=
    ⟨allocates_link base i j, allocates_link base j i⟩
  simpa only [AllocationCalls, iff_alloc] using h

/-- Keep the same stores, allocation results and list of blocks in the postcondition. -/
theorem supplied_link {L m bs m'} (h : Supplied (link base (i + 1)) L m bs m') :
    Supplied (link base (j + 1)) L m bs m' := by
  induction h with
  | start => exact .start
  | store _ frame ih => exact .store ih frame
  | alloc _ size ha ih => exact .alloc ih size (allocates_link base i j ha)

private theorem callEnv_link {L g s m} (h : CallEnv (link base (i + 1)) L g s m) :
    CallEnv (link base (j + 1)) L g s m where
  alloc early s' m' frame kept := allocationCalls_link base i j (h.alloc early s' m' frame kept)
  apart := h.apart
  printing hv := { h.printing hv with }
  rand := { h.rand with }

private theorem newObjects_link {pc L L' m s m'}
    (h : NewObjects (link base (i + 1)) pc L L' m s m') :
    NewObjects (link base (j + 1)) pc L L' m s m' where
  late := h.late
  early e := by
    obtain ⟨bs, hs, rest⟩ := h.early e
    exact ⟨bs, supplied_link base i j hs, rest⟩

private theorem spec_link {call} (h : Spec (link base (i + 1)) call) :
    Spec (link base (j + 1)) call := by
  have env (L g s m) : CallEnv (link base (i + 1)) L g s m ↔
      CallEnv (link base (j + 1)) L g s m :=
    ⟨callEnv_link base i j, callEnv_link base j i⟩
  have objs (pc L L' m s m') : NewObjects (link base (i + 1)) pc L L' m s m' ↔
      NewObjects (link base (j + 1)) pc L L' m s m' :=
    ⟨newObjects_link base i j, newObjects_link base j i⟩
  simpa only [Spec, StackRoom, link_stack, Pre, Reads, env, SpecPost, CallPost,
    link_stackPlace, objs] using h

end Transport

def calleesBound : Nat :=
  max (Fn.makeMaps_d.fuelBound + 1) (max (24000 + 1)
    (max (Fn.BZ2_indexIntoF.fuelBound + 1) (max 1 1 + 1)))

def bound : Nat := max fuelBound calleesBound + 1

/-- All four library callees run at the predecessor depth. Only `fprintf` needs
a contract from the base environment. -/
theorem linked_spec (base : Env) (print : Fprintf base) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_decompress") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : calleesBound ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  simp only [calleesBound, max_le_iff] at hc
  obtain ⟨hm, ht, hi, ha⟩ := hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.succ_pos _).trans_le ha))
  have hp : Fprintf (link base (k + 1)) := by
    rwa [Fprintf, call_link_succ base k "fprintf" (fun _ _ _ => rfl)]
  have callees : Callees (link base (k + 1)) :=
    ⟨makeMaps_d.linked_spec base _ hm, BZ2_hbCreateDecodeTables.linked_spec base _ ht,
      hp, BZ2_indexIntoF.linked_spec base _ hi, default_bzalloc.linked_spec base _ ha⟩
  exact spec_link base k (k + 1) (entry_spec _ callees _ he)

end Bzip2.Bridge.Linked.BZ2_decompress
