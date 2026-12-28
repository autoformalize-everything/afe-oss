import Bzip2.Bridge.Linked.bz_config_ok
import Bzip2.Bridge.Linked.default_bzalloc
import Bzip2.Bridge.Linked.default_bzfree
import Bzip2.Bridge.Linked.init_RL
import Bzip2.Bridge.Linked.prepare_new_block
import fn.BZ2_bzCompressInit.Proof

/-! # The specification of linked `BZ2_bzCompressInit` -/

namespace Bzip2.Bridge.Linked.BZ2_bzCompressInit

open Fn.BZ2_bzCompressInit
open Library (link)

private theorem attempt (base : Env) {n : Nat} (hn : 0 < n)
    {c items l m r} (h : Attempt (link base (n + 1)) c items l m r) :
    Attempt (link base n) c items l m r := by
  refine ⟨⟨h.call.1, ?_⟩, h.same, h.fresh⟩
  have run := h.call.2
  split at run
  · rename_i eq
    rwa [ite_eq_left eq, Fn.default_bzalloc.Malloc,
      ← call_link_eq base (Nat.succ_pos n) hn "malloc" (fun _ _ _ => rfl)]
  · rename_i ne
    rwa [ite_eq_right ne,
      ← call_link_eq base (Nat.succ_pos n) hn c.allocName (h.call.1.resolve_left ne)]

/-- Transport the four attempts in their original memories and ledger states. -/
private theorem calls (base : Env) {n : Nat} (hn : 0 < n)
    {o : Outcome} {c level m s l} (h : o.Calls (link base (n + 1)) c level m s l) :
    o.Calls (link base n) c level m s l := by
  refine ⟨attempt base hn h.state, fun d hd => ?_⟩
  have w := h.workspaces d hd
  exact { w with
    arr1 := attempt base hn w.arr1
    arr2 := attempt base hn w.arr2
    ftab := attempt base hn w.ftab }

private theorem release (base : Env) {n : Nat} (hn : 4 ≤ n)
    {o : Outcome} {c m p} (h : o.Releases (link base (n + 1)) c m p) :
    o.Releases (link base n) c m p := by
  refine ⟨h.1, ?_⟩
  rw [← default_bzfree.callback_eq base hn h.1]
  exact h.2

/-- The cleanup calls are needed only on a failed workspace allocation. -/
private theorem frees (base : Env) {n : Nat} (hn : 4 ≤ n)
    {o : Outcome} {c s d} (h : o.Frees (link base (n + 1)) c s d) :
    o.Frees (link base n) c s d :=
  { h with
    arr1 := fun p hp => release base hn (h.arr1 p hp)
    arr2 := fun p hp => release base hn (h.arr2 p hp)
    ftab := fun p hp => release base hn (h.ftab p hp)
    state := release base hn h.state }

theorem linked_spec (base : Env) (n : Nat)
    (hn : max 20 (max (max (1 + 1) (max 1 1 + 1))
      (max 4 (max (Fn.init_RL.fuelBound + 1) (Fn.prepare_new_block.fuelBound + 1)))) + 1 ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzCompressInit") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  have spec := entry_spec (link base fuel)
    (bz_config_ok.linked_spec base fuel (by omega))
    (default_bzalloc.linked_spec base fuel (by omega))
    (init_RL.linked_spec base fuel (by omega))
    (prepare_new_block.linked_spec base fuel (by omega)) fuel (by omega)
  simp only [Spec, StackRoom, link_stack, link_glob] at spec ⊢
  exact ⟨spec.1, fun m s level v wf c o l room hp pre alloc cleanup =>
    spec.2 m s level v wf c o l room hp pre (calls base (by omega) alloc)
      (fun d hd fail => frees base (by omega) (cleanup d hd fail))⟩

end Bzip2.Bridge.Linked.BZ2_bzCompressInit
