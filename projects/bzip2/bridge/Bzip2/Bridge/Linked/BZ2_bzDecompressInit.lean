import Bzip2.Bridge.Linked.bz_config_ok
import Bzip2.Bridge.Linked.default_bzalloc
import fn.BZ2_bzDecompressInit.Proof

/-! # The specification of linked `BZ2_bzDecompressInit` -/

namespace Bzip2.Bridge.Linked.BZ2_bzDecompressInit

open Fn.BZ2_bzDecompressInit
open Library (link)

/-- The default's contract reads the external malloc effect. Other accepted names
are themselves external. -/
private theorem allocation (base : Env) {n : Nat} (hn : 0 < n)
    {c s m} {r : Allocation} (h : r.Call (link base (n + 1)) c s m) :
    r.Call (link base n) c s m := by
  refine ⟨h.1, ?_⟩
  have run := h.2
  split at run
  · rename_i eq
    rwa [ite_eq_left eq, Fn.default_bzalloc.Malloc,
      ← call_link_eq base (Nat.succ_pos n) hn "malloc" (fun _ _ _ => rfl)]
  · rename_i ne
    rwa [ite_eq_right ne, ← call_link_eq base (Nat.succ_pos n) hn c.allocName (h.1.resolve_left ne)]

theorem linked_spec (base : Env) (n : Nat)
    (hn : max 11 (max (1 + 1) (max 1 1 + 1)) + 1 ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzDecompressInit") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  have spec := entry_spec (link base fuel)
    (bz_config_ok.linked_spec base fuel (by omega))
    (default_bzalloc.linked_spec base fuel (by omega)) fuel (by omega)
  simp only [Spec, StackRoom, link_stack] at spec ⊢
  exact ⟨spec.1, fun m s v small c r a room hv pre call =>
    spec.2 m s v small c r a room hv pre (allocation base (by omega) call)⟩

end Bzip2.Bridge.Linked.BZ2_bzDecompressInit
