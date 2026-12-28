import Bzip2.Bridge.Linked.default_bzfree
import fn.BZ2_bzDecompressEnd.Proof

/-! # The specification of linked `BZ2_bzDecompressEnd` -/

namespace Bzip2.Bridge.Linked.BZ2_bzDecompressEnd

open Fn.BZ2_bzDecompressEnd
open Library (link)

/-- Transport one reached free using the callback read in that particular memory. -/
private theorem free_spec (base : Env) {n : Nat} (hn : 4 ≤ n)
    {d a s p} (h : FreeSpec (link base (n + 1)) d a s p) :
    FreeSpec (link base n) d a s p := by
  refine ⟨h.owned, h.preserves, fun rep => ?_⟩
  obtain ⟨name, ctx, valid, slot, opaquePtr, run⟩ := h.callback rep
  rw [default_bzfree.callback_eq base hn valid] at run
  exact ⟨name, ctx, valid, slot, opaquePtr, run⟩

theorem linked_spec (base : Env) (n : Nat) (hn : max 11 4 + 1 ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzDecompressEnd") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  have bound : 4 ≤ fuel := by omega
  have spec := entry_spec (link base fuel) fuel (by omega)
  simp only [Spec, StackRoom, link_stack] at spec ⊢
  refine ⟨spec.1, fun d a s room pre t => spec.2 d a s room pre ?_⟩
  exact ⟨t.initial, t.distinct,
    fun p hp => free_spec base bound (t.tt p hp),
    fun p hp => free_spec base bound (t.ll16 p hp),
    fun p hp => free_spec base bound (t.ll4 p hp),
    free_spec base bound t.state, t.clear⟩

end Bzip2.Bridge.Linked.BZ2_bzDecompressEnd
