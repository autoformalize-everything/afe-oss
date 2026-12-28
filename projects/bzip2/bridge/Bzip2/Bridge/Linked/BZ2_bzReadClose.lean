import Bzip2.Bridge.Linked.BZ2_bzDecompressEnd
import fn.BZ2_bzReadClose.Spec

/-! # The specification of linked `BZ2_bzReadClose` -/

namespace Bzip2.Bridge.Linked.BZ2_bzReadClose

open Fn.BZ2_bzReadClose
open Library (link)

def bound : Nat := max fuelBound (max (max 11 4 + 1) (max 3 1 + 1)) + 1

theorem linked_spec (base : Env) (free : Frees base) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "BZ2_bzReadClose") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hf
  obtain ⟨he, hc⟩ := max_le_iff.mp hf
  obtain ⟨hd, hfree⟩ := max_le_iff.mp hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show fuel ≠ 0 by omega)
  have frees : Frees (link base (k + 1)) := by
    unfold Frees
    rw [call_link_succ base k "free" (fun _ _ _ => rfl)]
    exact free
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (link base (k + 1)) (BZ2_bzDecompressEnd.linked_spec base _ hd)
      (default_bzfree.linked_spec base _ hfree) frees _ he

end Bzip2.Bridge.Linked.BZ2_bzReadClose
