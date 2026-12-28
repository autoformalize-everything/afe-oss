import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.mainSort
import Bzip2.Bridge.Linked.fallbackSort
import fn.BZ2_blockSort.Spec

namespace Bzip2.Bridge.Linked.BZ2_blockSort

open Fn.BZ2_blockSort

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound (max mainSort.bound fallbackSort.bound) + 1

/-- The linked call meets the function's own specification. -/
theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_blockSort") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : max mainSort.bound fallbackSort.bound ≤ fuel :=
    (Nat.le_max_right _ _).trans hfuel
  have h0 : mainSort.bound ≤ fuel := (Nat.le_max_left _ _).trans hc
  have h1 : fallbackSort.bound ≤ fuel := (Nat.le_max_right _ _).trans hc
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel) (mainSort.linked_spec base fuel h0)
      (fallbackSort.linked_spec base fuel h1) fuel he

end Bzip2.Bridge.Linked.BZ2_blockSort
