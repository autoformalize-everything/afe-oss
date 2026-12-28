import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.fallbackSimpleSort
import fn.fallbackQSort3.Spec

namespace Bzip2.Bridge.Linked.fallbackQSort3

open Fn.fallbackQSort3

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound ((Fn.fallbackSimpleSort.fuelBound + 1)) + 1

/-- The linked call meets the function's own specification. -/
theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "fallbackQSort3") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : (Fn.fallbackSimpleSort.fuelBound + 1) ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  have h0 : (Fn.fallbackSimpleSort.fuelBound + 1) ≤ fuel := hc
  simpa only [Spec, StackRoom, link_stack, stk, aLo, aHi, link_stackPlace] using
    entry_spec (Library.link base fuel)
      (fallbackSimpleSort.linked_spec base fuel h0) fuel he

end Bzip2.Bridge.Linked.fallbackQSort3
