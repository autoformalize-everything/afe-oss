import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.makeMaps_e
import fn.generateMTFValues.Spec

namespace Bzip2.Bridge.Linked.generateMTFValues

open Fn.generateMTFValues

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound (Fn.makeMaps_e.fuelBound + 1) + 1

/-- The linked MTF generator meets its entry specification. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : max fuelBound (Fn.makeMaps_e.fuelBound + 1) + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "generateMTFValues") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hm : Fn.makeMaps_e.fuelBound + 1 ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  have hhyps (c : Ctx) :
      Hyps (Library.link base fuel) c ↔ Hyps (Library.link base (fuel + 1)) c := by
    constructor
    · intro h
      exact { h with addr := by simpa only [link_stackPlace] using h.addr }
    · intro h
      exact { h with addr := by simpa only [link_stackPlace] using h.addr }
  simpa only [Spec, StackRoom, link_stack, CallPre, CallPost, hhyps] using
    entry_spec (Library.link base fuel) (makeMaps_e.linked_spec base fuel hm) fuel he

end Bzip2.Bridge.Linked.generateMTFValues
