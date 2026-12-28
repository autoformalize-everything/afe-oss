import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.bsW
import fn.bsPutUInt32.Spec

namespace Bzip2.Bridge.Linked.bsPutUInt32

open Fn.bsPutUInt32

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max 1 (Fn.bsW.fuelBound + 1) + 1

/-- The four-byte writer meets its caller-facing contract in the linked library. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : max 1 (Fn.bsW.fuelBound + 1) + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "bsPutUInt32") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : 1 ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hb : Fn.bsW.fuelBound + 1 ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  simpa only [Spec, Fn.BZ2_compressBlock.PutUInt32, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) (bsW.linked_spec base fuel hb) fuel he

end Bzip2.Bridge.Linked.bsPutUInt32
