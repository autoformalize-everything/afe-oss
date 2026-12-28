import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.add_pair_to_block
import fn.copy_input_until_stop.Spec

namespace Bzip2.Bridge.Linked.copy_input_until_stop

open Fn.copy_input_until_stop

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound (Fn.add_pair_to_block.fuelBound + 1) + 1

/-- The linked input copier meets its specification. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : max fuelBound (Fn.add_pair_to_block.fuelBound + 1) + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "copy_input_until_stop") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : Fn.add_pair_to_block.fuelBound + 1 ≤ fuel :=
    (Nat.le_max_right _ _).trans hfuel
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel)
      (add_pair_to_block.linked_spec base fuel hc) fuel he

end Bzip2.Bridge.Linked.copy_input_until_stop
