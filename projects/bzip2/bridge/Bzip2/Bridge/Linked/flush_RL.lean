import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.add_pair_to_block
import Bzip2.Bridge.Linked.init_RL
import fn.flush_RL.Spec

namespace Bzip2.Bridge.Linked.flush_RL

open Fn.flush_RL

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat := max fuelBound (max (Fn.add_pair_to_block.fuelBound + 1)
      (Fn.init_RL.fuelBound + 1)) + 1

/-- The linked run-length flush meets its specification. -/
theorem linked_spec (base : Env) (n : Nat)
    (hn : max fuelBound (max (Fn.add_pair_to_block.fuelBound + 1)
      (Fn.init_RL.fuelBound + 1)) + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "flush_RL") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : max (Fn.add_pair_to_block.fuelBound + 1)
      (Fn.init_RL.fuelBound + 1) ≤ fuel := (Nat.le_max_right _ _).trans hfuel
  have ha : Fn.add_pair_to_block.fuelBound + 1 ≤ fuel :=
    (Nat.le_max_left _ _).trans hc
  have hi : Fn.init_RL.fuelBound + 1 ≤ fuel := (Nat.le_max_right _ _).trans hc
  have callees : Callees (Library.link base fuel) :=
    ⟨add_pair_to_block.linked_spec base fuel ha, init_RL.linked_spec base fuel hi⟩
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel) callees fuel he

end Bzip2.Bridge.Linked.flush_RL
