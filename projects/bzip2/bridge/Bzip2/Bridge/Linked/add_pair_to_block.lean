import Bzip2.Bridge.Linked.Basic
import fn.add_pair_to_block.Spec

/-! # The specification of linked `add_pair_to_block` -/

namespace Bzip2.Bridge.Linked.add_pair_to_block

open Fn.add_pair_to_block

/-- The linked call meets the entry specification with one extra unit of fuel for dispatch. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "add_pair_to_block") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.add_pair_to_block
