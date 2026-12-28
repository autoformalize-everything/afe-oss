import Bzip2.Bridge.Linked.Basic
import fn.prepare_new_block.Proof
import fn.prepare_new_block.Spec

/-! # The specification of linked `prepare_new_block` -/

namespace Bzip2.Bridge.Linked.prepare_new_block

open Fn.prepare_new_block

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "prepare_new_block") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.prepare_new_block
