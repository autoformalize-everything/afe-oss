import Bzip2.Bridge.Linked.Basic
import fn.copy_output_until_stop.Proof
import fn.copy_output_until_stop.Spec

/-! # The specification of linked `copy_output_until_stop` -/

namespace Bzip2.Bridge.Linked.copy_output_until_stop

open Fn.copy_output_until_stop

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "copy_output_until_stop") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.copy_output_until_stop
