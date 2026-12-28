import Bzip2.Bridge.Linked.Basic
import fn.init_RL.Proof
import fn.init_RL.Spec

/-! # The specification of linked `init_RL` -/

namespace Bzip2.Bridge.Linked.init_RL

open Fn.init_RL

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "init_RL") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.init_RL
