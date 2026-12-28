import Bzip2.Bridge.Linked.Basic
import fn.isempty_RL.Proof
import fn.isempty_RL.Spec

/-! # The specification of linked `isempty_RL` -/

namespace Bzip2.Bridge.Linked.isempty_RL

open Fn.isempty_RL

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 4 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "isempty_RL") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.isempty_RL
