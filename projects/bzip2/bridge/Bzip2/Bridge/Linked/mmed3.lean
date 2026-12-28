import Bzip2.Bridge.Linked.Basic
import fn.mmed3.Proof
import fn.mmed3.Spec

/-! # The specification of linked `mmed3` -/

namespace Bzip2.Bridge.Linked.mmed3

open Fn.mmed3

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "mmed3") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.mmed3
