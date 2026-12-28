import Bzip2.Bridge.Linked.Basic
import fn.BZ2_bzReadGetUnused.Proof
import fn.BZ2_bzReadGetUnused.Spec

/-! # The specification of linked `BZ2_bzReadGetUnused` -/

namespace Bzip2.Bridge.Linked.BZ2_bzReadGetUnused

open Fn.BZ2_bzReadGetUnused

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_bzReadGetUnused") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.BZ2_bzReadGetUnused
