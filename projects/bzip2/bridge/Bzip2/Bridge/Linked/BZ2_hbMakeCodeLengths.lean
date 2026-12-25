import Bzip2.Bridge.Linked.Basic
import fn.BZ2_hbMakeCodeLengths.Spec

/-! # The specification of linked `BZ2_hbMakeCodeLengths` -/

namespace Bzip2.Bridge.Linked.BZ2_hbMakeCodeLengths

open Fn.BZ2_hbMakeCodeLengths

/-- The linked call meets the entry specification with one extra unit of fuel for dispatch. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_hbMakeCodeLengths") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack, CallPost, after,
    aH, aW, aP, link_stackPlace] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.BZ2_hbMakeCodeLengths
