import Bzip2.Bridge.Linked.Basic
import fn.mainGtU.Proof

/-! # The specification of linked `mainGtU` -/

namespace Bzip2.Bridge.Linked.mainGtU

open Fn.mainGtU

/-- The linked call meets the entry specification with one extra unit of fuel for dispatch. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "mainGtU") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.mainGtU
