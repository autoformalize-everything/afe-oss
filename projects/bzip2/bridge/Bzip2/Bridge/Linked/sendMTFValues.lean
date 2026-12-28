import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.bsW
import Bzip2.Bridge.Linked.BZ2_hbMakeCodeLengths
import Bzip2.Bridge.Linked.BZ2_hbAssignCodes
import fn.sendMTFValues.Spec

namespace Bzip2.Bridge.Linked.sendMTFValues

open Fn.sendMTFValues

/-- Fuel required by the linked specification, including dispatch. -/
def bound : Nat :=
  max fuelBound (max (max (Fn.bsW.fuelBound + 1)
    (Fn.BZ2_hbMakeCodeLengths.fuelBound + 1))
    (Fn.BZ2_hbAssignCodes.fuelBound + 1)) + 1

/-- The linked call meets the function's own specification. -/
theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "sendMTFValues") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have he : fuelBound ≤ fuel := (Nat.le_max_left _ _).trans hfuel
  have hc : max (max (Fn.bsW.fuelBound + 1)
      (Fn.BZ2_hbMakeCodeLengths.fuelBound + 1))
      (Fn.BZ2_hbAssignCodes.fuelBound + 1) ≤ fuel :=
    (Nat.le_max_right _ _).trans hfuel
  have hc0 : max (Fn.bsW.fuelBound + 1)
      (Fn.BZ2_hbMakeCodeLengths.fuelBound + 1) ≤ fuel :=
    (Nat.le_max_left _ _).trans hc
  have h0 : Fn.bsW.fuelBound + 1 ≤ fuel := (Nat.le_max_left _ _).trans hc0
  have h1 : Fn.BZ2_hbMakeCodeLengths.fuelBound + 1 ≤ fuel :=
    (Nat.le_max_right _ _).trans hc0
  have h2 : Fn.BZ2_hbAssignCodes.fuelBound + 1 ≤ fuel :=
    (Nat.le_max_right _ _).trans hc
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) (bsW.linked_spec base fuel h0)
      (BZ2_hbMakeCodeLengths.linked_spec base fuel h1)
      (BZ2_hbAssignCodes.linked_spec base fuel h2) fuel he

end Bzip2.Bridge.Linked.sendMTFValues
