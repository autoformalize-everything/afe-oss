import Bzip2.Bridge.Linked.Basic
import fn.unRLE_obuf_to_output_FAST.Spec

/-! # The specification of linked `unRLE_obuf_to_output_FAST` -/

namespace Bzip2.Bridge.Linked.unRLE_obuf_to_output_FAST

open Fn.unRLE_obuf_to_output_FAST

/-- The linked call meets the entry specification with one extra unit of fuel for dispatch. -/
theorem linked_spec (base : Env) (n : Nat) (hn : fuelBound + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "unRLE_obuf_to_output_FAST") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.unRLE_obuf_to_output_FAST
