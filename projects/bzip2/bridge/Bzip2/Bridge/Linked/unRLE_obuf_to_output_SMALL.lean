import Bzip2.Bridge.Linked.BZ2_indexIntoF
import fn.BZ2_indexIntoF.Implies
import fn.unRLE_obuf_to_output_SMALL.Spec

/-! # The specification of linked `unRLE_obuf_to_output_SMALL` -/

namespace Bzip2.Bridge.Linked.unRLE_obuf_to_output_SMALL

open Fn.unRLE_obuf_to_output_SMALL
open Library (link)

def bound : Nat := max fuelBound (Fn.BZ2_indexIntoF.fuelBound + 1) + 1

/-- The linked bucket search supplies the walk's `IndexIntoF` contract. -/
theorem linked_spec (base : Env) (n : Nat) (hn : bound ≤ n) :
    Spec (link base n) ((link base n).call "unRLE_obuf_to_output_SMALL") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  obtain ⟨he, hi⟩ := max_le_iff.mp hfuel
  have hix := Fn.BZ2_indexIntoF.indexIntoF_of_spec (link base fuel)
    (BZ2_indexIntoF.linked_spec base fuel hi)
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (link base fuel) hix fuel he

end Bzip2.Bridge.Linked.unRLE_obuf_to_output_SMALL
