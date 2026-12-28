import Bzip2.Bridge.Linked.Basic
import fn.BZ2_bsInitWrite.Proof
import fn.BZ2_bsInitWrite.Spec

/-! # The specification of linked `BZ2_bsInitWrite` -/

namespace Bzip2.Bridge.Linked.BZ2_bsInitWrite

open Fn.BZ2_bsInitWrite

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_bsInitWrite") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.BZ2_bsInitWrite
