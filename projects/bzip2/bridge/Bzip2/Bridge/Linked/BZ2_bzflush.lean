import Bzip2.Bridge.Linked.Basic
import fn.BZ2_bzflush.Proof
import fn.BZ2_bzflush.Spec

/-! # The specification of linked `BZ2_bzflush` -/

namespace Bzip2.Bridge.Linked.BZ2_bzflush

open Fn.BZ2_bzflush

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "BZ2_bzflush") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.BZ2_bzflush
