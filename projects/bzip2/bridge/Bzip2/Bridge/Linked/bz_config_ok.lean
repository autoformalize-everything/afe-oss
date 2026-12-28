import Bzip2.Bridge.Linked.Basic
import fn.bz_config_ok.Proof
import fn.bz_config_ok.Spec

/-! # The specification of linked `bz_config_ok` -/

namespace Bzip2.Bridge.Linked.bz_config_ok

open Fn.bz_config_ok

/-- The linked call meets its entry specification after one dispatch step. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "bz_config_ok") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  simpa only [Spec, StackRoom, link_stack] using
    entry_spec (Library.link base fuel) fuel hfuel

end Bzip2.Bridge.Linked.bz_config_ok
