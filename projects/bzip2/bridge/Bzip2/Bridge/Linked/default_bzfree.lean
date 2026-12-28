import Bzip2.Bridge.Linked.Basic
import fn.default_bzfree.Proof
import fn.default_bzfree.Spec

/-! # The specification of linked `default_bzfree` -/

namespace Bzip2.Bridge.Linked.default_bzfree

open Fn.default_bzfree

/-- External allocation calls are supplied by the base environment. -/
theorem linked_spec (base : Env) (n : Nat) (hn : max 3 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "default_bzfree") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have hentry : 3 ≤ fuel := (Nat.le_max_left 3 1).trans hfuel
  cases fuel with
  | zero => omega
  | succ k =>
    have hcall (j : Nat) : (Library.link base (j + 1)).call "free" =
        base.call "free" :=
      call_link_succ base j _ (fun _ _ _ => rfl)
    simpa only [Spec, StackRoom, link_stack, Free, hcall] using
      entry_spec (Library.link base (k + 1)) (k + 1) hentry

end Bzip2.Bridge.Linked.default_bzfree
