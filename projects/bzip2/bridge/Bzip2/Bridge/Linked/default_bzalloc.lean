import Bzip2.Bridge.Linked.Basic
import fn.default_bzalloc.Proof
import fn.default_bzalloc.Spec

/-! # The specification of linked `default_bzalloc` -/

namespace Bzip2.Bridge.Linked.default_bzalloc

open Fn.default_bzalloc

/-- External allocation calls are supplied by the base environment. -/
theorem linked_spec (base : Env) (n : Nat) (hn : max 1 1 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "default_bzalloc") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  have hentry : 1 ≤ fuel := (Nat.le_max_left 1 1).trans hfuel
  cases fuel with
  | zero => omega
  | succ k =>
    have hcall (j : Nat) : (Library.link base (j + 1)).call "malloc" =
        base.call "malloc" :=
      call_link_succ base j _ (fun _ _ _ => rfl)
    simpa only [Spec, StackRoom, link_stack, Malloc, hcall] using
      entry_spec (Library.link base (k + 1)) (k + 1) hentry

end Bzip2.Bridge.Linked.default_bzalloc
