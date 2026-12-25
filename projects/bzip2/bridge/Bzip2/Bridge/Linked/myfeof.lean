import Bzip2.Bridge.Linked.Basic
import fn.myfeof.Proof

/-! # The specification of linked `myfeof` -/

namespace Bzip2.Bridge.Linked.myfeof

open Fn.myfeof

/-- The linked call meets the entry specification. The two stdio calls used in the
specification go to the base at both depths. -/
theorem linked_spec (base : Env) (n : Nat) (hn : 3 + 1 ≤ n) :
    Spec (Library.link base n) ((Library.link base n).call "myfeof") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) Spec ?_ n hn
  intro fuel hfuel
  cases fuel with
  | zero => omega
  | succ fuel =>
    have fgetc (k : Nat) (args : List Val) :
        callExt (Library.link base (k + 1)) "fgetc" args = callExt base "fgetc" args :=
      callExt_link_succ base k "fgetc" (fun _ _ _ => rfl) args
    have ungetc (k : Nat) (args : List Val) :
        callExt (Library.link base (k + 1)) "ungetc" args = callExt base "ungetc" args :=
      callExt_link_succ base k "ungetc" (fun _ _ _ => rfl) args
    simpa only [Spec, StackRoom, link_stack, Callees, Post, fgetc, ungetc] using
      entry_spec (Library.link base (fuel + 1)) (fuel + 1) hfuel

end Bzip2.Bridge.Linked.myfeof
