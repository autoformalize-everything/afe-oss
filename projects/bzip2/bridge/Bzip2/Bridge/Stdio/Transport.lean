import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Stdio.Depth

/-! # Environment facts used by the file specifications -/

namespace Bzip2.Bridge.Linked

open Library (link)

/-- At successive positive depths external calls agree in both directions.
A successful internal call can be replayed in the forward direction. -/
structure Forward (E F : Env) : Prop where
  glob : E.glob = F.glob
  stack : E.stack = F.stack
  place : E.stackPlace = F.stackPlace
  external : ∀ f, (∀ env k args, Library.call env k f args = none) → E.call f = F.call f
  calls : Depth.Extends E.call F.call

namespace Forward

theorem linked (base : Env) {n : Nat} (hn : 0 < n) :
    Forward (link base n) (link base (n + 1)) where
  glob := (link_glob base n).trans (link_glob base _).symm
  stack := (link_stack base n).trans (link_stack base _).symm
  place := (link_stackPlace base n).trans (link_stackPlace base _).symm
  external := call_link_eq base hn (Nat.succ_pos n)
  calls := Depth.calls base n

variable {E F : Env} (s : Forward E F)
include s

theorem room {m b} (h : StackRoom F m b) : StackRoom E m b := by
  simpa only [StackRoom, s.stack] using h

theorem malloc : E.call "malloc" = F.call "malloc" :=
  s.external _ (fun _ _ _ => rfl)

theorem free : E.call "free" = F.call "free" :=
  s.external _ (fun _ _ _ => rfl)

theorem ext (f : String) (hf : ∀ env k args, Library.call env k f args = none) :
    callExt E f = callExt F f := by
  funext args
  unfold callExt
  rw [s.external f hf]

theorem ferror : callExt E "ferror" = callExt F "ferror" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fread : callExt E "fread" = callExt F "fread" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fgetc : callExt E "fgetc" = callExt F "fgetc" :=
  s.ext _ (fun _ _ _ => rfl)

theorem ungetc : callExt E "ungetc" = callExt F "ungetc" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fwrite : callExt E "fwrite" = callExt F "fwrite" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fflush : callExt E "fflush" = callExt F "fflush" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fclose : callExt E "fclose" = callExt F "fclose" :=
  s.ext _ (fun _ _ _ => rfl)

theorem strcat : callExt E "strcat" = callExt F "strcat" :=
  s.ext _ (fun _ _ _ => rfl)

theorem strcmp : callExt E "strcmp" = callExt F "strcmp" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fopen : callExt E "fopen" = callExt F "fopen" :=
  s.ext _ (fun _ _ _ => rfl)

theorem fdopen : callExt E "fdopen" = callExt F "fdopen" :=
  s.ext _ (fun _ _ _ => rfl)

theorem ctype : callExt E "__ctype_b_loc" = callExt F "__ctype_b_loc" :=
  s.ext _ (fun _ _ _ => rfl)

end Forward
end Bzip2.Bridge.Linked
