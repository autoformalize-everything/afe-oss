import Bzip2.Bridge.Linked.Basic
import Bzip2.Bridge.Linked.BZ2_bzlibVersion
import fn.BZ2_bz__AssertH__fail.Spec

/-!
# The specification of the linked assertion handler

The version query uses its own linked specification. The base supplies the two
`fprintf` calls and `exit(3)`.
-/

namespace Bzip2.Bridge.Linked.BZ2_bz__AssertH__fail

open Fn.BZ2_bz__AssertH__fail

/-- The assertion handler's external calls, in the base environment. -/
structure Stdio (base : Env) (Io : Mem → Prop) : Prop where
  /-- Printing the diagnostic returns an int and leaves a usable stdio state on the 1007 path. -/
  fprintf1 : ∀ (arg : BitVec 32) m s, Io m → StderrHolds base.glob m s →
    ∃ (v : Bits 32) (m' : Mem),
      (callExt base "fprintf" [.ptr s, .ptr (base.glob "bzlib.c:.str"), .int 32 arg,
        .ptr (base.glob "bzlib.c:.str.5")]).run m = .ok (.int 32 v, m') ∧
      (arg = 1007 → Io m' ∧ ∃ s', StderrHolds base.glob m' s')
  /-- Printing the additional note on the 1007 path returns an int. -/
  fprintf2 : ∀ m s, Io m → StderrHolds base.glob m s →
    ∃ (v : Bits 32) (m' : Mem),
      (callExt base "fprintf" [.ptr s, .ptr (base.glob "bzlib.c:.str.1")]).run m =
        .ok (.int 32 v, m')
  /-- The base terminates the process with status 3. -/
  exit : ∀ m, (callExt base "exit" [.int 32 (3 : BitVec 32)]).run m = .error (.exit 3)

/-- With three units for the entry and one for dispatch, the linked assertion handler exits
with status 3. The linked version query needs only two units of the entry's fuel. -/
theorem linked_spec (base : Env) (Io : Mem → Prop) (stdio : Stdio base Io)
    (n : Nat) (hn : max 3 (1 + 1) + 1 ≤ n) :
    Spec (Library.link base n) Io ((Library.link base n).call "BZ2_bz__AssertH__fail") := by
  refine linked_of_entry (entry := entry) (fun _ _ _ => rfl) (fun E => Spec E Io) ?_ n hn
  intro fuel hfuel
  have hentry : 3 ≤ fuel := (Nat.le_max_left 3 (1 + 1)).trans hfuel
  have hver : 1 + 1 ≤ fuel := (Nat.le_max_right 3 (1 + 1)).trans hfuel
  have hc : ∀ arg, Callees (Library.link base fuel) Io arg := by
    cases fuel with
    | zero => omega
    | succ k =>
      have hfprintf (args : List Val) :
          callExt (Library.link base (k + 1)) "fprintf" args = callExt base "fprintf" args :=
        callExt_link_succ base k "fprintf" (fun _ _ _ => rfl) args
      have hexit (args : List Val) :
          callExt (Library.link base (k + 1)) "exit" args = callExt base "exit" args :=
        callExt_link_succ base k "exit" (fun _ _ _ => rfl) args
      intro arg
      refine ⟨BZ2_bzlibVersion.linked_spec base (k + 1) hver, ?_, ?_, ?_⟩
      · simpa only [link_glob, hfprintf] using stdio.fprintf1 arg
      · intro _
        simpa only [link_glob, hfprintf] using stdio.fprintf2
      · simpa only [hexit] using stdio.exit
  simpa only [Spec, StackRoom, link_stack, link_glob] using
    entry_spec (Library.link base fuel) Io hc fuel hentry

end Bzip2.Bridge.Linked.BZ2_bz__AssertH__fail
