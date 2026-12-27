import fn.BZ2_bzdopen.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzdopen` needs 5040 bytes of stack

`BZ2_bzdopen_stack` is the stack bound (`bridge/README.md`, "The stack"). The function has no stack
object of its own. Its one call is of `bzopen_or_bzdopen`, which needs 5040 bytes
(`bzopen_or_bzdopen_stack`). `Example.lean` shows that 5024 bytes are too few.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzdopen

open Bzip2.Bridge

/-- The one block, which returns. -/
theorem step_within (E : Env) (hc : E.CallsFit [("bzopen_or_bzdopen", 5040)]) :
    ∀ l, True → StackWithin E 5040 (fun s => ∀ l', s = .jump l' → True) (step E l)
  | .bb arg arg1, _ => by
    unfold step bb
    refine StackWithin.bind (P := fun _ => True) ?_ fun _ _ =>
      (StackNeutral.pure fun _ _ => trivial).within _
    exact StackWithin.bind_neutral
      (StackWithin.call (hc _ _ (.inl (List.mem_singleton.mpr rfl))) (Nat.le_refl _) _)
      fun _ _ => StackNeutral.valAsPtr_neutral _

/-- **`BZ2_bzdopen` needs 5040 bytes of stack**, all of them `bzopen_or_bzdopen`'s: in any `Env`
whose calls fit, from any memory `m` with `StackRoom E m 5040`, on any arguments and with any fuel,
the run never stops with `Stop.stack`, and when it returns the live stack objects take what they
took in `m`. -/
theorem BZ2_bzdopen_stack (E : Env) (hc : E.CallsFit [("bzopen_or_bzdopen", 5040)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5040) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  refine StackWithin.bound ?_ hs
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    exact StackWithin.bind_neutral
      (StackWithin.stepRun (step E) (fun _ => True) (step_within E hc) fuel _ trivial)
      fun _ _ => StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

end Bzip2.Bridge.Fn.BZ2_bzdopen
