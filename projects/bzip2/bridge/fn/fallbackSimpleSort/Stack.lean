import fn.fallbackSimpleSort.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! `fallbackSimpleSort` (`blocksort.c:30-59`) has no `alloca` or calls. -/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge

theorem step_neutral (E : Env) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral
  | .bb7 .. => by unfold step bb7; stack_neutral
  | .bb10 .. => by unfold step bb10; stack_neutral
  | .bb12 .. => by unfold step bb12; stack_neutral
  | .bb14 .. => by unfold step bb14; stack_neutral
  | .bb22 .. => by unfold step bb22; stack_neutral
  | .bb24 .. => by unfold step bb24; stack_neutral
  | .bb34 .. => by unfold step bb34; stack_neutral
  | .bb43 .. => by unfold step bb43; stack_neutral
  | .bb50 .. => by unfold step bb50; stack_neutral
  | .bb52 .. => by unfold step bb52; stack_neutral
  | .bb54 .. => by unfold step bb54; stack_neutral
  | .bb62 .. => by unfold step bb62; stack_neutral
  | .bb64 .. => by unfold step bb64; stack_neutral
  | .bb74 .. => by unfold step bb74; stack_neutral
  | .bb83 .. => by unfold step bb83; stack_neutral
  | .bb89 => by unfold step bb89; stack_neutral

theorem lifted_neutral (E : Env) (fuel : Nat) (p ec : Ptr) (lo hi : Bits 32) :
    StackNeutral E (fun _ => True) (lifted E fuel p ec lo hi) :=
  StackNeutral.stepRun_all (step E) (step_neutral E) fuel (.bb p ec lo hi)

theorem entry_neutral (E : Env) (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral | stack_neutral_step

/-- Every run, including one that encounters UB, avoids `Stop.stack` and preserves the
live stack objects on return. -/
theorem fallbackSimpleSort_stack (E : Env) (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E fuel args) hs

end Bzip2.Bridge.Fn.fallbackSimpleSort
