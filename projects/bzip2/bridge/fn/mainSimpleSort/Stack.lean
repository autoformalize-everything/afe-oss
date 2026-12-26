import fn.mainSimpleSort.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The stack bound of `mainSimpleSort`

The lifted function allocates no stack objects. Its only callee is `mainGtU`, whose stack
bound is zero. This theorem covers every input, including runs that stop for another reason.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Bridge

/-- Each block preserves the live stack when the call to `mainGtU` fits. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("mainGtU", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by unfold step bb; stack_neutral_calls hc
  | .bb15 .. => by unfold step bb15; stack_neutral_calls hc
  | .bb20 .. => by unfold step bb20; stack_neutral_calls hc
  | .bb22 .. => by unfold step bb22; stack_neutral_calls hc
  | .bb24 .. => by unfold step bb24; stack_neutral_calls hc
  | .bb26 .. => by unfold step bb26; stack_neutral_calls hc
  | .bb31 .. => by unfold step bb31; stack_neutral_calls hc
  | .bb34 .. => by unfold step bb34; stack_neutral_calls hc
  | .bb38 .. => by unfold step bb38; stack_neutral_calls hc
  | .bb47 .. => by unfold step bb47; stack_neutral_calls hc
  | .bb60 .. => by unfold step bb60; stack_neutral_calls hc
  | .bb66 .. => by unfold step bb66; stack_neutral_calls hc
  | .bb70 .. => by unfold step bb70; stack_neutral_calls hc
  | .bb79 .. => by unfold step bb79; stack_neutral_calls hc
  | .bb92 .. => by unfold step bb92; stack_neutral_calls hc
  | .bb98 .. => by unfold step bb98; stack_neutral_calls hc
  | .bb102 .. => by unfold step bb102; stack_neutral_calls hc
  | .bb111 .. => by unfold step bb111; stack_neutral_calls hc
  | .bb124 .. => by unfold step bb124; stack_neutral_calls hc
  | .bb133 .. => by unfold step bb133; stack_neutral_calls hc
  | .bb135 .. => by unfold step bb135; stack_neutral_calls hc

/-- Any number of block steps preserves the live stack. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("mainGtU", 0)]) (fuel : Nat)
    (arg arg4 arg5 : Ptr) (arg6 arg7 arg8 arg9 : Bits 32) (arg10 : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg arg4 arg5 arg6 arg7 arg8 arg9 arg10) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel
    (.bb arg arg4 arg5 arg6 arg7 arg8 arg9 arg10)

/-- The entry wrapper preserves the live stack, including on malformed argument lists. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit [("mainGtU", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- From zero bytes of available stack, no run stops for lack of stack space; a successful run
restores the live stack. -/
theorem mainSimpleSort_stack (E : Env) (hc : E.CallsFit [("mainGtU", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.mainSimpleSort
