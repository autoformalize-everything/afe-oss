import fn.BZ2_bzCompressInit.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzCompressInit` needs no stack

`BZ2_bzCompressInit_stack` is the stack bound (`bridge/README.md`, "The stack"). From a memory
with room for `0` bytes of stack objects (`StackRoom E m 0`), on every input, undefined behaviour
included, the run never stops with `Stop.stack`, and when it returns the live stack objects are
those it started with. The lifted code has no `alloca`. The theorem assumes the bounds of the
functions it calls (`Env.CallsFit`), all zero, and zero for the user's callbacks (`"*"`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzCompressInit

open Bzip2.Bridge

/-- Every block is neutral: no `alloca`, and calls that fit. -/
theorem step_neutral (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("init_RL", 0), ("prepare_new_block", 0), ("*", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc
  | .bb7 .. => by
    unfold step bb7
    stack_neutral_calls hc
  | .bb18 .. => by
    unfold step bb18
    stack_neutral_calls hc
  | .bb25 .. => by
    unfold step bb25
    stack_neutral_calls hc
  | .bb27 .. => by
    unfold step bb27
    stack_neutral_calls hc
  | .bb31 .. => by
    unfold step bb31
    stack_neutral_calls hc
  | .bb33 .. => by
    unfold step bb33
    stack_neutral_calls hc
  | .bb42 .. => by
    unfold step bb42
    stack_neutral_calls hc
  | .bb79 .. => by
    unfold step bb79
    stack_neutral_calls hc
  | .bb83 .. => by
    unfold step bb83
    stack_neutral_calls hc
  | .bb87 .. => by
    unfold step bb87
    stack_neutral_calls hc
  | .bb91 .. => by
    unfold step bb91
    stack_neutral_calls hc
  | .bb99 .. => by
    unfold step bb99
    stack_neutral_calls hc
  | .bb103 .. => by
    unfold step bb103
    stack_neutral_calls hc
  | .bb111 .. => by
    unfold step bb111
    stack_neutral_calls hc
  | .bb115 .. => by
    unfold step bb115
    stack_neutral_calls hc
  | .bb123 .. => by
    unfold step bb123
    stack_neutral_calls hc
  | .bb125 .. => by
    unfold step bb125
    stack_neutral_calls hc
  | .bb132 .. => by
    unfold step bb132
    stack_neutral_calls hc
  | .bb161 .. => by
    unfold step bb161
    stack_neutral_calls hc

/-- `entry`, as `Env.call` runs it, is neutral. -/
theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("init_RL", 0), ("prepare_new_block", 0), ("*", 0)])
    (fuel : Nat) (args : List Val) : StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry lifted
  split
  all_goals repeat' first
    | exact StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel _
    | stack_neutral_step

/-- The initializer needs zero stack bytes for every argument list and fuel, given the bounds of
its callees and callbacks. -/
theorem BZ2_bzCompressInit_stack (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("init_RL", 0), ("prepare_new_block", 0), ("*", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzCompressInit
