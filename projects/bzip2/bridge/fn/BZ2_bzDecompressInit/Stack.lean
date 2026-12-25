import fn.BZ2_bzDecompressInit.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_bzDecompressInit` needs no stack

`BZ2_bzDecompressInit_stack` is the stack bound of `BZ2_bzDecompressInit` (`bridge/README.md`, "The
stack"). From a memory with room for `0` bytes of stack objects (`StackRoom E m 0`), on every
input, undefined behaviour included, the run never stops with `Stop.stack`, and when it returns
the live stack objects are those it started with.

`BZ2_bzDecompressInit` makes calls, so the theorem assumes of the functions it calls what their own
bounds say (`Env.CallsFit`): the calls use no stack of the semantics' objects.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressInit

open Bzip2.Bridge

/-- Every block of `BZ2_bzDecompressInit` is neutral: it makes no `alloca` and its calls fit (`hc`),
so from a memory with room it never stops with `Stop.stack` and leaves the live stack objects as
they were. -/
theorem step_neutral (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("*", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc
  | .bb5 .. => by
    unfold step bb5
    stack_neutral_calls hc
  | .bb8 .. => by
    unfold step bb8
    stack_neutral_calls hc
  | .bb13 .. => by
    unfold step bb13
    stack_neutral_calls hc
  | .bb18 .. => by
    unfold step bb18
    stack_neutral_calls hc
  | .bb22 .. => by
    unfold step bb22
    stack_neutral_calls hc
  | .bb24 .. => by
    unfold step bb24
    stack_neutral_calls hc
  | .bb28 .. => by
    unfold step bb28
    stack_neutral_calls hc
  | .bb30 .. => by
    unfold step bb30
    stack_neutral_calls hc
  | .bb39 .. => by
    unfold step bb39
    stack_neutral_calls hc
  | .bb58 .. => by
    unfold step bb58
    stack_neutral_calls hc

/-- The blocks, run from the entry block, preserve the stack. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("bz_config_ok", 0), ("*", 0)])
    (fuel : Nat) (arg : Ptr) (verbosity small : Bits 32) :
    StackNeutral E (fun _ => True) (lifted E fuel arg verbosity small) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg verbosity small)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("*", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- The initializer needs zero stack bytes for every argument list and fuel budget, given the
configuration check and indirect allocator stack contracts. -/
theorem BZ2_bzDecompressInit_stack (E : Env)
    (hc : E.CallsFit [("bz_config_ok", 0), ("*", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_bzDecompressInit
