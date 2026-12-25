import fn.unRLE_obuf_to_output_SMALL.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `unRLE_obuf_to_output_SMALL` needs no stack

`unRLE_obuf_to_output_SMALL_stack` is the stack bound of `unRLE_obuf_to_output_SMALL`
(`bridge/README.md`, "The stack"). From a memory with room for `0` bytes of stack objects
(`StackRoom E m 0`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the live stack objects are those it started with.

The lifted code makes no `alloca`. Its one callee is `BZ2_indexIntoF`, whose own bound is
`0` (`results/BZ2_indexIntoF.toml`), so the theorem assumes `E.CallsFit` with that budget.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge

set_option maxHeartbeats 2000000 in
/-- Every block of `unRLE_obuf_to_output_SMALL` is neutral: it makes no `alloca` and its calls fit
(`hc`), so from a memory with room it never stops with `Stop.stack` and leaves the live stack
objects as they were. Sixty-three blocks with up to five calls each need more than the
default heartbeats. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("BZ2_indexIntoF", 0)]) :
    ∀ l, StackNeutral E (fun _ => True) (step E l)
  | .bb .. => by
    unfold step bb
    stack_neutral_calls hc
  | .bb4 .. => by
    unfold step bb4
    stack_neutral_calls hc
  | .bb5 .. => by
    unfold step bb5
    stack_neutral_calls hc
  | .bb12 .. => by
    unfold step bb12
    stack_neutral_calls hc
  | .bb17 .. => by
    unfold step bb17
    stack_neutral_calls hc
  | .bb62 .. => by
    unfold step bb62
    stack_neutral_calls hc
  | .bb68 .. => by
    unfold step bb68
    stack_neutral_calls hc
  | .bb69 .. => by
    unfold step bb69
    stack_neutral_calls hc
  | .bb77 .. => by
    unfold step bb77
    stack_neutral_calls hc
  | .bb85 .. => by
    unfold step bb85
    stack_neutral_calls hc
  | .bb98 .. => by
    unfold step bb98
    stack_neutral_calls hc
  | .bb134 .. => by
    unfold step bb134
    stack_neutral_calls hc
  | .bb147 .. => by
    unfold step bb147
    stack_neutral_calls hc
  | .bb150 .. => by
    unfold step bb150
    stack_neutral_calls hc
  | .bb172 .. => by
    unfold step bb172
    stack_neutral_calls hc
  | .bb177 .. => by
    unfold step bb177
    stack_neutral_calls hc
  | .bb180 .. => by
    unfold step bb180
    stack_neutral_calls hc
  | .bb189 .. => by
    unfold step bb189
    stack_neutral_calls hc
  | .bb225 .. => by
    unfold step bb225
    stack_neutral_calls hc
  | .bb238 .. => by
    unfold step bb238
    stack_neutral_calls hc
  | .bb241 .. => by
    unfold step bb241
    stack_neutral_calls hc
  | .bb263 .. => by
    unfold step bb263
    stack_neutral_calls hc
  | .bb268 .. => by
    unfold step bb268
    stack_neutral_calls hc
  | .bb271 .. => by
    unfold step bb271
    stack_neutral_calls hc
  | .bb280 .. => by
    unfold step bb280
    stack_neutral_calls hc
  | .bb316 .. => by
    unfold step bb316
    stack_neutral_calls hc
  | .bb329 .. => by
    unfold step bb329
    stack_neutral_calls hc
  | .bb332 .. => by
    unfold step bb332
    stack_neutral_calls hc
  | .bb354 .. => by
    unfold step bb354
    stack_neutral_calls hc
  | .bb359 .. => by
    unfold step bb359
    stack_neutral_calls hc
  | .bb362 .. => by
    unfold step bb362
    stack_neutral_calls hc
  | .bb370 .. => by
    unfold step bb370
    stack_neutral_calls hc
  | .bb406 .. => by
    unfold step bb406
    stack_neutral_calls hc
  | .bb419 .. => by
    unfold step bb419
    stack_neutral_calls hc
  | .bb422 .. => by
    unfold step bb422
    stack_neutral_calls hc
  | .bb447 .. => by
    unfold step bb447
    stack_neutral_calls hc
  | .bb483 .. => by
    unfold step bb483
    stack_neutral_calls hc
  | .bb496 .. => by
    unfold step bb496
    stack_neutral_calls hc
  | .bb499 .. => by
    unfold step bb499
    stack_neutral_calls hc
  | .bb515 .. => by
    unfold step bb515
    stack_neutral_calls hc
  | .bb516 .. => by
    unfold step bb516
    stack_neutral_calls hc
  | .bb523 .. => by
    unfold step bb523
    stack_neutral_calls hc
  | .bb528 .. => by
    unfold step bb528
    stack_neutral_calls hc
  | .bb573 .. => by
    unfold step bb573
    stack_neutral_calls hc
  | .bb579 .. => by
    unfold step bb579
    stack_neutral_calls hc
  | .bb580 .. => by
    unfold step bb580
    stack_neutral_calls hc
  | .bb588 .. => by
    unfold step bb588
    stack_neutral_calls hc
  | .bb596 .. => by
    unfold step bb596
    stack_neutral_calls hc
  | .bb609 .. => by
    unfold step bb609
    stack_neutral_calls hc
  | .bb652 .. => by
    unfold step bb652
    stack_neutral_calls hc
  | .bb657 .. => by
    unfold step bb657
    stack_neutral_calls hc
  | .bb660 .. => by
    unfold step bb660
    stack_neutral_calls hc
  | .bb669 .. => by
    unfold step bb669
    stack_neutral_calls hc
  | .bb712 .. => by
    unfold step bb712
    stack_neutral_calls hc
  | .bb717 .. => by
    unfold step bb717
    stack_neutral_calls hc
  | .bb720 .. => by
    unfold step bb720
    stack_neutral_calls hc
  | .bb729 .. => by
    unfold step bb729
    stack_neutral_calls hc
  | .bb772 .. => by
    unfold step bb772
    stack_neutral_calls hc
  | .bb777 .. => by
    unfold step bb777
    stack_neutral_calls hc
  | .bb780 .. => by
    unfold step bb780
    stack_neutral_calls hc
  | .bb788 .. => by
    unfold step bb788
    stack_neutral_calls hc
  | .bb834 .. => by
    unfold step bb834
    stack_neutral_calls hc
  | .bb870 .. => by
    unfold step bb870
    stack_neutral_calls hc

/-- The blocks, run for `fuel` steps from the entry block: neutral. -/
theorem lifted_neutral (E : Env) (hc : E.CallsFit [("BZ2_indexIntoF", 0)])
    (fuel : Nat) (arg : Ptr) :
    StackNeutral E (fun _ => True) (lifted E fuel arg) :=
  StackNeutral.stepRun_all (step E) (step_neutral E hc) fuel (.bb arg)

/-- `entry`, as `Env.call` runs it: neutral. -/
theorem entry_neutral (E : Env) (hc : E.CallsFit [("BZ2_indexIntoF", 0)])
    (fuel : Nat) (args : List Val) :
    StackNeutral E (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  all_goals repeat' first | apply lifted_neutral _ hc | stack_neutral_step

/-- **`unRLE_obuf_to_output_SMALL` needs no stack**: in any `Env` whose calls fit, from any memory
`m` with `StackRoom E m 0`, on any arguments and with any fuel, the run never stops with
`Stop.stack`, and when it returns the live stack objects take what they took in `m`. -/
theorem unRLE_obuf_to_output_SMALL_stack (E : Env) (hc : E.CallsFit [("BZ2_indexIntoF", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 0) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackNeutral.bound (entry_neutral E hc fuel args) hs

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
