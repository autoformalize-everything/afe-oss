import fn.fallbackQSort3.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `fallbackQSort3` needs 832 bytes of stack

`fallbackQSort3_stack` is the stack bound of `fallbackQSort3` (`bridge/README.md`, "The stack").
The function has two stack objects of its own, allocated in its entry block
(`blocksort.c:101-102`, `Lifted.lean:22-23`): `stackLo` and `stackHi`, each
`Int32 [FALLBACK_QSORT_STACK_SIZE]` (400 bytes), which the layout reserves
`Mem.reserve 400 + Mem.reserve 400 = 416 + 416 = 832` bytes for. From a memory with room for them
(`StackRoom E m 832`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the two arrays are dead and the live stack objects are those it
started with.

The function calls `BZ2_bz__AssertH__fail` (the `AssertH` of `blocksort.c:111`) and
`fallbackSimpleSort` (`blocksort.c:115`), each with a bound of 0 itself (`assertHFail_stack`,
`fallbackSimpleSort_stack`), so the theorem assumes of those two functions that their calls fit
(`Env.CallsFit`).

The proof is that of `fn/BZ2_hbMakeCodeLengths/Stack.lean`: the entry block `bb` is two
`alloca`s, two stores and a jump (`bb_grows`), every other block is neutral (`step_neutral`), and
`frame` gives the 832 bytes back (`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge

/-- The labels a run is at after the entry block: every one but `bb`, which no block jumps to. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- Every block but the entry block is neutral, and none jumps back to the entry block. -/
theorem step_neutral (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)]) :
    ∀ l, AfterEntry l →
      StackNeutral E (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb27 .., _ => by
    unfold step bb27
    stack_neutral_calls hc
  | .bb29 .., _ => by
    unfold step bb29
    stack_neutral_calls hc
  | .bb31 .., _ => by
    unfold step bb31
    stack_neutral_calls hc
  | .bb32 .., _ => by
    unfold step bb32
    stack_neutral_calls hc
  | .bb42 .., _ => by
    unfold step bb42
    stack_neutral_calls hc
  | .bb43 .., _ => by
    unfold step bb43
    stack_neutral_calls hc
  | .bb49 .., _ => by
    unfold step bb49
    stack_neutral_calls hc
  | .bb58 .., _ => by
    unfold step bb58
    stack_neutral_calls hc
  | .bb67 .., _ => by
    unfold step bb67
    stack_neutral_calls hc
  | .bb75 .., _ => by
    unfold step bb75
    stack_neutral_calls hc
  | .bb76 .., _ => by
    unfold step bb76
    stack_neutral_calls hc
  | .bb77 .., _ => by
    unfold step bb77
    stack_neutral_calls hc
  | .bb80 .., _ => by
    unfold step bb80
    stack_neutral_calls hc
  | .bb89 .., _ => by
    unfold step bb89
    stack_neutral_calls hc
  | .bb102 .., _ => by
    unfold step bb102
    stack_neutral_calls hc
  | .bb105 .., _ => by
    unfold step bb105
    stack_neutral_calls hc
  | .bb107 .., _ => by
    unfold step bb107
    stack_neutral_calls hc
  | .bb108 .., _ => by
    unfold step bb108
    stack_neutral_calls hc
  | .bb111 .., _ => by
    unfold step bb111
    stack_neutral_calls hc
  | .bb120 .., _ => by
    unfold step bb120
    stack_neutral_calls hc
  | .bb133 .., _ => by
    unfold step bb133
    stack_neutral_calls hc
  | .bb136 .., _ => by
    unfold step bb136
    stack_neutral_calls hc
  | .bb138 .., _ => by
    unfold step bb138
    stack_neutral_calls hc
  | .bb141 .., _ => by
    unfold step bb141
    stack_neutral_calls hc
  | .bb154 .., _ => by
    unfold step bb154
    stack_neutral_calls hc
  | .bb157 .., _ => by
    unfold step bb157
    stack_neutral_calls hc
  | .bb168 .., _ => by
    unfold step bb168
    stack_neutral_calls hc
  | .bb170 .., _ => by
    unfold step bb170
    stack_neutral_calls hc
  | .bb184 .., _ => by
    unfold step bb184
    stack_neutral_calls hc
  | .bb196 .., _ => by
    unfold step bb196
    stack_neutral_calls hc
  | .bb198 .., _ => by
    unfold step bb198
    stack_neutral_calls hc
  | .bb212 .., _ => by
    unfold step bb212
    stack_neutral_calls hc
  | .bb222 .., _ => by
    unfold step bb222
    stack_neutral_calls hc
  | .bb233 .., _ => by
    unfold step bb233
    stack_neutral_calls hc
  | .bb244 .., _ => by
    unfold step bb244
    stack_neutral_calls hc
  | .bb245, _ => by
    unfold step bb245
    stack_neutral_calls hc

/-- **The entry block** allocates the two stack objects: it grows the stack by what the layout
reserves for them, `Mem.reserve 400 + Mem.reserve 400 = 832`, and jumps to a block that is not the
entry block. -/
theorem bb_grows (E : Env) (arg : Ptr) (arg18 : Ptr) (arg19 : Bits 32) (arg20 : Bits 32) :
    StackGrows E 832 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg18 arg19 arg20) := by
  have h : StackGrows E (Mem.reserve 400 + (Mem.reserve 400 + 0)) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg arg18 arg19 arg20) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => StackGrows.alloca_bind fun i21 => ?_
    refine StackNeutral.grows ?_
    stack_neutral
  exact h

/-- **The run** from the entry block: it grows the stack by 832, for any fuel. -/
theorem run_grows (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)])
    (fuel : Nat) (arg : Ptr) (arg18 : Ptr) (arg19 : Bits 32) (arg20 : Bits 32) :
    StackGrows E 832 0 (fun _ => True) (Step.run (step E) fuel (.bb arg arg18 arg19 arg20)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg18 arg19 arg20) fun s hs => ?_
    cases s with
    | jump l' => exact (StackNeutral.stepRun (step E) AfterEntry (step_neutral E hc) n l'
        (hs l' rfl)).within 0
    | ret r => exact (StackNeutral.pure trivial).within 0

/-- `lifted`: the run in its frame, which gives the stack objects back. -/
theorem lifted_within (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)])
    (fuel : Nat) (arg : Ptr) (arg18 : Ptr) (arg19 : Bits 32) (arg20 : Bits 32) :
    StackWithin E 832 (fun _ => True) (lifted E fuel arg arg18 arg19 arg20) :=
  StackGrows.of_frame (run_grows E hc fuel arg arg18 arg19 arg20)

/-- `entry`, as `Env.call` runs it. -/
theorem entry_within (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)])
    (fuel : Nat) (args : List Val) : StackWithin E 832 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x3 _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x0 x1 x2 x3) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- **`fallbackQSort3` needs 832 bytes of stack**: in any `Env` whose calls of
`BZ2_bz__AssertH__fail` and `fallbackSimpleSort` fit, from any memory `m` with
`StackRoom E m 832`, on any arguments and with any fuel, the run never stops with `Stop.stack`,
and when it returns the live stack objects take what they took in `m`: the function's two are
dead. -/
theorem fallbackQSort3_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0), ("fallbackSimpleSort", 0)])
    (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 832) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.fallbackQSort3
