import fn.bzopen_or_bzdopen.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `bzopen_or_bzdopen` needs 5040 bytes of stack

`bzopen_or_bzdopen_stack` is the stack bound (`bridge/README.md`, "The stack"). The function has
three stack objects of its own, allocated in its entry block (`bzlib.c:1393-1398`): `bzerr` (4
bytes), `unused` (5000) and `mode2` (10), for which the layout reserves 16 + 5008 + 16 = 5040 bytes
(`Mem.reserve`). From a memory with room for them, on every input, undefined behaviour included, the
run never stops with `Stop.stack`, and when it returns the live stack objects are those it started
with. It assumes of its eight callees that they fit in 0 bytes more: `BZ2_bzWriteOpen` and
`BZ2_bzReadOpen` do (their own stack theorems), and the C library's functions have no stack here.
`Example.lean` shows that 5024 bytes are too few.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge

/-- The labels a run is at after the entry block: every one but `bb`, which no block jumps to. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- Every block but the entry block is neutral, and none jumps back to the entry block. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("__ctype_b_loc", 0), ("strcat", 0),
      ("strcmp", 0), ("fopen", 0), ("fdopen", 0), ("BZ2_bzWriteOpen", 0), ("BZ2_bzReadOpen", 0),
      ("fclose", 0)]) :
    ∀ l, AfterEntry l →
      StackNeutral E (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb19 .., _ => by
    unfold step bb19
    stack_neutral_calls hc
  | .bb22 .., _ => by
    unfold step bb22
    stack_neutral_calls hc
  | .bb26 .., _ => by
    unfold step bb26
    stack_neutral_calls hc
  | .bb27 .., _ => by
    unfold step bb27
    stack_neutral_calls hc
  | .bb28 .., _ => by
    unfold step bb28
    stack_neutral_calls hc
  | .bb39 .., _ => by
    unfold step bb39
    stack_neutral_calls hc
  | .bb44 .., _ => by
    unfold step bb44
    stack_neutral_calls hc
  | .bb46 .., _ => by
    unfold step bb46
    stack_neutral_calls hc
  | .bb55 .., _ => by
    unfold step bb55
    stack_neutral_calls hc
  | .bb57 .., _ => by
    unfold step bb57
    stack_neutral_calls hc
  | .bb60 .., _ => by
    unfold step bb60
    stack_neutral_calls hc
  | .bb68 .., _ => by
    unfold step bb68
    stack_neutral_calls hc
  | .bb72 .., _ => by
    unfold step bb72
    stack_neutral_calls hc
  | .bb75 .., _ => by
    unfold step bb75
    stack_neutral_calls hc
  | .bb78 .., _ => by
    unfold step bb78
    stack_neutral_calls hc
  | .bb80 .., _ => by
    unfold step bb80
    stack_neutral_calls hc
  | .bb88 .., _ => by
    unfold step bb88
    stack_neutral_calls hc
  | .bb91 .., _ => by
    unfold step bb91
    stack_neutral_calls hc
  | .bb93 .., _ => by
    unfold step bb93
    stack_neutral_calls hc
  | .bb99 .., _ => by
    unfold step bb99
    stack_neutral_calls hc
  | .bb103 .., _ => by
    unfold step bb103
    stack_neutral_calls hc

/-- **The entry block** allocates the three stack objects: it grows the stack by what the layout
reserves for them, and jumps to a block that is not the entry block. -/
theorem bb_grows (E : Env) (arg : Ptr) (arg10 : Bits 32) (arg11 : Ptr) (arg12 : Bits 32) :
    StackGrows E 5040 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg10 arg11 arg12) := by
  have h : StackGrows E (Mem.reserve 4 + (Mem.reserve 5000 + (Mem.reserve 10 + 0))) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg arg10 arg11 arg12) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => StackGrows.alloca_bind fun i13 =>
      StackGrows.alloca_bind fun i14 => StackNeutral.grows ?_
    stack_neutral
  exact h

/-- **The run** from the entry block: it grows the stack by 5040, for any fuel. -/
theorem run_grows (E : Env) (hc : E.CallsFit [("__ctype_b_loc", 0), ("strcat", 0),
      ("strcmp", 0), ("fopen", 0), ("fdopen", 0), ("BZ2_bzWriteOpen", 0), ("BZ2_bzReadOpen", 0),
      ("fclose", 0)])
    (fuel : Nat) (arg : Ptr) (arg10 : Bits 32) (arg11 : Ptr) (arg12 : Bits 32) :
    StackGrows E 5040 0 (fun _ => True)
      (Step.run (step E) fuel (.bb arg arg10 arg11 arg12)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg10 arg11 arg12) fun s hs => ?_
    cases s with
    | jump l' => exact (StackNeutral.stepRun (step E) AfterEntry (step_neutral E hc) n l'
        (hs l' rfl)).within 0
    | ret r => exact (StackNeutral.pure trivial).within 0

/-- `entry`, as `Env.call` runs it: the run in its frame, which gives the stack objects back. -/
theorem entry_within (E : Env) (hc : E.CallsFit [("__ctype_b_loc", 0), ("strcat", 0),
      ("strcmp", 0), ("fopen", 0), ("fdopen", 0), ("BZ2_bzWriteOpen", 0), ("BZ2_bzReadOpen", 0),
      ("fclose", 0)])
    (fuel : Nat) (args : List Val) : StackWithin E 5040 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x3 _ => ?_
    exact StackWithin.bind_neutral (StackGrows.of_frame (run_grows E hc fuel x0 x1 x2 x3))
      fun _ _ => StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- **`bzopen_or_bzdopen` needs 5040 bytes of stack**: in any `Env` whose calls fit, from any memory
`m` with `StackRoom E m 5040`, on any arguments and with any fuel, the run never stops with
`Stop.stack`, and when it returns the live stack objects take what they took in `m`: the function's
three are dead. -/
theorem bzopen_or_bzdopen_stack (E : Env) (hc : E.CallsFit [("__ctype_b_loc", 0), ("strcat", 0),
      ("strcmp", 0), ("fopen", 0), ("fdopen", 0), ("BZ2_bzWriteOpen", 0), ("BZ2_bzReadOpen", 0),
      ("fclose", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5040) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.bzopen_or_bzdopen
