import fn.BZ2_hbMakeCodeLengths.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# `BZ2_hbMakeCodeLengths` needs 5216 bytes of stack

`BZ2_hbMakeCodeLengths_stack` is the stack bound of `BZ2_hbMakeCodeLengths` (`bridge/README.md`,
"The stack"). The function has three stack objects of its own, allocated in its entry block
(`huffman.c:75-77`): `heap` (`Int32 heap[BZ_MAX_ALPHA_SIZE + 2]`, 1040 bytes), `weight` and
`parent` (`Int32 [BZ_MAX_ALPHA_SIZE * 2]`, 2064 bytes each), which the layout reserves
1056 + 2080 + 2080 = 5216 bytes for (`Mem.reserve`). From a memory with room for them
(`StackRoom E m 5216`), on every input, undefined behaviour included, the run never stops with
`Stop.stack`, and when it returns the objects are dead and the live stack objects are those it
started with.

The function calls `BZ2_bz__AssertH__fail` (the `AssertH`s of `huffman.c:98` and `huffman.c:112`)
on a failed assertion,
which has a bound of 0 itself (`assertHFail_stack`), so the theorem assumes of that one
function that its call fits (`Env.CallsFit`).

The proof: the entry block `bb` is three `alloca`s and a jump (`bb_grows`: it grows the stack by
5216), every other block is neutral (`step_neutral`), `frame` gives the 5216 bytes back
(`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge

/-- The labels a run is at after the entry block: every one but `bb`, which no block jumps to. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- Every block but the entry block is neutral, and none jumps back to the entry block. -/
theorem step_neutral (E : Env) (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0)]) :
    ∀ l, AfterEntry l →
      StackNeutral E (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb19 .., _ => by
    unfold step bb19
    stack_neutral_calls hc
  | .bb21 .., _ => by
    unfold step bb21
    stack_neutral_calls hc
  | .bb27 .., _ => by
    unfold step bb27
    stack_neutral_calls hc
  | .bb31 .., _ => by
    unfold step bb31
    stack_neutral_calls hc
  | .bb40 .., _ => by
    unfold step bb40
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
  | .bb67 .., _ => by
    unfold step bb67
    stack_neutral_calls hc
  | .bb75 .., _ => by
    unfold step bb75
    stack_neutral_calls hc
  | .bb80 .., _ => by
    unfold step bb80
    stack_neutral_calls hc
  | .bb82 .., _ => by
    unfold step bb82
    stack_neutral_calls hc
  | .bb83 .., _ => by
    unfold step bb83
    stack_neutral_calls hc
  | .bb84 .., _ => by
    unfold step bb84
    stack_neutral_calls hc
  | .bb86 .., _ => by
    unfold step bb86
    stack_neutral_calls hc
  | .bb97 .., _ => by
    unfold step bb97
    stack_neutral_calls hc
  | .bb101 .., _ => by
    unfold step bb101
    stack_neutral_calls hc
  | .bb103 .., _ => by
    unfold step bb103
    stack_neutral_calls hc
  | .bb120 .., _ => by
    unfold step bb120
    stack_neutral_calls hc
  | .bb132 .., _ => by
    unfold step bb132
    stack_neutral_calls hc
  | .bb138 .., _ => by
    unfold step bb138
    stack_neutral_calls hc
  | .bb151 .., _ => by
    unfold step bb151
    stack_neutral_calls hc
  | .bb155 .., _ => by
    unfold step bb155
    stack_neutral_calls hc
  | .bb157 .., _ => by
    unfold step bb157
    stack_neutral_calls hc
  | .bb174 .., _ => by
    unfold step bb174
    stack_neutral_calls hc
  | .bb186 .., _ => by
    unfold step bb186
    stack_neutral_calls hc
  | .bb192 .., _ => by
    unfold step bb192
    stack_neutral_calls hc
  | .bb218 .., _ => by
    unfold step bb218
    stack_neutral_calls hc
  | .bb223 .., _ => by
    unfold step bb223
    stack_neutral_calls hc
  | .bb228 .., _ => by
    unfold step bb228
    stack_neutral_calls hc
  | .bb242 .., _ => by
    unfold step bb242
    stack_neutral_calls hc
  | .bb254 .., _ => by
    unfold step bb254
    stack_neutral_calls hc
  | .bb262 .., _ => by
    unfold step bb262
    stack_neutral_calls hc
  | .bb265 .., _ => by
    unfold step bb265
    stack_neutral_calls hc
  | .bb267 .., _ => by
    unfold step bb267
    stack_neutral_calls hc
  | .bb268 .., _ => by
    unfold step bb268
    stack_neutral_calls hc
  | .bb269 .., _ => by
    unfold step bb269
    stack_neutral_calls hc
  | .bb272 .., _ => by
    unfold step bb272
    stack_neutral_calls hc
  | .bb277 .., _ => by
    unfold step bb277
    stack_neutral_calls hc
  | .bb282 .., _ => by
    unfold step bb282
    stack_neutral_calls hc
  | .bb292 .., _ => by
    unfold step bb292
    stack_neutral_calls hc
  | .bb296 .., _ => by
    unfold step bb296
    stack_neutral_calls hc
  | .bb298 .., _ => by
    unfold step bb298
    stack_neutral_calls hc
  | .bb311 .., _ => by
    unfold step bb311
    stack_neutral_calls hc

/-- **The entry block** allocates the three stack objects: it grows the stack by what the layout
reserves for them, `Mem.reserve 1040 + Mem.reserve 2064 + Mem.reserve 2064 = 5216`, and jumps to a
block that is not the entry block. -/
theorem bb_grows (E : Env) (arg : Ptr) (arg14 : Ptr) (arg15 : Bits 32) (arg16 : Bits 32) :
    StackGrows E 5216 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg14 arg15 arg16) := by
  have h : StackGrows E (Mem.reserve 1040 + (Mem.reserve 2064 + (Mem.reserve 2064 + 0))) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l') (bb E arg arg14 arg15 arg16) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => StackGrows.alloca_bind fun i17 =>
      StackGrows.alloca_bind fun i18 => ?_
    exact (StackNeutral.pure (fun l' h => by cases h; trivial)).grows
  exact h

/-- **The run** from the entry block: it grows the stack by 5216, for any fuel. -/
theorem run_grows (E : Env) (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg : Ptr) (arg14 : Ptr) (arg15 : Bits 32) (arg16 : Bits 32) :
    StackGrows E 5216 0 (fun _ => True) (Step.run (step E) fuel (.bb arg arg14 arg15 arg16)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg14 arg15 arg16) fun s hs => ?_
    cases s with
    | jump l' => exact (StackNeutral.stepRun (step E) AfterEntry (step_neutral E hc) n l'
        (hs l' rfl)).within 0
    | ret r => exact (StackNeutral.pure trivial).within 0

/-- `lifted`: the run in its frame, which gives the stack objects back. -/
theorem lifted_within (E : Env) (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg : Ptr) (arg14 : Ptr) (arg15 : Bits 32) (arg16 : Bits 32) :
    StackWithin E 5216 (fun _ => True) (lifted E fuel arg arg14 arg15 arg16) :=
  StackGrows.of_frame (run_grows E hc fuel arg arg14 arg15 arg16)

/-- `entry`, as `Env.call` runs it. -/
theorem entry_within (E : Env) (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (args : List Val) : StackWithin E 5216 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x3 _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x0 x1 x2 x3) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- **`BZ2_hbMakeCodeLengths` needs 5216 bytes of stack**: in any `Env` whose call of
`BZ2_bz__AssertH__fail` fits, from any memory `m` with `StackRoom E m 5216`, on any arguments and
with any fuel, the run never stops with `Stop.stack`, and when it returns the live stack objects
take what they took in `m`: the function's three are dead. -/
theorem BZ2_hbMakeCodeLengths_stack (E : Env)
    (hc : E.CallsFit [("BZ2_bz__AssertH__fail", 0)])
    (m : Mem) (args : List Val) (fuel : Nat)
    (hs : StackRoom E m 5216) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
