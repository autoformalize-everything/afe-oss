import fn.mainSort.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The stack bound of `mainSort` (`blocksort.c:751-1011`): 4688 bytes

The local arrays `runningOrder`, `bigDone`, `copyStart` and `copyEnd` (`blocksort.c:760-763`) take
1040 + 272 + 1040 + 1040 = 3392 bytes as the layout reserves them. The call of `mainQSort3`
(`blocksort.c:897-900`) needs 1296 more.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge

def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- A block with no `alloca` and no call but of functions that need no stack. -/
local macro "neutral_block " b:ident hc:ident : tactic =>
  `(tactic| (unfold step $b; apply StackNeutral.within 1296; stack_neutral_calls $hc))

set_option maxHeartbeats 2000000 in
/-- Every block after the entry keeps the live stack objects, and needs at most the 1296 bytes of
`mainQSort3`. -/
theorem step_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("mainQSort3", 1296), ("BZ2_bz__AssertH__fail", 0)]) :
    ∀ l, AfterEntry l →
      StackWithin E 1296 (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb33 .., _ => by neutral_block bb33 hc
  | .bb36 .., _ => by neutral_block bb36 hc
  | .bb37 .., _ => by neutral_block bb37 hc
  | .bb39 .., _ => by neutral_block bb39 hc
  | .bb44 .., _ => by neutral_block bb44 hc
  | .bb50 .., _ => by neutral_block bb50 hc
  | .bb52 .., _ => by neutral_block bb52 hc
  | .bb118 .., _ => by neutral_block bb118 hc
  | .bb120 .., _ => by neutral_block bb120 hc
  | .bb138 .., _ => by neutral_block bb138 hc
  | .bb140 .., _ => by neutral_block bb140 hc
  | .bb152 .., _ => by neutral_block bb152 hc
  | .bb154 .., _ => by neutral_block bb154 hc
  | .bb157 .., _ => by neutral_block bb157 hc
  | .bb158 .., _ => by neutral_block bb158 hc
  | .bb160 .., _ => by neutral_block bb160 hc
  | .bb171 .., _ => by neutral_block bb171 hc
  | .bb178 .., _ => by neutral_block bb178 hc
  | .bb180 .., _ => by neutral_block bb180 hc
  | .bb258 .., _ => by neutral_block bb258 hc
  | .bb260 .., _ => by neutral_block bb260 hc
  | .bb281 .., _ => by neutral_block bb281 hc
  | .bb283 .., _ => by neutral_block bb283 hc
  | .bb291 .., _ => by neutral_block bb291 hc
  | .bb297 .., _ => by neutral_block bb297 hc
  | .bb299 .., _ => by neutral_block bb299 hc
  | .bb301 .., _ => by neutral_block bb301 hc
  | .bb305 .., _ => by neutral_block bb305 hc
  | .bb335 .., _ => by neutral_block bb335 hc
  | .bb348 .., _ => by neutral_block bb348 hc
  | .bb354 .., _ => by neutral_block bb354 hc
  | .bb357 .., _ => by neutral_block bb357 hc
  | .bb359 .., _ => by neutral_block bb359 hc
  | .bb363 .., _ => by neutral_block bb363 hc
  | .bb365 .., _ => by neutral_block bb365 hc
  | .bb367 .., _ => by neutral_block bb367 hc
  | .bb375 .., _ => by neutral_block bb375 hc
  | .bb387 .., _ => by neutral_block bb387 hc
  | .bb389 .., _ => by neutral_block bb389 hc
  | .bb394 .., _ => by
    unfold step bb394
    refine StackWithin.bind_neutral
      (StackWithin.call (hc "mainQSort3" 1296 (.inl (by simp))) (Nat.le_refl 1296) _) fun _ _ => ?_
    stack_neutral_calls hc
  | .bb403 .., _ => by neutral_block bb403 hc
  | .bb409 .., _ => by neutral_block bb409 hc
  | .bb411 .., _ => by neutral_block bb411 hc
  | .bb416 .., _ => by neutral_block bb416 hc
  | .bb417 .., _ => by neutral_block bb417 hc
  | .bb418 .., _ => by neutral_block bb418 hc
  | .bb420 .., _ => by neutral_block bb420 hc
  | .bb441 .., _ => by neutral_block bb441 hc
  | .bb447 .., _ => by neutral_block bb447 hc
  | .bb452 .., _ => by neutral_block bb452 hc
  | .bb468 .., _ => by neutral_block bb468 hc
  | .bb476 .., _ => by neutral_block bb476 hc
  | .bb478 .., _ => by neutral_block bb478 hc
  | .bb486 .., _ => by neutral_block bb486 hc
  | .bb491 .., _ => by neutral_block bb491 hc
  | .bb507 .., _ => by neutral_block bb507 hc
  | .bb515 .., _ => by neutral_block bb515 hc
  | .bb517 .., _ => by neutral_block bb517 hc
  | .bb526 .., _ => by neutral_block bb526 hc
  | .bb531 .., _ => by neutral_block bb531 hc
  | .bb537 .., _ => by neutral_block bb537 hc
  | .bb538 .., _ => by neutral_block bb538 hc
  | .bb539 .., _ => by neutral_block bb539 hc
  | .bb541 .., _ => by neutral_block bb541 hc
  | .bb550 .., _ => by neutral_block bb550 hc
  | .bb554 .., _ => by neutral_block bb554 hc
  | .bb567 .., _ => by neutral_block bb567 hc
  | .bb570 .., _ => by neutral_block bb570 hc
  | .bb572 .., _ => by neutral_block bb572 hc
  | .bb574 .., _ => by neutral_block bb574 hc
  | .bb576 .., _ => by neutral_block bb576 hc
  | .bb586 .., _ => by neutral_block bb586 hc
  | .bb591 .., _ => by neutral_block bb591 hc
  | .bb593 .., _ => by neutral_block bb593 hc
  | .bb597 .., _ => by neutral_block bb597 hc
  | .bb600 .., _ => by neutral_block bb600 hc
  | .bb602 .., _ => by neutral_block bb602 hc
  | .bb604 .., _ => by neutral_block bb604 hc
  | .bb608, _ => by neutral_block bb608 hc

/-- The entry block allocates the four local arrays. -/
theorem bb_grows (E : Env) (arg arg23 arg24 arg25 : Ptr)
    (arg26 arg27 : Bits 32) (arg28 : Ptr) :
    StackGrows E 3392 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg23 arg24 arg25 arg26 arg27 arg28) := by
  have h : StackGrows E
      (Mem.reserve 1024 + (Mem.reserve 256 + (Mem.reserve 1024 + (Mem.reserve 1024 + 0)))) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg23 arg24 arg25 arg26 arg27 arg28) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => StackGrows.alloca_bind fun i29 =>
      StackGrows.alloca_bind fun i30 => StackGrows.alloca_bind fun i31 => ?_
    refine StackNeutral.grows ?_
    stack_neutral
  exact h

/-- The run needs the 3392 bytes of the arrays and up to 1296 more in a call. -/
theorem run_grows (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("mainQSort3", 1296), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg arg23 arg24 arg25 : Ptr)
    (arg26 arg27 : Bits 32) (arg28 : Ptr) :
    StackGrows E 3392 1296 (fun _ => True)
      (Step.run (step E) fuel (.bb arg arg23 arg24 arg25 arg26 arg27 arg28)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within
      (bb_grows E arg arg23 arg24 arg25 arg26 arg27 arg28) fun s hs => ?_
    cases s with
    | jump l' => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l' (hs l' rfl)
    | ret r => exact (StackNeutral.pure trivial).within 1296

/-- The frame gives the arrays back on return. -/
theorem lifted_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("mainQSort3", 1296), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg arg23 arg24 arg25 : Ptr)
    (arg26 arg27 : Bits 32) (arg28 : Ptr) :
    StackWithin E 4688 (fun _ => True)
      (lifted E fuel arg arg23 arg24 arg25 arg26 arg27 arg28) :=
  StackGrows.of_frame (run_grows E hc fuel arg arg23 arg24 arg25 arg26 arg27 arg28)

/-- `entry`, on every argument list. -/
theorem entry_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("mainQSort3", 1296), ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (args : List Val) :
    StackWithin E 4688 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x3 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x4 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x5 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x6 _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x0 x1 x2 x3 x4 x5 x6) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- **`mainSort` needs 4688 bytes of stack**: with that much room, no run stops with `Stop.stack`,
on any arguments and memory and with any fuel, and a return leaves exactly the caller's live stack
objects. -/
theorem mainSort_stack (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("mainQSort3", 1296), ("BZ2_bz__AssertH__fail", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 4688) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.mainSort
