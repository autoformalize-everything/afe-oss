import fn.fallbackSort.Lifted
import Bzip2.Bridge.Proofs.Stack

/-! Stack bound of the lifted `fallbackSort` (`blocksort.c:211-329`).
The local `ftab` and `ftabCopy` arrays (`blocksort.c:218-219`) reserve 1040 bytes each.
The call of `fallbackQSort3` (`blocksort.c:297`) needs 832 further bytes. -/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge

def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- All post-entry blocks preserve the live stack, apart from the space temporarily used by
`fallbackQSort3`, bounded by 832 bytes. -/
theorem step_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("fallbackQSort3", 832),
                      ("BZ2_bz__AssertH__fail", 0)]) :
    ∀ l, AfterEntry l →
      StackWithin E 832 (fun s => ∀ l', s = .jump l' → AfterEntry l') (step E l)
  | .bb .., h => h.elim
  | .bb27 .., _ => by
    unfold step bb27
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb30 .., _ => by
    unfold step bb30
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb31 .., _ => by
    unfold step bb31
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb33 .., _ => by
    unfold step bb33
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb39 .., _ => by
    unfold step bb39
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb41 .., _ => by
    unfold step bb41
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb52 .., _ => by
    unfold step bb52
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb54 .., _ => by
    unfold step bb54
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb63 .., _ => by
    unfold step bb63
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb65 .., _ => by
    unfold step bb65
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb77 .., _ => by
    unfold step bb77
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb79 .., _ => by
    unfold step bb79
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb94 .., _ => by
    unfold step bb94
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb97 .., _ => by
    unfold step bb97
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb99 .., _ => by
    unfold step bb99
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb105 .., _ => by
    unfold step bb105
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb107 .., _ => by
    unfold step bb107
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb124 .., _ => by
    unfold step bb124
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb126 .., _ => by
    unfold step bb126
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb155 .., _ => by
    unfold step bb155
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb157 .., _ => by
    unfold step bb157
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb160 .., _ => by
    unfold step bb160
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb161 .., _ => by
    unfold step bb161
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb163 .., _ => by
    unfold step bb163
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb187 .., _ => by
    unfold step bb187
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb189 .., _ => by
    unfold step bb189
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb203 .., _ => by
    unfold step bb203
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb205 .., _ => by
    unfold step bb205
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb215 .., _ => by
    unfold step bb215
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb221 .., _ => by
    unfold step bb221
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb224 .., _ => by
    unfold step bb224
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb233 .., _ => by
    unfold step bb233
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb236 .., _ => by
    unfold step bb236
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb241 .., _ => by
    unfold step bb241
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb255 .., _ => by
    unfold step bb255
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb257 .., _ => by
    unfold step bb257
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb267 .., _ => by
    unfold step bb267
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb273 .., _ => by
    unfold step bb273
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb276 .., _ => by
    unfold step bb276
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb286 .., _ => by
    unfold step bb286
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb289 .., _ => by
    unfold step bb289
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb293 .., _ => by
    unfold step bb293
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb295 .., _ => by
    unfold step bb295
    refine StackNeutral.bind_within (StackNeutral.sub_neutral _ _ _ _) fun i296 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.add_neutral _ _ _ _) fun i297 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.add_neutral _ _ _ _) fun i298 _ => ?_
    exact StackWithin.bind_neutral
      (StackWithin.call (hc _ 832 (.inl (by decide))) (by decide) _) fun _ _ => by
        stack_neutral
  | .bb299 .., _ => by
    unfold step bb299
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb301 .., _ => by
    unfold step bb301
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb309 .., _ => by
    unfold step bb309
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb318 .., _ => by
    unfold step bb318
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb321 .., _ => by
    unfold step bb321
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb322 .., _ => by
    unfold step bb322
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb324 .., _ => by
    unfold step bb324
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb327 .., _ => by
    unfold step bb327
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb334 .., _ => by
    unfold step bb334
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb336 .., _ => by
    unfold step bb336
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb339 .., _ => by
    unfold step bb339
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb340 .., _ => by
    unfold step bb340
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb343 .., _ => by
    unfold step bb343
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb348 .., _ => by
    unfold step bb348
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb350 .., _ => by
    unfold step bb350
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb363 .., _ => by
    unfold step bb363
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb365 .., _ => by
    unfold step bb365
    apply StackNeutral.within 832
    stack_neutral_calls hc
  | .bb366 .., _ => by
    unfold step bb366
    apply StackNeutral.within 832
    stack_neutral_calls hc

/-- The entry block allocates two local arrays. -/
theorem bb_grows (E : Env) (arg arg20 arg21 : Ptr) (arg22 arg23 : Bits 32) :
    StackGrows E 2080 0 (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg20 arg21 arg22 arg23) := by
  have h : StackGrows E (Mem.reserve 1028 + (Mem.reserve 1024 + 0)) 0
      (fun s => ∀ l', s = .jump l' → AfterEntry l')
      (bb E arg arg20 arg21 arg22 arg23) := by
    unfold bb
    refine StackGrows.alloca_bind fun i => StackGrows.alloca_bind fun i24 => ?_
    refine StackNeutral.grows ?_
    stack_neutral
  exact h

/-- The body uses 2080 bytes for its arrays and up to 832 more in a call. -/
theorem run_grows (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("fallbackQSort3", 832),
                      ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg arg20 arg21 : Ptr) (arg22 arg23 : Bits 32) :
    StackGrows E 2080 832 (fun _ => True)
      (Step.run (step E) fuel (.bb arg arg20 arg21 arg22 arg23)) := by
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg20 arg21 arg22 arg23) fun s hs => ?_
    cases s with
    | jump l' => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l' (hs l' rfl)
    | ret r => exact (StackNeutral.pure trivial).within 832

/-- The frame releases both local arrays on return. -/
theorem lifted_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("fallbackQSort3", 832),
                      ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (arg arg20 arg21 : Ptr) (arg22 arg23 : Bits 32) :
    StackWithin E 2912 (fun _ => True) (lifted E fuel arg arg20 arg21 arg22 arg23) :=
  StackGrows.of_frame (run_grows E hc fuel arg arg20 arg21 arg22 arg23)

/-- The entry wrapper has the same bound on every argument list. -/
theorem entry_within (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("fallbackQSort3", 832),
                      ("BZ2_bz__AssertH__fail", 0)])
    (fuel : Nat) (args : List Val) :
    StackWithin E 2912 (fun _ => True) (entry E fuel args) := by
  unfold entry
  split
  · refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x0 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x1 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsPtr_neutral _) fun x2 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x3 _ => ?_
    refine StackNeutral.bind_within (StackNeutral.valAsInt_neutral _ _) fun x4 _ => ?_
    exact StackWithin.bind_neutral (lifted_within E hc fuel x0 x1 x2 x3 x4) fun _ _ =>
      StackNeutral.pure trivial
  · exact (StackNeutral.ub _).within _

/-- With 2912 bytes of stack room, no run ends in `Stop.stack`, and any return restores
exactly the live stack objects and their total use. -/
theorem fallbackSort_stack (E : Env)
    (hc : E.CallsFit [("fprintf", 0), ("fallbackQSort3", 832),
                      ("BZ2_bz__AssertH__fail", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 2912) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' :=
  StackWithin.bound (entry_within E hc fuel args) hs

end Bzip2.Bridge.Fn.fallbackSort
