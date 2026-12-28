import fn.BZ2_bzBuffToBuffCompress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The stack bound of `BZ2_bzBuffToBuffCompress`: 5408 bytes

The `bz_stream` (`bzlib.c:1259`) is its one stack object: 80 bytes, for which the layout reserves
96. The callees run while it is live: `BZ2_bzCompressInit` and `BZ2_bzCompressEnd` take no
stack, `BZ2_bzCompress` at most 5312 bytes.

The entry block is the `alloca` (`bb_grows`), the other six stay within 5312 bytes and none jumps
back to it (`step_within`), and `frame` gives the 96 bytes back (`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge

/-- The calls, with their bounds: the literal list of `BZ2_bzBuffToBuffCompress_stack`. -/
abbrev Calls : List (String × Nat) :=
  [("BZ2_bzCompressInit", 0), ("BZ2_bzCompress", 5312), ("BZ2_bzCompressEnd", 0)]

/-- The labels a run is at after the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- What a block leaves: a jump to a block that is not the entry block, or a return. -/
abbrev StackNext (s : Step Label (Bits 32)) : Prop := ∀ l', s = .jump l' → AfterEntry l'

/-- The block that calls `BZ2_bzCompress` (`bzlib.c:1277-1284`). -/
theorem bb36_within (E : Env) (hc : E.CallsFit Calls) (arg arg1 arg2 : Ptr) (arg3 : Bits 32)
    (i : Ptr) : StackWithin E 5312 StackNext (bb36 E arg arg1 arg2 arg3 i) := by
  unfold bb36
  iterate 9 refine StackWithin.bind ((by stack_neutral :
    StackNeutral E (fun _ => True) _).within 5312) fun _ _ => ?_
  refine StackWithin.bind (P := fun _ => True) (StackWithin.bind (P := fun _ => True)
    (StackWithin.call (hc _ 5312 (by simp)) (by decide) _) fun _ _ =>
      (by stack_neutral : StackNeutral E (fun _ => True) (Val.asInt 32 _)).within 5312)
      fun _ _ => ?_
  exact (by stack_neutral : StackNeutral E StackNext _).within 5312

/-- Every block but the entry block stays within `BZ2_bzCompress`'s 5312 bytes. -/
theorem step_within (E : Env) (hc : E.CallsFit Calls) :
    ∀ l, AfterEntry l → StackWithin E 5312 StackNext (step E l)
  | .bb .., h => h.elim
  | .bb26 .., _ => StackNeutral.within 5312 (by unfold step bb26; stack_neutral_calls hc)
  | .bb36 .., _ => bb36_within E hc _ _ _ _ _
  | .bb48 .., _ => StackNeutral.within 5312 (by unfold step bb48; stack_neutral_calls hc)
  | .bb54 .., _ => StackNeutral.within 5312 (by unfold step bb54; stack_neutral_calls hc)
  | .bb56 .., _ => StackNeutral.within 5312 (by unfold step bb56; stack_neutral_calls hc)
  | .bb58 .., _ => StackNeutral.within 5312 (by unfold step bb58; stack_neutral)

/-- The entry block grows the stack by the stream's 96 bytes. -/
theorem bb_grows (E : Env) (arg arg1 arg2 : Ptr) (arg3 arg4 arg5 arg6 : Bits 32) :
    StackGrows E 96 0 StackNext (bb E arg arg1 arg2 arg3 arg4 arg5 arg6) := by
  unfold bb
  refine StackGrows.alloca_bind (n := 80) (d := 0) fun i => ?_
  exact StackNeutral.grows (by stack_neutral)

/-- The body, from the entry block. -/
theorem lifted_within (E : Env) (hc : E.CallsFit Calls) (fuel : Nat) (arg arg1 arg2 : Ptr)
    (arg3 arg4 arg5 arg6 : Bits 32) :
    StackWithin E 5408 (fun _ => True) (lifted E fuel arg arg1 arg2 arg3 arg4 arg5 arg6) := by
  unfold lifted
  refine StackGrows.of_frame (d := 96) (extra := 5312) ?_
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg1 arg2 arg3 arg4 arg5 arg6) fun s hs => ?_
    cases s with
    | jump l => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l (hs l rfl)
    | ret r => exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5312

/-- **On every input and with any fuel**, 5408 bytes of stack room are enough, and the live stack
objects are the caller's again on return. -/
theorem BZ2_bzBuffToBuffCompress_stack (E : Env) (hc : E.CallsFit
    [("BZ2_bzCompressInit", 0), ("BZ2_bzCompress", 5312), ("BZ2_bzCompressEnd", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 5408) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 5408) (m := m) (hm := hs)
  unfold entry
  split
  · iterate 7 refine StackWithin.bind ((by stack_neutral :
      StackNeutral E (fun _ => True) _).within 5408) fun _ _ => ?_
    refine StackWithin.bind (lifted_within E hc fuel _ _ _ _ _ _ _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5408
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 5408

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress
