import fn.BZ2_bzBuffToBuffCompress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The 5408-byte stack bound of `BZ2_bzBuffToBuffCompress`

The layout reserves 96 bytes for the local 80-byte `bz_stream` (bzlib.c:1259).
The callees run while it is live. Init and End need no stack, and the
compressor needs at most 5312 bytes.

The entry block allocates the stream (`bb_grows`). The other six blocks
stay within 5312 bytes and cannot jump to the entry block (`step_within`).
The frame returns the 96 bytes on exit (`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffCompress

open Bzip2.Bridge

/-- The call bounds used in `BZ2_bzBuffToBuffCompress_stack`. -/
abbrev Calls : List (String × Nat) :=
  [("BZ2_bzCompressInit", 0), ("BZ2_bzCompress", 5312), ("BZ2_bzCompressEnd", 0)]

/-- The labels a run is at after the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- Each block returns or jumps to a label other than the entry point. -/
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
