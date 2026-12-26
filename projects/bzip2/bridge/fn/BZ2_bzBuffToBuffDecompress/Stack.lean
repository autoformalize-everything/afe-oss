import fn.BZ2_bzBuffToBuffDecompress.Lifted
import Bzip2.Bridge.Proofs.Stack

/-!
# The stack bound of `BZ2_bzBuffToBuffDecompress`: 112 bytes

The `bz_stream` (`bzlib.c:1310`) is its one stack object: 80 bytes, for which the layout reserves
96. The callees run while it is live: `BZ2_bzDecompressInit` and `BZ2_bzDecompressEnd` take no
stack, `BZ2_bzDecompress` at most 16 bytes.

The entry block is the `alloca` (`bb_grows`), the other ten stay within 16 bytes and none jumps
back to it (`step_within`), and `frame` gives the 96 bytes back (`StackGrows.of_frame`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress

open Bzip2.Bridge

/-- The calls, with their bounds: the literal list of `BZ2_bzBuffToBuffDecompress_stack`. -/
abbrev Calls : List (String × Nat) :=
  [("BZ2_bzDecompressInit", 0), ("BZ2_bzDecompress", 16), ("BZ2_bzDecompressEnd", 0)]

/-- The labels a run is at after the entry block. -/
def AfterEntry : Label → Prop
  | .bb .. => False
  | _ => True

/-- What a block leaves: a jump to a block that is not the entry block, or a return. -/
abbrev StackNext (s : Step Label (Bits 32)) : Prop := ∀ l', s = .jump l' → AfterEntry l'

/-- The block that calls `BZ2_bzDecompress` (`bzlib.c:1325-1332`). -/
theorem bb27_within (E : Env) (hc : E.CallsFit Calls) (arg arg1 arg2 : Ptr) (arg3 : Bits 32)
    (i : Ptr) : StackWithin E 16 StackNext (bb27 E arg arg1 arg2 arg3 i) := by
  unfold bb27
  iterate 9 refine StackWithin.bind ((by stack_neutral :
    StackNeutral E (fun _ => True) _).within 16) fun _ _ => ?_
  refine StackWithin.bind (P := fun _ => True) (StackWithin.bind (P := fun _ => True)
    (StackWithin.call (hc _ 16 (by simp)) (by decide) _) fun _ _ =>
      (by stack_neutral : StackNeutral E (fun _ => True) (Val.asInt 32 _)).within 16) fun _ _ => ?_
  exact (by stack_neutral : StackNeutral E StackNext _).within 16

/-- Every block but the entry block stays within `BZ2_bzDecompress`'s 16 bytes. -/
theorem step_within (E : Env) (hc : E.CallsFit Calls) :
    ∀ l, AfterEntry l → StackWithin E 16 StackNext (step E l)
  | .bb .., h => h.elim
  | .bb11 .., _ => StackNeutral.within 16 (by unfold step bb11; stack_neutral)
  | .bb15 .., _ => StackNeutral.within 16 (by unfold step bb15; stack_neutral)
  | .bb20 .., _ => StackNeutral.within 16 (by unfold step bb20; stack_neutral_calls hc)
  | .bb27 .., _ => bb27_within E hc _ _ _ _ _
  | .bb39 .., _ => StackNeutral.within 16 (by unfold step bb39; stack_neutral_calls hc)
  | .bb45 .., _ => StackNeutral.within 16 (by unfold step bb45; stack_neutral)
  | .bb49 .., _ => StackNeutral.within 16 (by unfold step bb49; stack_neutral_calls hc)
  | .bb51 .., _ => StackNeutral.within 16 (by unfold step bb51; stack_neutral_calls hc)
  | .bb53 .., _ => StackNeutral.within 16 (by unfold step bb53; stack_neutral_calls hc)
  | .bb55 .., _ => StackNeutral.within 16 (by unfold step bb55; stack_neutral)

/-- The entry block grows the stack by the stream's 96 bytes. -/
theorem bb_grows (E : Env) (arg arg1 arg2 : Ptr) (arg3 arg4 arg5 : Bits 32) :
    StackGrows E 96 0 StackNext (bb E arg arg1 arg2 arg3 arg4 arg5) := by
  unfold bb
  refine StackGrows.alloca_bind (n := 80) (d := 0) fun i => ?_
  exact StackNeutral.grows (by stack_neutral)

/-- The body, from the entry block. -/
theorem lifted_within (E : Env) (hc : E.CallsFit Calls) (fuel : Nat) (arg arg1 arg2 : Ptr)
    (arg3 arg4 arg5 : Bits 32) :
    StackWithin E 112 (fun _ => True) (lifted E fuel arg arg1 arg2 arg3 arg4 arg5) := by
  unfold lifted
  refine StackGrows.of_frame (d := 96) (extra := 16) ?_
  cases fuel with
  | zero => exact StackGrows.throw_fuel
  | succ n =>
    unfold Step.run
    refine StackGrows.bind_within (bb_grows E arg arg1 arg2 arg3 arg4 arg5) fun s hs => ?_
    cases s with
    | jump l => exact StackWithin.stepRun (step E) AfterEntry (step_within E hc) n l (hs l rfl)
    | ret r => exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 16

/-- **On every input and with any fuel**, 112 bytes of stack room are enough, and the live stack
objects are the caller's again on return. -/
theorem BZ2_bzBuffToBuffDecompress_stack (E : Env) (hc : E.CallsFit
    [("BZ2_bzDecompressInit", 0), ("BZ2_bzDecompress", 16), ("BZ2_bzDecompressEnd", 0)])
    (m : Mem) (args : List Val) (fuel : Nat) (hs : StackRoom E m 112) :
    (entry E fuel args).run m ≠ .error .stack ∧
      ∀ r m', (entry E fuel args).run m = .ok (r, m') →
        Mem.stackUse m' = Mem.stackUse m ∧ Mem.Same m m' := by
  apply StackWithin.bound (E := E) (d := 112) (m := m) (hm := hs)
  unfold entry
  split
  · iterate 6 refine StackWithin.bind ((by stack_neutral :
      StackNeutral E (fun _ => True) _).within 112) fun _ _ => ?_
    refine StackWithin.bind (lifted_within E hc fuel _ _ _ _ _ _) fun _ _ => ?_
    exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 112
  · exact (by stack_neutral : StackNeutral E (fun _ => True) _).within 112

end Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress
