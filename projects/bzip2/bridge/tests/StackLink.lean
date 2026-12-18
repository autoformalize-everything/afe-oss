import Bzip2.Bridge.Lifted.Library
import fn.BZ2_bzlibVersion.Stack
import fn.BZ2_bz__AssertH__fail.Stack
import fn.BZ2_hbMakeCodeLengths.Stack
import fn.BZ2_hbAssignCodes.Stack
import fn.bsW.Stack

/-!
# Composing stack bounds through the linked library

The callees of `sendMTFValues` include `BZ2_hbMakeCodeLengths` (5216 bytes), which can call
the assertion handler, which in turn calls `BZ2_bzlibVersion`. Their stack theorems suffice
at every link depth. Only `fprintf` and `exit` need assumptions on the external environment.
-/

namespace Bzip2.Bridge.StackLink

open Bzip2.Bridge Library

private theorem link_stack (base : Env) (n : Nat) : (link base n).stack = base.stack := by
  cases n <;> rfl

private theorem zero_fits (base : Env) (B : List (String × Nat)) :
    (link base 0).CallsFit B := by
  intro f y _ args m _
  exact ⟨(fun h => by cases h), fun r m' h => by cases h⟩

variable (base : Env) (libc : base.CallsFit [("fprintf", 0), ("exit", 0)])

include libc

/-- The version call runs a leaf. Both external calls go to the base environment. -/
theorem assert_calls (n : Nat) : (link base n).CallsFit
    [("BZ2_bzlibVersion", 0), ("fprintf", 0), ("exit", 0)] := by
  cases n with
  | zero => exact zero_fits _ _
  | succ n =>
    intro f y hy
    simp at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Env.CallFits.of_stack (entry := Fn.BZ2_bzlibVersion.entry) (fuel := n)
        rfl (link_stack base n).symm (Fn.BZ2_bzlibVersion.BZ2_bzlibVersion_stack _)
    · exact libc "fprintf" 0 (by decide)
    · exact libc "exit" 0 (by decide)

/-- All calls made by the Huffman length builder fit, even on its assertion paths. -/
theorem lengths_calls (n : Nat) :
    (link base n).CallsFit [("BZ2_bz__AssertH__fail", 0)] := by
  cases n with
  | zero => exact zero_fits _ _
  | succ n =>
    intro f y hy
    simp at hy
    obtain ⟨rfl, rfl⟩ := hy
    exact Env.CallFits.of_stack (entry := Fn.BZ2_bz__AssertH__fail.entry) (fuel := n)
      rfl (link_stack base n).symm
      (Fn.BZ2_bz__AssertH__fail.assertHFail_stack _ (assert_calls base libc n))

/-- The precise list of call budgets for `sendMTFValues`, derived from the stack theorems. -/
theorem send_calls (n : Nat) : (link base n).CallsFit
    [("BZ2_hbMakeCodeLengths", 5216), ("BZ2_hbAssignCodes", 0), ("bsW", 0),
     ("BZ2_bz__AssertH__fail", 0), ("fprintf", 0)] := by
  cases n with
  | zero => exact zero_fits _ _
  | succ n =>
    intro f y hy
    simp at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Env.CallFits.of_stack (entry := Fn.BZ2_hbMakeCodeLengths.entry) (fuel := n)
        rfl (link_stack base n).symm
        (Fn.BZ2_hbMakeCodeLengths.BZ2_hbMakeCodeLengths_stack _ (lengths_calls base libc n))
    · exact Env.CallFits.of_stack (entry := Fn.BZ2_hbAssignCodes.entry) (fuel := n)
        rfl (link_stack base n).symm (Fn.BZ2_hbAssignCodes.BZ2_hbAssignCodes_stack _)
    · exact Env.CallFits.of_stack (entry := Fn.bsW.entry) (fuel := n)
        rfl (link_stack base n).symm (Fn.bsW.bsW_stack _)
    · exact lengths_calls base libc (n + 1) _ _ (by decide)
    · exact libc "fprintf" 0 (by decide)

/-! ## Applying the budgets to the two relevant blocks of the caller -/

open Fn.sendMTFValues

/-- The block that calls the length builder fits in the 5216 bytes left above the frame. -/
theorem length_block (n : Nat) (arg i i51 i52 i53 i55 : Ptr)
    (i71 x_346 x_034 x_136 x_7 : Bits 32) :
    StackWithin (link base n) 5216 (fun _ => True)
      (bb2096 (link base n) arg i i51 i52 i53 i55 i71 x_346 x_034 x_136 x_7) := by
  have h := send_calls base libc n "BZ2_hbMakeCodeLengths" 5216 (by decide)
  unfold bb2096
  repeat' first
    | refine StackNeutral.bind_within (StackNeutral.gep_neutral _ _) fun _ _ => ?_
    | refine StackNeutral.bind_within (StackNeutral.index_neutral _) fun _ _ => ?_
  refine StackWithin.bind_neutral (StackWithin.call h le_rfl _) fun _ _ => ?_
  stack_neutral

omit libc in
/-- The entry block allocates 96 bytes. A continuation using at most 5216 bytes then
fits in a total of 5312. This tests composition independently of a proof of the full loop. -/
theorem send_frame (E : Env) (arg : Ptr) (rest : Step Label Unit → M Unit)
    (h : ∀ s, StackWithin E 5216 (fun _ => True) (rest s)) :
    StackWithin E 5312 (fun _ => True) (frame (bb E arg >>= rest)) := by
  have grows : StackGrows E
      (Mem.reserve 12 + (Mem.reserve 24 + (Mem.reserve 6 + (Mem.reserve 16 + 0))))
      0 (fun _ => True) (bb E arg) := by
    unfold bb
    refine StackGrows.alloca_bind fun _ => StackGrows.alloca_bind fun _ =>
      StackGrows.alloca_bind fun _ => StackGrows.alloca_bind fun _ => ?_
    apply StackNeutral.grows
    stack_neutral
  exact StackGrows.of_frame (grows.bind_within fun s _ => h s)

end Bzip2.Bridge.StackLink
