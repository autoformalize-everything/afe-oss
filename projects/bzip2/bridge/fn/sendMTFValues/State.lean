import fn.sendMTFValues.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
Control-flow landmarks for `sendMTFValues` (`compress.c:239-598`). The first
section fills and chooses the tables (`compress.c:267-452`); the next converts
selectors and assigns codes (`compress.c:455-492`); the last writes the map,
selectors, tables and block data (`compress.c:494-598`).

The boundary after four iterations is `bb2110` (the first assertion at
`compress.c:455`). The boundary after code assignment is `bb2218` with its
first phi value zero (the map construction at `compress.c:497`). The return is
`bb3027` (`compress.c:598`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- The function's entry, before its four stack allocations. -/
def entryCut (arg : Ptr) : Label := .bb arg

/-- The cut after the four rounds, before the assertions at `compress.c:455-458`.
The remaining arguments are the live SSA values of `Label.bb2110`. -/
def chosenCut (arg i52 i53 i55 : Ptr) (alpha groups selectors : Bits 32) : Label :=
  .bb2110 arg i52 i53 i55 alpha groups selectors

/-- The first map-building block after code assignment (`compress.c:497`). -/
def codedCut (arg i53 i55 : Ptr) (alpha groups selectors : Bits 32) : Label :=
  .bb2218 (Bits.ofBitVec (0 : BitVec 32)) arg i53 i55 alpha groups selectors

/-- The final return block (`compress.c:598`). -/
def returnCut : Label := .bb3027

/-- At the start of the initial `len` fill (`compress.c:267-269`), the first
outer-loop test enters the inner loop without changing memory. -/
theorem fill_first_outer (E : Env) (m : Mem) (arg i i51 i52 i53 i55 : Ptr)
    (alpha : Bits 32) (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb72 (Bits.ofBitVec (0 : BitVec 32)) arg i i51 i52 i53 i55 alpha)).run m =
    (Step.run (step E) fuel
      (.bb75 (Bits.ofBitVec (0 : BitVec 32)) arg i i51 i52 i53 i55 alpha
        (Bits.ofBitVec (0 : BitVec 32)))).run m := by
  apply run_step_jump
  rfl

/-- With at least one symbol, the first inner-loop test enters the store block
(`compress.c:268-269`), without changing memory. -/
theorem fill_first_inner (E : Env) (m : Mem) (arg i i51 i52 i53 i55 : Ptr)
    (alpha : BitVec 32) (h : BitVec.slt (0 : BitVec 32) alpha = true) (fuel : Nat) :
    (Step.run (step E) (fuel + 1)
      (.bb75 (Bits.ofBitVec (0 : BitVec 32)) arg i i51 i52 i53 i55
        (Bits.ofBitVec alpha) (Bits.ofBitVec (0 : BitVec 32)))).run m =
    (Step.run (step E) fuel
      (.bb77 arg i i51 i52 i53 i55 (Bits.ofBitVec alpha)
        (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)))).run m := by
  apply run_step_jump
  have hb : BitVec.ofBool ((0 : BitVec 32).slt alpha) = (1 : BitVec 1) := by
    rw [h]
    rfl
  have hc : BitVec.ofBool ((BitVec.ofNat 32 0).slt alpha) = (1 : BitVec 1) := by
    exact hb
  simp [step, bb75, Bits.slt_ofBitVec, Bits.branch, Bits.ofBool, hc]
  rfl

/-- The final lifted block returns in one block step and leaves memory intact. -/
theorem return_block (E : Env) (m : Mem) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) returnCut).run m = .ok ((), m) := by
  rfl

#print axioms fill_first_outer
#print axioms fill_first_inner
#print axioms return_block

end Bzip2.Bridge.Fn.sendMTFValues
