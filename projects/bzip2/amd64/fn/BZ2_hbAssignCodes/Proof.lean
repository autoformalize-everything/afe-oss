import Bzip2Amd64.Instructions
import fn.BZ2_hbAssignCodes.Code

/-!
# The empty-range branch of `BZ2_hbAssignCodes`

This is the three-instruction path when the signed minimum length exceeds the
maximum length. The ordinary valid-range path enters the loops and is not yet
covered by this theorem.
-/

namespace Bzip2Amd64.Fn.BZ2_hbAssignCodes
open X86 X86.User X86.Insn Execution Instructions

/-- The entry comparison takes the direct return branch. -/
private def EmptyRange (e : Entry) : Prop :=
  Cond.greater.holds (compareFlags
    ((e.regs.gpr.get .rdx).slice 0 32)
    ((e.regs.gpr.get .rcx).slice 0 32) e.regs.flags) = true

/-- A checked path through the initial compare, conditional jump, and RET.
It establishes the call frame and callee-saved register obligations on this path. -/
theorem earlyReturn : CallOk lines 0 EmptyRange
    ⟨fun _ _ => False, fun _ _ _ => True⟩ := by
  intro c a m target call e guard
  let post : Post := ⟨fun _ _ => False, fun _ _ _ => True⟩
  have frame : Frame e 0 post m := by
    intro kind la pa found _ _
    rfl
  refine ⟨3, ?_⟩
  refine Path.step ok 0 (by decide) (by decide) call frame
    (by change a.rip = BitVec.ofNat 64 a.rip.toNat; simp) ?_
  intro s saved d plain restarts space foot
  refine cmp32 ?_
  refine Path.step ok 1 (by decide) (by decide) call frame rfl ?_
  intro s saved d plain restarts space foot
  refine .jcc ?_ (fun taken => ?_) (fun skipped => ?_)
  · have low := call.loaded.low _ (List.getElem_mem (l := lines) (n := 44) (by decide))
    change a.rip.toNat + 135 + 1 ≤ 2 ^ 47 at low
    change (BitVec.ofNat 64 (a.rip.toNat + 8) + 127#64).toNat < 2 ^ 47
    have eq : BitVec.ofNat 64 (a.rip.toNat + 8) + 127#64 =
        BitVec.ofNat 64 (a.rip.toNat + 135) := by
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat]
      rw [BitVec.add_assoc]
      congr 1
    rw [eq]
    simp only [BitVec.toNat_ofNat]
    omega
  · refine Path.step ok 44 (by decide) (by decide) call frame ?_ ?_
    · change BitVec.ofNat 64 (a.rip.toNat + 8) + 127#64 =
        BitVec.ofNat 64 (a.rip.toNat + 135)
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat]
      rw [BitVec.add_assoc]
      congr 1
    · intro s saved d plain restarts space foot
      refine ret plain restarts ?_ call.low ?_ call.target ?_
      · change (a.gpr.get .rsp).toNat % 8 = 0
        have h := call.aligned
        omega
      · rw [space, foot]
        exact ⟨call.slot.byte⟩
      · refine ⟨frame, ⟨rfl, rfl, ?_, rfl, trivial⟩⟩
        intro g member
        simp only [List.mem_cons, List.not_mem_nil] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | h <;>
          first | rfl | contradiction
  · rw [show Cond.greater.holds (compareFlags
        ((a.gpr.get .rdx).slice 0 32)
        ((a.gpr.get .rcx).slice 0 32) a.flags) = true from guard] at skipped
    contradiction

end Bzip2Amd64.Fn.BZ2_hbAssignCodes
