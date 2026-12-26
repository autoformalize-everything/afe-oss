import fn.bsFinishWrite.Proof
import fn.bsW.Example

namespace Bzip2.Bridge.Fn.bsFinishWrite.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.bsFinishWrite

/-- A writer with thirteen live bits and room for its final two bytes. -/
theorem hyps : Hyps bsW.Example.mem 1 0 2 4 bsW.Example.es bsW.Example.zs
    bsW.Example.Z bsW.Example.buff 13 := by
  have hw := bsW.Example.hyps
  refine ⟨{ hw with n_pos := ?_, n_le := ?_, v_lt := ?_ }, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide +kernel
  · decide

/-- Exactly zero bytes of stack space remain available. -/
def noStack : Env := { bsW.Example.env with stack := 0 }

theorem room : StackRoom noStack bsW.Example.mem 0 ∧
    Mem.stackUse bsW.Example.mem = noStack.stack := ⟨by decide, rfl⟩

theorem returns : ∃ k, ∀ fuel, ∃ r m',
    (lifted noStack (fuel + k) (.mem 1 0)).run bsW.Example.mem = .ok (r, m') :=
  bsFinishWrite_safe noStack hyps room.1

end Bzip2.Bridge.Fn.bsFinishWrite.Example
