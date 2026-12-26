import fn.bsFinishWrite.Spec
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

/-- With exactly zero bytes of stack, the run leaves `after`, the memory the theorems give. -/
theorem run_mem (fuel : Nat) :
    (entry noStack (fuel + fuelBound) (callArgs 1 0)).run bsW.Example.mem =
      .ok (.void, after bsW.Example.mem 1 0 2 4 bsW.Example.es bsW.Example.zs
        bsW.Example.Z bsW.Example.buff 13) :=
  entry_run noStack hyps room.1 _ (by omega)

/-- The memory after running the lifted code on the call, with no stack and enough fuel. -/
def run : Option Mem :=
  match (lifted noStack fuelBound (.mem 1 0)).run bsW.Example.mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The thirteen live bits `1010110010111` go to `zbits[2]` and `zbits[3]`, the last padded with
-- zeros: `0xAC`, `0xB8`; nothing else in `zbits`'s object changes.
#guard run.map (fun m => m[2]!.bytes) ==
  some #[.val 1, .val 2, .val 3, .val 4, .val 0xAB, .val 0xCD, .val 0xAC, .val 0xB8, .undef]
-- `numZ = 4`, `bsBuff = 0`, `bsLive = 13 - 16 = -3`.
#guard run.map (fun m => (readBytes m[1]!.bytes 116 4, readBytes m[1]!.bytes 640 4,
    readBytes m[1]!.bytes 644 4)) ==
  some (encode 32 (BitVec.ofNat 32 4), encode 32 (0 : BitVec 32), encode 32 (BitVec.ofInt 32 (-3)))
-- That is the memory the theorems give, and its bytes are the Oracle's `finish`.
#guard run == some (after bsW.Example.mem 1 0 2 4 bsW.Example.es bsW.Example.zs
  bsW.Example.Z bsW.Example.buff 13)
#guard (bsW.writer bsW.Example.Z bsW.Example.buff 13).finish.data.toList == [0xAB, 0xCD, 0xAC, 0xB8]

end Bzip2.Bridge.Fn.bsFinishWrite.Example
