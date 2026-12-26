import fn.init_RL.Spec
import fn.init_RL.Stack

/-!
# A call of `init_RL`, run

The `EState`'s first 100 bytes (up to the end of `state_in_len`) are at byte 8 of object 1,
after eight other bytes; four bytes follow them. Every byte of the `EState` is `undef`, as in a
block `BZALLOC` has just returned (`BZ2_bzCompressInit`, `bzlib.c:168`, calls `init_RL` at
`bzlib.c:208` before anything is stored in `state_in_ch` or `state_in_len`). `hyps` shows that
`Hyps` holds, so the theorems are not vacuous, and the `#guard`s run the lifted code:
`state_in_ch` holds 256 and `state_in_len` 0, little-endian, and every other byte is as it was.

The stack bound of `init_RL_stack` is 0 bytes, and the run returns with no stack at all
(`noStack`): the bound is tight. With no fuel the run stops with `Stop.fuel`, so the fuel
`fuelBound = 1` is the least. The precondition `so % 8 = 0` is needed: from byte 12 (a multiple of
4 but not of 8) the store to `state_in_len` (`align 8`) is undefined behaviour.
-/

namespace Bzip2.Bridge.Fn.init_RL.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.init_RL

/-- Object 1: eight bytes, the `EState`'s first 100 bytes (`undef`), four bytes. -/
def obj : Obj where
  bytes := Array.replicate 8 (.val 9) ++ Array.replicate 100 .undef ++ Array.replicate 4 (.val 9)
  kind := .heap

/-- The memory: another object, then `obj`. -/
def mem : Mem := #[{ bytes := #[.val 5], kind := .global }, obj]

/-- The call meets the preconditions. -/
theorem hyps : Hyps mem 1 8 obj where
  obj := rfl
  live := rfl
  writable := rfl
  align := by decide
  size := by simp [obj]

/-- An `Env` to run with (the function calls nothing), with no stack at all. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `init_RL_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (init_RL_stack noStack mem args fuel room.1).1

/-- What `entry_run` says of this call, with no room to spare. -/
theorem returns : (entry noStack 1 (callArgs 1 8)).run mem = .ok (.void, after mem 1 8 obj) :=
  entry_run noStack room.1 hyps 1 (by decide)

/-- The memory after running the lifted code on the call, with `fuelBound` fuel. -/
def run1 : Option Mem :=
  match (lifted noStack fuelBound (.mem 1 (8 : Nat))).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

/-- The bytes of object 1 after the run. -/
def bytes1 : Array Byte := match run1 with
  | some m' => m'[1]!.bytes
  | none => #[]

-- The run returns, and its memory is `after`.
#guard run1.isSome
#guard decide (run1 = some (after mem 1 8 obj))
-- Object 0 is as it was; object 1 keeps its size, kind, liveness and writability.
#guard decide ((run1.map (·.size)) = some 2)
#guard decide ((run1.map (·[0]!.bytes)) = some #[.val 5])
#guard bytes1.size = 112
-- `state_in_ch` (bytes 8 + 92 to 8 + 95): 256 = 0x00000100, little-endian.
#guard decide ((bytes1.extract 100 104).toList = [.val 0, .val 1, .val 0, .val 0])
-- `state_in_len` (bytes 8 + 96 to 8 + 99): 0.
#guard decide ((bytes1.extract 104 108).toList = [.val 0, .val 0, .val 0, .val 0])
-- Every other byte is as it was: the first 8, the `EState`'s first 92 still `undef`, the last 4.
#guard decide ((bytes1.extract 0 100) = (obj.bytes.extract 0 100))
#guard decide ((bytes1.extract 108 112) = (obj.bytes.extract 108 112))

/-- With no fuel the run stops with `Stop.fuel`: `k = 1` in `init_RL_safe` is the least. -/
theorem no_fuel : (lifted noStack 0 (.mem 1 (8 : Nat))).run mem = .error .fuel := rfl

/-- The alignment precondition is needed: the `EState` at byte 12 of a large enough object, a
multiple of 4 but not of 8, makes the `align 8` store to `state_in_len` undefined behaviour. -/
def misaligned : Bool :=
  match (lifted noStack 1 (.mem 1 (12 : Nat))).run mem with
  | .error (.ub _) => true
  | _ => false

#guard misaligned

end Bzip2.Bridge.Fn.init_RL.Example
