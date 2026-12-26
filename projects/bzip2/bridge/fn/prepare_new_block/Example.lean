import fn.prepare_new_block.Spec
import fn.prepare_new_block.Stack

/-!
# A new block after block 3, and the stack bound of 0 bytes

`prepare_new_block (s)` on an `EState` in the middle of a stream: `blockNo = 3`, a block of 7
bytes, 5 bytes of `zbits`, 2 of them copied out, some `inUse` flags set and a running CRC. The
`#guard`s run the lifted code on it: it clears the block, `numZ`, `state_out_pos` and the flags,
resets the CRC to `0xffffffff` and sets `blockNo` to 4, which is `after`, the memory the theorem
`prepare_new_block_refines` leaves for the Oracle's state `S`, and changes nothing else.

With `blockNo = 2^31 - 1`, which `Hyps` excludes (`blockNo_lt`), the increment overflows and the
run stops with undefined behaviour (`add nsw overflow`): the precondition is needed.

The last section is the stack: the bound of `prepare_new_block_stack` is 0 bytes (the function
allocates no stack object), and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.prepare_new_block.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.prepare_new_block
open Bzip2.Oracle Bzip2.Oracle.Stream.Compress

/-- The Oracle's state: block 3, being copied out (`outputting`), with a pending run of `'A'`. -/
def S : State where
  level := 9
  workFactor := 30
  outputting := true
  blockNo := 3
  rl := { block := ⟨#[1, 2, 3, 4, 5, 6, 7]⟩, crc := 0x12345678,
          inUse := ((Array.replicate 256 false).set! 1 true).set! 65 true,
          ch := some 65, len := 2 }
  zbits := ⟨#[9, 9, 9, 9, 9]⟩
  stateOutPos := 2

/-- The `EState`'s bytes up to `blockNo`: all 0 but `state_in_ch` (offset 92), `state_in_len`
(96), `nblock` (108), `numZ` (116), `state_out_pos` (120), `inUse[1]` and `inUse[65]` (128 + i),
`blockCRC` (648) and `blockNo` (660), holding `S`'s. -/
def estBytes (blockNo : Nat) : Array Byte :=
  let z : Array Byte := Array.replicate 664 (.val 0)
  let z := writeBytes z 92 (encode 32 (BitVec.ofNat 32 65))
  let z := writeBytes z 96 (encode 32 (BitVec.ofNat 32 2))
  let z := writeBytes z 108 (encode 32 (BitVec.ofNat 32 7))
  let z := writeBytes z 116 (encode 32 (BitVec.ofNat 32 5))
  let z := writeBytes z 120 (encode 32 (BitVec.ofNat 32 2))
  let z := writeBytes z (128 + 1) [.val 1]
  let z := writeBytes z (128 + 65) [.val 1]
  let z := writeBytes z 648 (encode 32 0x12345678)
  writeBytes z 660 (encode 32 (BitVec.ofNat 32 blockNo))

/-- The `EState`, with `blockNo` holding `n`. -/
def os (n : Nat) : Obj := { bytes := estBytes n, kind := .heap }

/-- The memory: one object before the `EState`, then the `EState`. -/
def mem (n : Nat) : Mem := #[{ bytes := Array.replicate 8 (.val 7), kind := .heap }, os n]

/-- An environment: no call, no global. -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The run of the lifted code on the call, with enough fuel. -/
def run (E : Env) (n : Nat) : Except Stop (Unit × Mem) :=
  (lifted E fuelBound (.mem 1 0)).run (mem n)

/-- The memory after the run, if it returns. -/
def after? (E : Env) (n : Nat) : Option Mem :=
  match run E n with
  | .ok ((), m') => some m'
  | .error _ => none

-- The run leaves what the theorem says, for the Oracle's `S`, and the other object as it was.
#guard after? env 3 == some (after (mem 3) 1 0 (os 3) S.prepareNewBlock)
#guard (after? env 3).map (fun m => m[0]!.bytes) == some (Array.replicate 8 (.val 7))
-- `nblock`, `numZ`, `state_out_pos` are 0, `blockCRC` is `0xffffffff`, `blockNo` is 4, ...
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 108 4) == some (encode 32 0)
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 116 8) ==
  some (encode 32 0 ++ encode 32 0)
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 648 4) ==
  some (encode 32 0xffffffff)
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 660 4) == some (encode 32 4)
-- ... every flag is cleared, and the pending run (`state_in_ch`, `state_in_len`) stays.
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 128 256) ==
  some (List.replicate 256 (.val 0))
#guard (after? env 3).map (fun m => readBytes (m[1]!).bytes 92 8) ==
  some (encode 32 65 ++ encode 32 2)
-- The Oracle's side: the same values.
#guard S.prepareNewBlock.rl.block.size == 0 && S.prepareNewBlock.zbits.size == 0 &&
  S.prepareNewBlock.stateOutPos == 0 && S.prepareNewBlock.rl.crc == 0xffffffff &&
  S.prepareNewBlock.blockNo == 4 && S.prepareNewBlock.rl.ch == some 65 &&
  S.prepareNewBlock.rl.len == 2 && S.prepareNewBlock.rl.inUse.all (· == false)

/-! ## `blockNo_lt` is needed

With `blockNo = 2^31 - 1`, `s->blockNo++` overflows an `Int32`: undefined behaviour. -/

#guard run env (2 ^ 31 - 1) == .error (.ub "add nsw overflow")

/-! ## The stack bound is tight

`prepare_new_block_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the
bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is
`env` with no stack at all (`E.stack = 0`) and `mem 3` has no stack object, so
`StackRoom noStack (mem 3) 0` holds with equality, and the run above still returns, with the same
memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse (mem 3) + 0 = noStack.stack`. -/
theorem room : StackRoom noStack (mem 3) 0 ∧ Mem.stackUse (mem 3) = noStack.stack :=
  ⟨by decide, rfl⟩

/-- What `prepare_new_block_stack` says of any run from `mem 3` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run (mem 3) ≠ .error .stack :=
  (prepare_new_block_stack noStack (mem 3) args fuel room.1).1

-- The run returns with no room to spare, leaving the same memory.
#guard (after? noStack 3).isSome && after? noStack 3 == after? env 3

end Bzip2.Bridge.Fn.prepare_new_block.Example
