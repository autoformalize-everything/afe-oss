import fn.add_pair_to_block.Spec
import fn.add_pair_to_block.CrcTable
import fn.add_pair_to_block.Stack

/-!
# A pending run of three bytes, and the stack bound of 0 bytes

`add_pair_to_block (s)` on an `EState` whose pending run is three bytes `'A'` (`state_in_ch = 65`,
`state_in_len = 3`), with an empty block of 16 bytes and the library's own `BZ2_crc32Table` (the
globals of `Globals.all`, `globalMem`, laid out as the linked library lays them out). The `#guard`s
run the lifted code on it: it appends the three bytes to the block, sets `nblock` to 3, marks
`inUse[65]` and updates the CRC, which is `after`, the memory the theorem
`add_pair_to_block_refines` leaves for the Oracle's state `S`, and changes nothing else.

The last section is the stack: the bound of `add_pair_to_block_stack` is 0 bytes (the function
allocates no stack object), and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.add_pair_to_block
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-- The Oracle's state: a run of three `'A'`s pending, an empty block. -/
def S : State := { ch := some 65, len := 3 }

/-- Nothing outside the library's globals. -/
def ext : String → Ptr := fun _ => .null

/-- The library's globals, `BZ2_crc32Table` among them (object 10). -/
def base : Mem := globalMem Globals.all ext

/-- The `EState` is the object after the globals, its block the one after. -/
def sb : Nat := base.size

/-- The block's object. -/
def bk : Nat := base.size + 1

/-- The `EState`'s bytes up to `blockCRC`: all 0 but `block` (offset 64), `state_in_ch` (92),
`state_in_len` (96) and `blockCRC` (648, the CRC's initial value). -/
def estBytes : Array Byte :=
  let z : Array Byte := Array.replicate 652 (.val 0)
  let z := writeBytes z 64 (encodePtr (.mem bk 0))
  let z := writeBytes z 92 (encode 32 (BitVec.ofNat 32 65))
  let z := writeBytes z 96 (encode 32 (BitVec.ofNat 32 3))
  writeBytes z 648 (encode 32 Crc.init.toBitVec)

/-- The `EState`. -/
def os : Obj := { bytes := estBytes, kind := .heap }

/-- The block: 16 bytes. -/
def ob : Obj := { bytes := Array.replicate 16 (.val 0), kind := .heap }

/-- The memory: the globals, the `EState`, the block. -/
def mem : Mem := (base.push os).push ob

/-- The environment of the linked library: the globals are where `globalAddr` puts them. -/
def env : Env where
  glob := globalAddr Globals.all ext
  call _ _ := ub "no call"
  arb _ := 0

/-- The memory after running the lifted code on the call, with enough fuel. -/
def after? (E : Env) : Option Mem :=
  match (lifted E 1000 (.mem sb 0)).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The table is object 10, and the `EState` and the block follow the globals.
#guard env.glob "BZ2_crc32Table" == .mem 10 0 && sb == base.size && bk == sb + 1
-- The run leaves what the theorem says: `nblock = 3`, `inUse[65]`, the CRC of `AAA`, the block
-- `AAA` followed by what it held, and every other object as it was.
#guard after? env == some (after mem sb 0 bk 0 os ob S)
#guard (after? env).map (fun m => (m[bk]!).bytes.toList.take 5) ==
  some [.val 65, .val 65, .val 65, .val 0, .val 0]
#guard (after? env).map (fun m => readBytes (m[sb]!).bytes 108 4) == some (encode 32 3)
#guard (after? env).map (fun m => (m[sb]!).bytes[128 + 65]!) == some (.val 1)

/-! ## The stack bound is tight

`add_pair_to_block_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the
bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is
`env` with no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom noStack mem
0` holds with equality, and the run above still returns, with the same memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `add_pair_to_block_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (add_pair_to_block_stack noStack mem args fuel room.1).1

-- The run returns with no room to spare, leaving the same memory.
#guard (after? noStack).isSome && after? noStack == after? env

end Bzip2.Bridge.Fn.add_pair_to_block.Example
