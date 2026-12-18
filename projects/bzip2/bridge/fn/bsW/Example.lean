import fn.bsW.Spec
import fn.bsW.Stack

/-!
# A call laid out as the compressor lays it out

`BZ2_compressBlock` points `s->zbits` into `arr2`, an allocation of its own
(`compress.c:619`, `bzlib.c:178`). Here, in small: object 1 is the `EState` (the struct at byte
0: `zbits` points at byte 4 of object 2, `numZ = 2`, `bsBuff` holds the 13 bits
`1010110010111` at its top and zeros below, `bsLive = 13`); object 2 holds four other bytes, then
`zbits[0..2) = [0xAB, 0xCD]`, then three `undef` bytes. The call is `bsW (s, 7, 0x55)`.

`hyps` shows that `Hyps` holds for this call, so the theorems are not vacuous, and the `#guard`s
run the lifted code on it: it moves the whole byte `0xAC` of `bsBuff` to `zbits[2]` and leaves
`numZ = 3`, `bsLive = 12` and the 12 bits `101111010101` at the top of `bsBuff`: the memory
`after` of `bsW_refines`. The Oracle's writer of that state is `writeBits 7 0x55` of the old
state's: the bytes `[0xAB, 0xCD, 0xAC, 0xBD]` and the 4 pending bits `0101`.
-/

namespace Bzip2.Bridge.Fn.bsW.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.bsW
open Bzip2.Oracle.BitIO

/-- `zbits[0..numZ)`. -/
def Z : List UInt8 := [0xAB, 0xCD]

/-- `bsBuff`: the 13 live bits `1010110010111` at its top, zeros below. -/
def buff : BitVec 32 := BitVec.ofNat 32 (0b1010110010111 * 2 ^ 19)

/-- The `EState`: 648 bytes, the struct at byte 0, with `zbits`, `numZ`, `bsBuff` and `bsLive`
(bytes 80, 116, 640 and 644) holding `.mem 2 4`, 2, `buff` and 13; every other byte 0. -/
def es : Obj where
  bytes := writeBytes (writeBytes (writeBytes (writeBytes (Array.replicate 648 (.val 0)) 80
    (encodePtr (.mem 2 4))) 116 (encode 32 (BitVec.ofNat 32 2))) 640 (encode 32 buff)) 644
    (encode 32 (BitVec.ofNat 32 13))
  kind := .heap

/-- `zbits`'s object: four other bytes, `zbits[0..2) = Z`, then three `undef` bytes. -/
def zs : Obj where
  bytes := #[.val 1, .val 2, .val 3, .val 4, .val 0xAB, .val 0xCD, .undef, .undef, .undef]
  kind := .heap

/-- The memory: another object, the `EState`, `zbits`'s object. -/
def mem : Mem := #[{ bytes := #[.val 5], kind := .global }, es, zs]

/-- The call meets the preconditions (the byte facts checked by the kernel: the `EState` has 648
bytes). -/
theorem hyps : Hyps mem 1 0 2 4 es zs Z buff 13 7 0x55 where
  s_obj := rfl
  s_live := rfl
  s_writable := rfl
  s_align := rfl
  s_size := by decide +kernel
  zbits_ptr := by decide +kernel
  z_obj := rfl
  z_live := rfl
  z_writable := rfl
  z_ne := by decide
  numZ_bytes := by decide +kernel
  z_bytes := by decide +kernel
  z_room := by decide +kernel
  numZ_lt := by decide
  buff_bytes := by decide +kernel
  live_bytes := by decide +kernel
  live_le := by decide
  buff_low := by decide +kernel
  n_pos := by decide
  n_le := by decide
  v_lt := by decide +kernel

/-- What `bsW_refines` gives for this call, in any `Env`: the run returns and leaves `after`. -/
theorem run_mem (E : Env) (hstack : StackRoom E mem 0) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel,
      (lifted E (fuel + k) (.mem 1 0) (BitVec.ofNat 32 7) (0x55 : UInt32).toBitVec).run mem =
        .ok ((), after mem 1 0 2 4 es zs Z buff 13 7 0x55) :=
  run_after E hyps hstack

/-- An `Env` to run with (the function calls nothing). -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The memory after running the lifted code on the call, with enough fuel. -/
def run : Option Mem :=
  match (lifted env fuelBound (.mem 1 0) (BitVec.ofNat 32 7) (0x55 : UInt32).toBitVec).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

/-- A writer's bytes, pending bits and their number. -/
def fields (w : BitWriter) : List UInt8 × UInt64 × Nat := (w.buf.data.toList, w.acc, w.nbits)

-- The run moves `0xAC` to `zbits[2]` and changes nothing else in `zbits`'s object.
#guard run.map (fun m => m[2]!.bytes) ==
  some #[.val 1, .val 2, .val 3, .val 4, .val 0xAB, .val 0xCD, .val 0xAC, .undef, .undef]
-- `numZ = 3`, `bsBuff` holds `101111010101` at its top, `bsLive = 12`.
#guard run.map (fun m => (readBytes m[1]!.bytes 116 4, readBytes m[1]!.bytes 640 4,
    readBytes m[1]!.bytes 644 4)) ==
  some (encode 32 (BitVec.ofNat 32 3), encode 32 (BitVec.ofNat 32 (0b101111010101 * 2 ^ 20)),
    encode 32 (BitVec.ofNat 32 12))
-- That is the memory the theorems give.
#guard run == some (after mem 1 0 2 4 es zs Z buff 13 7 0x55)
-- The Oracle's writers: the old state's, `writeBits 7 0x55` of it, and the new state's.
#guard fields (writer Z buff 13) == ([0xAB, 0xCD, 0xAC], 0b10111, 5)
#guard fields ((writer Z buff 13).writeBits 7 0x55) == ([0xAB, 0xCD, 0xAC, 0xBD], 0b0101, 4)
#guard fields (writer (newZ Z buff 13) (newBuff buff 13 7 0x55) (13 % 8 + 7)) ==
  fields ((writer Z buff 13).writeBits 7 0x55)

/-! ## The stack bound is tight

`bsW_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the bound is 0
bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is `env` with
no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom noStack mem 0` holds
with equality, and the run above still returns, with the same memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `bsW_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (bsW_stack noStack mem args fuel room.1).1

/-- The memory after the call in `noStack`, with enough fuel. -/
def runNoStack : Option Mem :=
  match (lifted noStack fuelBound (.mem 1 0) (BitVec.ofNat 32 7) (0x55 : UInt32).toBitVec).run
      mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The run returns with no room to spare, leaving the same memory.
#guard runNoStack.isSome && runNoStack == run

end Bzip2.Bridge.Fn.bsW.Example
