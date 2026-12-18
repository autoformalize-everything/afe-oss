import fn.BZ2_hbAssignCodes.Proof
import fn.BZ2_hbAssignCodes.Stack

/-!
# A call laid out as `sendMTFValues` lays it out

`sendMTFValues` passes two rows of one object, the `EState` (`compress.c:490-491`). Here, in
small: object 1 holds the lengths `[2, 1, 3, 2]` at byte 3 (not aligned) and room for their codes
at byte 8, whose bytes are `undef` (never written). `hyps` shows that `Hyps` holds for this call,
`spec_codes` applies `hbAssignCodes_correct` to it, and the `#guard`s run the lifted code on it:
it writes the codes `[2, 0, 8, 3]` and nothing else. The last section is the stack: the bound of
`BZ2_hbAssignCodes_stack` is 0 bytes, and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbAssignCodes.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_hbAssignCodes
open Bzip2.Oracle.Compress.Huffman (assignCodes)

/-- The lengths. -/
def L : Array Nat := #[2, 1, 3, 2]

/-- One object: three other bytes, the lengths at byte 3, a byte, 16 `undef` bytes for the codes at
byte 8, and eight more bytes. -/
def obj : Obj where
  bytes := #[.val 7, .val 7, .val 7, .val 2, .val 1, .val 3, .val 2, .val 7] ++
    Array.replicate 16 .undef ++ Array.replicate 8 (.val 9)
  kind := .heap

/-- The memory: another object, then `obj`. -/
def mem : Mem := #[{ bytes := #[.val 5], kind := .global }, obj]

/-- The call meets the preconditions, with code and length in the same object. -/
theorem hyps : Hyps mem 1 8 1 3 obj obj L 1 3 := by
  constructor <;> decide

/-- What `hbAssignCodes_correct` says of this call. -/
theorem spec_codes (E : Env) (hroom : StackRoom E mem 0) :
    ∃ k, ∀ fuel,
      (lifted E (fuel + k) (.mem 1 8) (.mem 1 3) (BitVec.ofNat 32 1) (BitVec.ofNat 32 3)
          (BitVec.ofNat 32 L.size)).run mem =
        .ok ((), mem.set! 1 { obj with bytes := (putSlots obj.bytes 8 L.size (fun _ => true)
          (Bzip2.Spec.Huffman.code L.toList)) }) :=
  hbAssignCodes_correct E hyps hroom (by decide)

/-- An `Env` to run with (the function calls nothing). -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The memory after running the lifted code on the call, with enough fuel. -/
def after : Option Mem :=
  match (lifted env 100 (.mem 1 8) (.mem 1 3) (BitVec.ofNat 32 1) (BitVec.ofNat 32 3)
      (BitVec.ofNat 32 4)).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The Oracle's codes and the spec's.
#guard assignCodes L 1 3 == #[2, 0, 8, 3]
#guard (List.range 4).map (Bzip2.Spec.Huffman.code L.toList) == [2, 0, 8, 3]
-- The run writes them, little-endian, at bytes 8 to 23, and changes nothing else.
#guard after == some #[{ bytes := #[.val 5], kind := .global },
  { obj with bytes := #[.val 7, .val 7, .val 7, .val 2, .val 1, .val 3, .val 2, .val 7,
    .val 2, .val 0, .val 0, .val 0, .val 0, .val 0, .val 0, .val 0,
    .val 8, .val 0, .val 0, .val 0, .val 3, .val 0, .val 0, .val 0] ++
    Array.replicate 8 (.val 9) }]
-- That is the memory the theorems give.
#guard after == some (mem.set! 1 { obj with bytes := (putSlots obj.bytes 8 4 (fun _ => true)
  (fun i => (assignCodes L 1 3)[i]!)) })

/-! ## The stack bound is tight

`BZ2_hbAssignCodes_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the
bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is
`env` with no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom noStack mem
0` holds with equality, and the run above still returns, with the same memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `BZ2_hbAssignCodes_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (BZ2_hbAssignCodes_stack noStack mem args fuel room.1).1

/-- The memory after the call in `noStack`, with enough fuel. -/
def afterNoStack : Option Mem :=
  match (lifted noStack 100 (.mem 1 8) (.mem 1 3) (BitVec.ofNat 32 1) (BitVec.ofNat 32 3)
      (BitVec.ofNat 32 4)).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The run returns with no room to spare, leaving the same memory.
#guard afterNoStack.isSome && afterNoStack == after

end Bzip2.Bridge.Fn.BZ2_hbAssignCodes.Example
