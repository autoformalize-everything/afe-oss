import fn.mainGtU.Proof
import fn.mainGtU.Stack

/-!
# A call on three objects, and the stack bound of 0 bytes

`mainGtU (0, 1, block, quadrant, 8, budget)` on a block of 8 bytes and the 34 bytes of overshoot
after it (`Hyps.blk_size`), all 0, a `quadrant` of 42 zero 16-bit values, and a budget of 100 in
an object of its own. Every rotation compares equal to every other, so the call goes through every
round (`blocksort.c:410-466`) and returns `False`, having lowered the budget once per round: the
Oracle's `gt` says by how much, and the `#guard`s check that the lifted code returns that answer
and leaves that budget, every other byte as it was.

The last section is the stack: the bound of `mainGtU_stack` is 0 bytes (the function allocates no
stack object), and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.mainGtU.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.mainGtU
open private gt from Bzip2.Oracle.Compress.MainSort

/-- The block of the Oracle: 8 bytes and 34 of overshoot, all 0. -/
def block : ByteArray := ⟨Array.replicate 42 0⟩

/-- The quadrant of the Oracle: 42 values, all 0. -/
def quadrant : Array Nat := Array.replicate 42 0

/-- The budget of the call. -/
def budget : Int := 100

/-- `block`, `quadrant` and `budget`, objects 0 to 2. -/
def mem : Mem :=
  #[{ bytes := Array.replicate 42 (.val 0), kind := .heap },
    { bytes := Array.replicate 84 (.val 0), kind := .heap },
    { bytes := #[.val 100, .val 0, .val 0, .val 0], kind := .heap }]

/-- An `Env` to run with (the function calls nothing). -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The answer and the memory after running the lifted code on the call, with enough fuel. -/
def after : Option (BitVec 8 × Mem) :=
  match (lifted env 10000 (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) (.mem 0 0) (.mem 1 0)
      (BitVec.ofNat 32 8) (.mem 2 0)).run mem with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

-- The Oracle's answer: `False`, with a budget lower than 100 by one per round.
#guard (gt block quadrant 8 0 1 budget).1 == false
#guard (gt block quadrant 8 0 1 budget).2 < budget
-- The lifted code returns that answer and leaves that budget, every other byte as it was.
#guard after == some (ret8 (gt block quadrant 8 0 1 budget).1,
  withBudget mem 2 0 (mem[2]!) (gt block quadrant 8 0 1 budget).2)

/-! ## The stack bound is tight

`mainGtU_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the bound is 0
bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` is `env` with
no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom noStack mem 0` holds
with equality, and the run above still returns, with the same answer and memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `mainGtU_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (mainGtU_stack noStack mem args fuel room.1).1

/-- The answer and the memory after the call in `noStack`, with enough fuel. -/
def afterNoStack : Option (BitVec 8 × Mem) :=
  match (lifted noStack 10000 (BitVec.ofNat 32 0) (BitVec.ofNat 32 1) (.mem 0 0) (.mem 1 0)
      (BitVec.ofNat 32 8) (.mem 2 0)).run mem with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

-- The run returns with no room to spare, with the same answer and memory.
#guard afterNoStack.isSome && afterNoStack == after

end Bzip2.Bridge.Fn.mainGtU.Example
