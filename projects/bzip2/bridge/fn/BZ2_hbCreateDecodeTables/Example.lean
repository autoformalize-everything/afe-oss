import fn.BZ2_hbCreateDecodeTables.Proof
import fn.BZ2_hbCreateDecodeTables.Stack

/-!
# A call on four objects, and the stack bound of 0 bytes

Four objects, one per array: `limit` (object 0) and `base` (object 1) of 23 `Int32`s each, `perm`
(object 2) of room for two, their bytes `undef` (the function only writes them), and `length`
(object 3), the two lengths `[1, 1]`; `minLen = maxLen = 1`, `alphaSize = 2`. `pre` shows that the
call meets `Pre`, and the `#guard`s run the lifted code on it: it leaves `tablesMem`, the Oracle's
tables in the three arrays, and changes nothing else.

The last section is the stack: the bound of `BZ2_hbCreateDecodeTables_stack` is 0 bytes (the
function allocates no stack object), and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
open Bzip2.Oracle.Decompress.Huffman

/-- The lengths. -/
def L : Array UInt8 := #[1, 1]

/-- `limit`, `base`, `perm` and `length`, objects 0 to 3. -/
def mem : Mem :=
  #[{ bytes := Array.replicate 92 .undef, kind := .heap },
    { bytes := Array.replicate 92 .undef, kind := .heap },
    { bytes := Array.replicate 8 .undef, kind := .heap },
    { bytes := #[.val 1, .val 1], kind := .heap }]

/-- The call meets the precondition: four distinct objects, `minLen = maxLen = 1`. -/
theorem pre : Pre mem L 1 1 0 0 1 0 2 0 3 0 := by
  have hn : nPerm L 1 1 = 2 := by decide
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rw [hn]
  refine ⟨⟨_, rfl, rfl, rfl, rfl, by decide⟩, ⟨_, rfl, rfl, rfl, rfl, by decide⟩,
    ⟨_, rfl, rfl, rfl, rfl, by decide⟩, ⟨_, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals first | decide | simp [Apart]

/-- An `Env` to run with (the function calls nothing). -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- The memory after running the lifted code on the call, with enough fuel. -/
def after : Option Mem :=
  match (lifted env 24000 (.mem 0 0) (.mem 1 0) (.mem 2 0) (.mem 3 0) 1 1 2).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The Oracle's tables for these lengths: `perm = [0, 1]`.
#guard (createDecodeTables L 1 1).perm.toList.take (nPerm L 1 1) == [0, 1]
-- The run leaves them in the three arrays and changes nothing else (`tablesMem`).
#guard after == some (tablesMem mem 0 0 1 0 2 0 (createDecodeTables L 1 1) (nPerm L 1 1))
-- `perm` holds 0 and 1 (little-endian words), the lengths are as they were.
#guard after.map (fun m => (m[2]!).bytes) ==
  some #[.val 0, .val 0, .val 0, .val 0, .val 1, .val 0, .val 0, .val 0]
#guard after.map (fun m => (m[3]!).bytes) == some #[.val 1, .val 1]

/-! ## The stack bound is tight

`BZ2_hbCreateDecodeTables_stack` takes `StackRoom E m 0`: the function allocates no stack object, so
the bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack`
is `env` with no stack at all (`E.stack = 0`) and `mem` has no stack object, so `StackRoom noStack
mem 0` holds with equality, and the run above still returns, with the same memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `BZ2_hbCreateDecodeTables_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (BZ2_hbCreateDecodeTables_stack noStack mem args fuel room.1).1

/-- The memory after the call in `noStack`, with enough fuel. -/
def afterNoStack : Option Mem :=
  match (lifted noStack 24000 (.mem 0 0) (.mem 1 0) (.mem 2 0) (.mem 3 0) 1 1 2).run mem with
  | .ok ((), m') => some m'
  | .error _ => none

-- The run returns with no room to spare, leaving the same memory.
#guard afterNoStack.isSome && afterNoStack == after

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables.Example
