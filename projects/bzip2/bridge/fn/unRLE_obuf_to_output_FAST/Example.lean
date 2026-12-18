import fn.unRLE_obuf_to_output_FAST.Spec
import fn.unRLE_obuf_to_output_FAST.Stack

/-!
# A block that is used up, and the stack bound of 0 bytes

`unRLE_obuf_to_output_FAST (s)` on a `DState` whose block has been used up and whose last run has
been written out: `blockRandomised = 0`, `state_out_len = 0`, `nblock_used = 1` and
`save_nblock = 0` (so `nblock_used = save_nblock + 1`: nothing is left to decode,
`bzlib.c:601-602`). The function writes nothing to the output and returns `False` (0), and puts
the state back, as the `#guard`s run it. Object 0 is the `DState` (the fields of the table in
`Layout.lean`), object 1 the `bz_stream` it points to (`strm`); `next_out` and `tt` are null.

The last section is the stack: the bound of `unRLE_obuf_to_output_FAST_stack` is 0 bytes (the
function allocates no stack object), and the same run returns with no stack at all.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

/-- The `DState`: 64100 bytes, all 0 but `strm` (0, object 1), `blockSize100k` (40), `nblock_used`
(1092) and `tt` (3152, null). -/
def dsBytes : Array Byte :=
  let z : Array Byte := Array.replicate 64100 (.val 0)
  let z := writeBytes z 0 (encodePtr (.mem 1 0))
  let z := writeBytes z 40 (encode 32 (BitVec.ofNat 32 1))
  let z := writeBytes z 1092 (encode 32 (BitVec.ofNat 32 1))
  writeBytes z 3152 (encodePtr .null)

/-- The `bz_stream`: 48 bytes, all 0 but `next_out` (24, null). -/
def zsBytes : Array Byte := writeBytes (Array.replicate 48 (.val 0)) 24 (encodePtr .null)

/-- The memory: the `DState` and the stream. -/
def mem : Mem :=
  #[{ bytes := dsBytes, kind := .heap }, { bytes := zsBytes, kind := .heap }]

/-- An `Env` to run with (the function reads no global here, and calls nothing). -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0

/-- What the run returns, and the memory after it, with enough fuel. -/
def after? (E : Env) : Option (BitVec 8 × Mem) :=
  match (lifted E 1000 (.mem 0 0)).run mem with
  | .ok (r, m') => some (r.val, m')
  | .error _ => none

-- The run returns `False`, and leaves the `DState` and the stream as they were, but for the
-- stream's counters (`total_out_lo32` grows by what was written: nothing).
#guard (after? env).map (·.1) == some 0
#guard (after? env).map (fun r => r.2.size) == some 2
#guard (after? env).map (fun r => r.2[0]!.bytes.size) == some 64100
#guard (after? env).map (fun r => readBytes r.2[0]!.bytes 1092 4) == some (encode 32 1)
#guard (after? env).map (fun r => readBytes r.2[1]!.bytes 36 4) == some (encode 32 0)

/-! ## The stack bound is tight

`unRLE_obuf_to_output_FAST_stack` takes `StackRoom E m 0`: the function allocates no stack object,
so the bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare:
`noStack` is `env` with no stack at all (`E.stack = 0`) and `mem` has no stack object, so
`StackRoom noStack mem 0` holds with equality, and the run above still returns, with the same
answer and memory. -/

/-- `env` with no stack at all: `E.stack = 0`. -/
def noStack : Env := { env with stack := 0 }

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `unRLE_obuf_to_output_FAST_stack` says of any run from `mem` in `noStack`. -/
theorem no_stop (args : List Val) (fuel : Nat) :
    (entry noStack fuel args).run mem ≠ .error .stack :=
  (unRLE_obuf_to_output_FAST_stack noStack mem args fuel room.1).1

-- The run returns with no room to spare, with the same answer and memory.
#guard (after? noStack).isSome && after? noStack == after? env

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST.Example
