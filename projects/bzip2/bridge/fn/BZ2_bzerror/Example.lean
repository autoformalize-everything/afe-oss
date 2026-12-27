import fn.BZ2_bzerror.Proof
import fn.BZ2_bzerror.Stack

namespace Bzip2.Bridge.Fn.BZ2_bzerror.Example

open Bzip2.Bridge

/-- No stack is available, and the global table begins at object 2. -/
def env : Env where
  glob name := if name = "bzlib.c:bzerrorstrings" then .mem 2 0 else .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

/-- An open handle with `lastErr = 0`, an `int`, the pointer table, and `"OK"`. -/
def mem : Mem := #[
  { bytes := writeBytes (Array.replicate 5100 .undef) 5096 (encode 32 (0 : BitVec 32)),
    kind := .heap },
  { bytes := Array.replicate 4 .undef, kind := .heap },
  { bytes := writeBytes (Array.replicate 128 .undef) 0 (encodePtr (.mem 3 0)),
    kind := .global, writable := true },
  { bytes := #[.val 79, .val 75, .val 0], kind := .global, writable := false }
]

/-- The stack bound is reached exactly: both sides are zero. -/
theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := by decide

theorem no_stack_stop : (entry env 1 (callArgs 0 0 1 0)).run mem ≠ .error .stack :=
  (BZ2_bzerror_stack env mem (callArgs 0 0 1 0) 1 room.1).1

#guard match (lifted env 1 (.mem 0 0) (.mem 1 0)).run mem with
  | .ok (r, m') =>
    r == .mem 3 0 &&
      (m'[1]?.bind fun o => decode 32 (readBytes o.bytes 0 4)) == some (0 : BitVec 32)
  | .error _ => false

end Bzip2.Bridge.Fn.BZ2_bzerror.Example
