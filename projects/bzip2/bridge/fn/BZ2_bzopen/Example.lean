import fn.BZ2_bzopen.Proof
import fn.bzopen_or_bzdopen.Example

/-! A reading call with exactly the stack space used by the inner open. -/

namespace Bzip2.Bridge.Fn.BZ2_bzopen.Example

open Bzip2.Bridge
open Bzip2.Bridge.Fn

/-- The existing C library model and its linked inner opens, with this wrapper linked over them. -/
def env (stack : Nat) : Env :=
  let lower := bzopen_or_bzdopen.Example.linked (bzopen_or_bzdopen.Example.libc stack [])
  { lower with call := fun
      | "bzopen_or_bzdopen", args => bzopen_or_bzdopen.entry lower 14 args
      | f, args => lower.call f args }

def memory : Mem := bzopen_or_bzdopen.Example.mem bzopen_or_bzdopen.Example.host (some (bzopen_or_bzdopen.Example.bytes "r")) none

/-- The caller has exactly 5040 bytes of room at the successful bound. -/
theorem room : StackRoom (env 5040) memory 5040 ∧
    ¬ StackRoom (env 5024) memory 5040 := by
  have h : Mem.stackUse memory = 0 := by decide +kernel
  constructor
  · change Mem.stackUse memory + 5040 ≤ 5040
    omega
  · change ¬ Mem.stackUse memory + 5040 ≤ 5024
    omega

def run (stack : Nat) : Except Stop (Ptr × Mem) :=
  (BZ2_bzopen.lifted (env stack) 1 .null (.mem bzopen_or_bzdopen.Example.sb 0)).run memory

-- The reading call returns a handle with 5040 bytes; with 16 fewer it stops at an alloca.
#guard match run 5040 with
  | .ok (p, _) => p != .null
  | .error _ => false

#guard match run 5024 with
  | .error .stack => true
  | _ => false

end Bzip2.Bridge.Fn.BZ2_bzopen.Example
