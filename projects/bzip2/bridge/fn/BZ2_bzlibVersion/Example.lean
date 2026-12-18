import fn.BZ2_bzlibVersion.Spec
import fn.BZ2_bzlibVersion.Stack

/-!
# The stack bound is tight: `BZ2_bzlibVersion` needs no stack

`BZ2_bzlibVersion_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the
bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack` has
no stack at all (`E.stack = 0`) and the memory has no stack object, so `StackRoom noStack mem 0`
holds with equality, and the run still returns `BZ_VERSION`'s address.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzlibVersion.Example

open Bzip2.Bridge

/-- An `Env` with no stack at all: `E.stack = 0`. -/
def noStack : Env where
  glob _ := .mem 0 0
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- The memory: no object, so no stack object. -/
def mem : Mem := #[]

/-- The room is exactly 0 bytes: `stackUse mem + 0 = noStack.stack`. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack := ⟨by decide, rfl⟩

/-- What `BZ2_bzlibVersion_stack` says of this run: it does not stop with `Stop.stack`. -/
theorem no_stop : (entry noStack 1 []).run mem ≠ .error .stack :=
  (BZ2_bzlibVersion_stack noStack mem [] 1 room.1).1

-- The run returns the address of the literal, with no room to spare.
#guard match (lifted noStack 1).run mem with
  | .ok (r, m') => r == .mem 0 0 && m' == mem
  | .error _ => false

end Bzip2.Bridge.Fn.BZ2_bzlibVersion.Example
