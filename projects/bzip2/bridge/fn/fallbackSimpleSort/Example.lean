import fn.fallbackSimpleSort.Proof
import fn.fallbackSimpleSort.Stack

namespace Bzip2.Bridge.Fn.fallbackSimpleSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.fallbackSimpleSort

/-- There is no stack space in this environment. -/
def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := ⟨by decide, rfl⟩

/-- The bound of zero bytes is attained: an equal-bound call returns with no stack. -/
theorem returns_without_stack (i : BitVec 32) (fuel : Nat) :
    (lifted env (fuel + 2) .null .null i i).run mem = .ok ((), mem) :=
  equal_bounds env mem .null .null i fuel

end Bzip2.Bridge.Fn.fallbackSimpleSort.Example
