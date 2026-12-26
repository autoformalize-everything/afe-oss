import fn.mainSimpleSort.Stack

/-!
# A return with exactly zero bytes of stack available

When `lo = hi = 0`, `bigN = 1` and `mainSimpleSort` returns before using its pointers or calling
`mainGtU` (`blocksort.c:497-498`). This executable example reaches the zero-byte stack bound.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.mainSimpleSort

def env : Env where
  glob _ := .null
  call _ _ := ub "unused call"
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := ⟨by decide, rfl⟩

#guard (lifted env 2 .null .null .null (0 : BitVec 32) (0 : BitVec 32)
    (0 : BitVec 32) (0 : BitVec 32) .null).run mem == .ok ((), mem)

end Bzip2.Bridge.Fn.mainSimpleSort.Example
