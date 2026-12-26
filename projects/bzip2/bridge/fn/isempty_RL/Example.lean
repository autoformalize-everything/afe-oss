import fn.isempty_RL.Stack

namespace Bzip2.Bridge.Fn.isempty_RL.Example

open Bzip2.Bridge

def noStack : Env where
  glob _ := .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

/-- A read-only heap object with the two run fields at offsets 92 and 96. -/
def mem (ch len : BitVec 32) : Mem :=
  #[{ kind := .heap, writable := false, bytes := Array.replicate 92 .undef ++
      (encode 32 ch ++ encode 32 len).toArray }]

theorem room (ch len : BitVec 32) :
    StackRoom noStack (mem ch len) 0 ∧ Mem.stackUse (mem ch len) = noStack.stack :=
  ⟨Nat.le_refl 0, rfl⟩

-- The sentinel, the last byte with a pending run, and the longest path (zero length).
example : (lifted noStack 3 (.mem 0 0)).run (mem 256 0) = .ok (1, mem 256 0) := by decide +kernel
example : (lifted noStack 3 (.mem 0 0)).run (mem 255 1) = .ok (0, mem 255 1) := by decide +kernel
example : (lifted noStack 4 (.mem 0 0)).run (mem 255 0) = .ok (1, mem 255 0) := by decide +kernel

end Bzip2.Bridge.Fn.isempty_RL.Example
