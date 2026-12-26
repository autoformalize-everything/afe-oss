import fn.bsPutUInt32.Proof

namespace Bzip2.Bridge.Fn.bsPutUInt32.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.bsPutUInt32

/-- A zero-stack environment whose `bsW` callback returns without allocation. -/
def env : Env where
  glob _ := .null
  call _ _ := pure .void
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack := by decide

/-- The bound of zero bytes is attained: a call returns with no stack room to spare. -/
theorem returns : (lifted env 1 .null (0 : BitVec 32)).run mem = .ok ((), mem) := by
  decide +kernel

end Bzip2.Bridge.Fn.bsPutUInt32.Example
