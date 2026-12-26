import fn.copy_input_until_stop.Stack

/-! A full block makes the running-mode loop return without reading the stream. -/

namespace Bzip2.Bridge.Fn.copy_input_until_stop.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.copy_input_until_stop

set_option maxRecDepth 100000

/-- Mode is `BZ_M_RUNNING` (2), and both `nblock` and `nblockMAX` are zero. -/
def obj : Obj where
  bytes := writeBytes (Array.replicate 116 (.val 0)) 8 (encode 32 (2 : BitVec 32))
  kind := .heap

def mem : Mem := #[obj]

def env : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- Exactly zero bytes of stack space are available. -/
theorem room : StackRoom env mem 0 ∧ Mem.stackUse mem = env.stack :=
  ⟨by decide, rfl⟩

/-- The mode test, full-block test, and return block take three steps. -/
theorem returns : (lifted env 3 (.mem 0 0)).run mem =
    .ok ((0 : BitVec 8), mem) := by decide

end Bzip2.Bridge.Fn.copy_input_until_stop.Example
