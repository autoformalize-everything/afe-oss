import fn.bz_config_ok.Spec
import fn.bz_config_ok.Stack

/-!
# The stack bound is tight: `bz_config_ok` needs no stack

`bz_config_ok_stack` takes `StackRoom E m 0`: the function allocates no stack object, so the
bound is 0 bytes, the least a bound can be. Here it is reached with nothing to spare: `noStack`
has no stack at all (`E.stack = 0`) and the memory has no stack object, so
`StackRoom noStack mem 0` holds with equality, and the run still returns 1.
-/

namespace Bzip2.Bridge.Fn.bz_config_ok.Example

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

/-- What `bz_config_ok_stack` says of this run: it does not stop with `Stop.stack`. -/
theorem no_stop : (entry noStack 1 []).run mem ≠ .error .stack :=
  (bz_config_ok_stack noStack mem [] 1 room.1).1

/-- The run returns 1 with no room to spare, by `entry_run`. -/
theorem returns_one :
    (entry noStack 1 []).run mem = .ok (.int 32 (Bits.ofBitVec (1 : BitVec 32)), mem) :=
  entry_run noStack mem room.1 0

/-- With no fuel the run stops with `Stop.fuel`, as every run does: `k = 1` in
`bz_config_ok_safe` is the least. -/
theorem no_fuel : (lifted noStack 0).run mem = .error .fuel := rfl

end Bzip2.Bridge.Fn.bz_config_ok.Example
