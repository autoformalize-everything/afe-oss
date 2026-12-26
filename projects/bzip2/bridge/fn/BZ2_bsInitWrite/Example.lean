import fn.BZ2_bsInitWrite.Proof
import fn.BZ2_bsInitWrite.Stack

namespace Bzip2.Bridge.Fn.BZ2_bsInitWrite.Example

open Bzip2.Bridge

/-- A valid EState at offset zero with undefined old writer fields. -/
def obj : Obj := { bytes := Array.replicate 648 .undef, kind := .heap }
def mem : Mem := #[obj]
def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

theorem writable : Writable mem 0 0 obj where
  object_at := rfl
  live := rfl
  writable := rfl
  aligned := rfl
  fits := by simp [obj]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨by decide, rfl⟩

theorem returns : (lifted noStack 1 (.mem 0 0)).run mem = .ok ((), after mem 0 0 obj) := by
  simpa using bsInitWrite_returns noStack mem 0 0 obj room.1 writable 0

#guard (lifted noStack 1 (.mem 0 0)).run mem == .ok ((), after mem 0 0 obj)
#guard match (entry noStack 1 (callArgs 0 0)).run mem with
  | .ok (.void, m') => m' == after mem 0 0 obj
  | _ => false

end Bzip2.Bridge.Fn.BZ2_bsInitWrite.Example
