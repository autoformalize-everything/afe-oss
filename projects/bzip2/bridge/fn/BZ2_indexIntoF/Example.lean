import fn.BZ2_indexIntoF.Stack
import Bzip2.Bridge.Proofs.Ops

/-! A run with exactly the proven zero byte stack bound. -/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_indexIntoF

def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

def table : Obj where
  bytes := enc32 (Array.replicate 257 0)
  kind := .heap

def mem : Mem := #[table]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨by decide, rfl⟩

theorem no_stack_stop (fuel : Nat) :
    (entry noStack fuel [.int 32 (BitVec.ofNat 32 0), .ptr (.mem 0 0)]).run mem ≠
      .error .stack :=
  (BZ2_indexIntoF_stack noStack mem _ fuel room.1).1

-- All 257 table entries are zero; the search returns the last possible bucket.
#guard match (lifted noStack 11 (BitVec.ofNat 32 0) (.mem 0 0)).run mem with
  | .ok (r, m') => r == Bits.ofBitVec (BitVec.ofNat 32 255) && m' == mem
  | .error _ => false

end Bzip2.Bridge.Fn.BZ2_indexIntoF.Example
