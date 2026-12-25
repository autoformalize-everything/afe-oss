import fn.BZ2_indexIntoF.Stack
import Bzip2.Bridge.Proofs.Ops

/-! A run with exactly the proven zero byte stack bound. -/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF.Example

open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_indexIntoF

/-- An environment with no stack space. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

/-- The increasing table `cftab[i] = i` starts four bytes into this object. -/
def table : Obj where
  bytes := enc32 (#[0] ++ Array.range 257)
  kind := .heap

/-- The single object containing the table. -/
def mem : Mem := #[table]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨by decide, rfl⟩

theorem no_stack_stop (fuel : Nat) :
    (entry noStack fuel [.int 32 (BitVec.ofNat 32 173), .ptr (.mem 0 4)]).run mem ≠
      .error .stack :=
  (BZ2_indexIntoF_stack noStack mem _ fuel room.1).1

-- The search takes both comparison branches and returns bucket 173.
#guard match (lifted noStack 10 (BitVec.ofNat 32 173) (.mem 0 4)).run mem with
  | .ok (r, m') => r == Bits.ofBitVec (BitVec.ofNat 32 173) && m' == mem
  | .error _ => false

end Bzip2.Bridge.Fn.BZ2_indexIntoF.Example
