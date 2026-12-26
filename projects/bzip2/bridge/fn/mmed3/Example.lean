import fn.mmed3.Spec
import fn.mmed3.Stack

/-!
# `mmed3` run on a few bytes, with no stack at all

The bound of `mmed3_stack` is 0 bytes: `noStack` has `stack := 0`, and the runs below return
in one block on an empty memory. The cases cover the four `select` paths: the swap of `a` and
`b` taken or not, and `b > c` with `a > c` or not. The last example shows why `Pre` asks for
fully defined bytes: a comparison on an undefined byte is a `select` on an undefined condition,
which is UB (C: the arguments are `noundef`).
-/

namespace Bzip2.Bridge.Fn.mmed3.Example

open Bzip2.Bridge

def noStack : Env where
  glob _ := .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨Nat.le_refl 0, rfl⟩

/-- Three fully defined bytes as arguments, as `mainQSort3`'s lifted code passes them. -/
def ints (a b c : BitVec 8) : List Val :=
  [.int 8 (Bits.ofBitVec a), .int 8 (Bits.ofBitVec b), .int 8 (Bits.ofBitVec c)]

-- a ≤ b ≤ c, a > b with b ≤ c, b > c with a ≤ c, b > c with a > c, and the extremes.
example : (entry noStack 1 (ints 1 2 3)).run mem =
    .ok (.int 8 (2 : BitVec 8), mem) := rfl
example : (entry noStack 1 (ints 7 2 9)).run mem =
    .ok (.int 8 (7 : BitVec 8), mem) := rfl
example : (entry noStack 1 (ints 1 200 5)).run mem =
    .ok (.int 8 (5 : BitVec 8), mem) := rfl
example : (entry noStack 1 (ints 9 200 5)).run mem =
    .ok (.int 8 (9 : BitVec 8), mem) := rfl
example : (entry noStack 1 (ints 255 0 128)).run mem =
    .ok (.int 8 (128 : BitVec 8), mem) := rfl

/-- The same through the specification. -/
example : (entry noStack 1 (callArgs 255 0 128)).run mem = .ok (.int 8 (128 : BitVec 8), mem) :=
  entry_run noStack room.1 255 0 128 (by decide) (by decide) (by decide) 0

/-- No fuel: the run stops for lack of it. -/
example : (entry noStack 0 (callArgs 1 2 3)).run mem = .error .fuel := rfl

/-- An undefined first byte: UB at the first `select`. -/
example : (entry noStack 1 [.int 8 ⟨0, 0, .none⟩, .int 8 (2 : BitVec 8),
    .int 8 (3 : BitVec 8)]).run mem = .error (.ub "undefined bit in a select condition") := rfl

end Bzip2.Bridge.Fn.mmed3.Example
