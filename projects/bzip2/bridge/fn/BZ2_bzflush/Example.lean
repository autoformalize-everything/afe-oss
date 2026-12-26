import fn.BZ2_bzflush.Spec
import fn.BZ2_bzflush.Stack

/-!
# `BZ2_bzflush` run with no stack at all

The bound of `BZ2_bzflush_stack` is 0 bytes, the least there can be. `noStack` has `stack := 0` and
the memory has no stack object, so the room is exactly 0 bytes, and the runs return 0. The
argument is never looked at: a null pointer, a pointer to a live object, one to a freed object and
an invalid one all give the same.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzflush.Example

open Bzip2.Bridge

/-- An `Env` with no stack at all. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

/-- A live heap object and a freed one. -/
def mem : Mem :=
  #[{ kind := .heap, bytes := #[.val 7, .undef] },
    { kind := .heap, live := false, bytes := #[.val 9] }]

/-- The room is exactly 0 bytes. -/
theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨Nat.le_refl 0, rfl⟩

example : (lifted noStack 1 .null).run mem = .ok (Bits.ofBitVec (0 : BitVec 32), mem) := rfl
example : (lifted noStack 1 (.mem 0 0)).run mem = .ok (Bits.ofBitVec (0 : BitVec 32), mem) := rfl
example : (lifted noStack 1 (.mem 1 0)).run mem = .ok (Bits.ofBitVec (0 : BitVec 32), mem) := rfl
example : (lifted noStack 1 .invalid).run mem = .ok (Bits.ofBitVec (0 : BitVec 32), mem) := rfl

end Bzip2.Bridge.Fn.BZ2_bzflush.Example
