import fn.default_bzfree.Proof

/-!
# Both paths of `default_bzfree` (`bzlib.c:111`) run with no stack room

The memory contains a single heap object with undefined bytes. The environment
binds `free` to the bridge's libc model.
-/

namespace Bzip2.Bridge.Fn.default_bzfree.Example

open Bzip2.Bridge

/-- A libc environment with no stack budget. -/
private def noStack : Env where
  glob _ := .null
  call := Libc.ext fun _ _ => ub "unexpected external call"
  arb _ := 0
  stack := 0

/-- The live heap object at index zero. -/
private def heap : Obj := { bytes := #[.undef], kind := .heap }

example : Mem.stackUse #[heap] + 0 = noStack.stack := rfl

example : (entry noStack 2 [.ptr .null, .ptr .null]).run #[heap] =
    .ok (.void, #[heap]) := rfl

example : (entry noStack 3 [.ptr .null, .ptr (.mem 0 0)]).run #[heap] =
    .ok (.void, #[{ heap with live := false }]) := rfl

end Bzip2.Bridge.Fn.default_bzfree.Example
