import fn.BZ2_bzWriteOpen.Proof

namespace Bzip2.Bridge.Fn.BZ2_bzWriteOpen.Example

open Bzip2.Bridge

/-- The null-file path returns with exactly zero bytes available for stack objects. -/
def noStack : Env where
  glob _ := .null
  call _ _ := ub "unexpected call"
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨by decide, rfl⟩

theorem null_file_returns :
    (lifted noStack 6 .null .null (0 : BitVec 32) (0 : BitVec 32)
      (0 : BitVec 32)).run mem = .ok (.null, mem) := by
  simpa using null_file_null_error noStack mem room.1 0 0 0 0

end Bzip2.Bridge.Fn.BZ2_bzWriteOpen.Example
