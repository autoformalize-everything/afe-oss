import fn.BZ2_bzReadGetUnused.Proof
import fn.BZ2_bzReadGetUnused.Stack

/-! A concrete null-handle call uses exactly zero bytes of stack and returns the parameter error. -/

namespace Bzip2.Bridge.Fn.BZ2_bzReadGetUnused.Example

open Bzip2.Bridge

def noStack : Env where
  glob _ := .null
  call _ _ := ub "no call"
  arb _ := 0
  stack := 0

def mem : Mem := #[]

theorem room : StackRoom noStack mem 0 ∧ Mem.stackUse mem = noStack.stack :=
  ⟨by decide, rfl⟩

theorem null_returns : ∃ k ≤ 5, ∀ fuel,
    (lifted noStack (fuel + k) .null .null .null .null).run mem = .ok ((), mem) := by
  simpa only [Bzip2.Bridge.Fn.BZ2_bzReadOpen.errPtr,
    Bzip2.Bridge.Fn.BZ2_bzReadOpen.setErr] using
      null_handle_refines noStack mem none 0 (by intro b o h; cases h) .null .null room.1

theorem no_stack_stop : (entry noStack 5 [.ptr .null, .ptr .null, .ptr .null, .ptr .null]).run mem ≠
    .error .stack :=
  (BZ2_bzReadGetUnused_stack noStack mem _ 5 room.1).1

end Bzip2.Bridge.Fn.BZ2_bzReadGetUnused.Example
