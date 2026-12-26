import fn.BZ2_bzflush.Proof

/-!
# What a caller may assume of `BZ2_bzflush`

`BZ2_bzflush` (`bzlib.c:1509-1513`) takes one pointer. No function of the library calls it: it is
there for the library's users.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzflush

open Bzip2.Bridge
open Bzip2.Oracle.Stream (Alloc)
open Bzip2.Oracle.Stdio (Handle bzflush)

/-- The calls `Spec` speaks of: those with one argument, any pointer, from any memory. -/
def Pre (args : List Val) (_ : Mem) : Prop := ∃ p : Ptr, args = [.ptr p]

/-- The result is 0, which is what the oracle returns for every handle and allocator, and the
memory is the memory before the call. -/
def Post (_ : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .int 32 (0 : BitVec 32) ∧ m' = m ∧
    ∀ (h : Option Handle) (alloc : Alloc),
      r = .int 32 (BitVec.ofInt 32 (bzflush h alloc).value)

/-- What a caller may assume of `E.call "BZ2_bzflush"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

/-- `entry`, as `Env.call` runs it, with one block of fuel or more. -/
theorem entry_run (E : Env) (m : Mem) (hroom : StackRoom E m 0) (p : Ptr) (fuel : Nat) :
    (entry E (fuel + 1) [.ptr p]).run m = .ok (.int 32 (0 : BitVec 32), m) := by
  simp only [entry, Val.asPtr, pure_bind, run_bind, BZ2_bzflush_returns E m hroom p, run_pure]

/-- **`entry` meets `Spec`** in any `Env`, given one block of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hroom ⟨p, rfl⟩
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  exact ⟨_, _, entry_run E m hroom p n, rfl, rfl, fun _ _ => rfl⟩

end Bzip2.Bridge.Fn.BZ2_bzflush
