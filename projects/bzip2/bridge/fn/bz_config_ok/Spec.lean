import fn.bz_config_ok.Proof

/-!
# What a caller may assume of `bz_config_ok`

`bz_config_ok` (`bzlib.c:90-97`) takes `void` and returns 1 on the lifter's target. Its two
callers in the library are `BZ2_bzCompressInit` (`bzlib.c:157`) and `BZ2_bzDecompressInit`
(`bzlib.c:499`), which return `BZ_CONFIG_ERROR` when it returns 0; lifted, the call is
`E.call "bz_config_ok" [] >>= Val.asInt 32` (`fn/BZ2_bzCompressInit/Lifted.lean`), followed by a
branch on the result `≠ 0`.

`Spec E call`: with no arguments and `StackRoom E m 0`, the call returns the 32-bit integer 1,
every bit defined, and changes no memory. `entry_spec`: the lifted `entry` meets it, given one
block of fuel or more.
-/

namespace Bzip2.Bridge.Fn.bz_config_ok

open Bzip2.Bridge

/-- The calls `Spec` speaks of: those with no arguments (`bz_config_ok` takes `void`), from any
memory. -/
def Pre (args : List Val) (_ : Mem) : Prop := args = []

/-- What such a call does: it returns the 32-bit 1, and the memory after it is the memory before
it. -/
def Post (_ : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .int 32 (Bits.ofBitVec (1 : BitVec 32)) ∧ m' = m

/-- What a caller may assume of `E.call "bz_config_ok"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

/-- `entry`, as `Env.call` runs it, with no arguments and one block of fuel or more:
`bz_config_ok_returns`'s result, as a `Val`. -/
theorem entry_run (E : Env) (m : Mem) (hs : StackRoom E m 0) (fuel : Nat) :
    (entry E (fuel + 1) []).run m = .ok (.int 32 (Bits.ofBitVec (1 : BitVec 32)), m) := by
  simp only [entry, run_bind, bz_config_ok_returns E m hs, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "bz_config_ok"`), in any `Env`,
given one block of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs rfl
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  exact ⟨_, _, entry_run E m hs n, rfl, rfl⟩

end Bzip2.Bridge.Fn.bz_config_ok
