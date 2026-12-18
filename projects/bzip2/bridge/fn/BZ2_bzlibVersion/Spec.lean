import fn.BZ2_bzlibVersion.Proof

/-!
# What a caller may assume of `BZ2_bzlibVersion`

`BZ2_bzlibVersion` (`bzlib.c:1369-1372`) takes `void` and returns `BZ_VERSION`. Its one caller in
the library is `BZ2_bz__AssertH__fail`, which passes the result to `fprintf` as its `%s`
(`bzlib.c:53`); lifted, that call is `E.call "BZ2_bzlibVersion" []`
(`fn/BZ2_bz__AssertH__fail/Lifted.lean`).

`Spec E call` says what `E.call "BZ2_bzlibVersion"` must do: the result is a global's address, so
it depends on where the globals are (`E.glob`), which the form `Spec call` of `bridge/AGENTS.md`
has no place for (`fn/add_pair_to_block/Spec.lean` takes the `Env` the same way). Called with no
arguments, from any memory with room for its stack objects (`StackRoom E m 0`: it has none), it
returns `E.glob "bzlib.c:.str.5"`, the address of `BZ_VERSION`'s literal, and changes no memory.
`entry_spec`: the lifted `entry` meets it, given one block of fuel or more. What the address holds
is `bzlibVersion_version`'s (`Proof.lean`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzlibVersion

open Bzip2.Bridge

/-- The calls `Spec` speaks of: those with no arguments (`BZ2_bzlibVersion` takes `void`), from
any memory. -/
def Pre (args : List Val) (_ : Mem) : Prop := args = []

/-- What such a call does: it returns the address `glob` gives `BZ_VERSION`'s literal, and the
memory after it is the memory before it. -/
def Post (glob : String → Ptr) (_ : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  r = .ptr (glob "bzlib.c:.str.5") ∧ m' = m

/-- What a caller may assume of `E.call "BZ2_bzlibVersion"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

/-- `entry`, as `Env.call` runs it, with no arguments and one block of fuel or more:
`bzlibVersion_returns`'s result, as a `Val`. -/
theorem entry_run (E : Env) (m : Mem) (hs : StackRoom E m 0) (fuel : Nat) :
    (entry E (fuel + 1) []).run m = .ok (.ptr (E.glob "bzlib.c:.str.5"), m) := by
  simp only [entry, run_bind, bzlibVersion_returns E m hs, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "BZ2_bzlibVersion"`), in any
`Env`, given one block of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : 1 ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hs rfl
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  exact ⟨_, _, entry_run E m hs n, rfl, rfl⟩

end Bzip2.Bridge.Fn.BZ2_bzlibVersion
