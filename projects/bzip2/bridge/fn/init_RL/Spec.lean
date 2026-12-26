import fn.init_RL.Proof

/-!
# What a caller may assume of `init_RL`

`init_RL (s)` (`bzlib.c:130-135`) has two callers in the library, both with their `EState`
pointer: `BZ2_bzCompressInit` (`bzlib.c:208`), on the `EState` it has just `BZALLOC`ed
(`bzlib.c:168`), and `flush_RL` (`bzlib.c:255`), on the `EState` it was given. Lifted, each call
is `E.call "init_RL" [.ptr p]` (`fn/BZ2_bzCompressInit/Lifted.lean:570`,
`fn/flush_RL/Lifted.lean:68`), which is `callArgs sb so` for `p = .mem sb so`.

`Spec E call` says what `E.call "init_RL"` must do: called with `callArgs sb so` on a memory in
which `s` meets `Hyps` (`State.lean`: a live, writable object, `so` a multiple of 8, room for the
two fields) and that has room for the function's stack objects (`StackRoom E m 0`: it has none),
it returns `void` and leaves exactly `after m sb so o`: `state_in_ch` (bytes `so + 92` to
`so + 95`) holds 256, `state_in_len` (bytes `so + 96` to `so + 99`) holds 0, both as fully defined
little-endian 32-bit integers, and every other byte of every object is as it was (`newBytes_get`,
`after_sb`, `after_ne`, `after_size` in `State.lean`).

`entry_spec`: the lifted `entry` meets it, with one block of fuel or more, in any `Env`.
-/

namespace Bzip2.Bridge.Fn.init_RL

open Bzip2.Bridge

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose one argument points at an `EState` that meets
`Hyps`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so : Nat) (o : Obj), args = callArgs sb so ∧ Hyps m sb so o

/-- What such a call does: it returns `void` and leaves `after m sb so o`, for every reading of
the arguments and the memory that meets `Hyps` (there is one: `Hyps` names `o` as `m[sb]`). -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so : Nat) (o : Obj), args = callArgs sb so → Hyps m sb so o →
    r = .void ∧ m' = after m sb so o

/-- What a caller may assume of `E.call "init_RL"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

/-- The least fuel `entry` needs: the one block of `init_RL`. -/
def fuelBound : Nat := 1

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: it returns `void` and leaves `after m sb so o`. -/
theorem entry_run (E : Env) {m : Mem} {sb so : Nat} {o : Obj} (hstack : StackRoom E m 0)
    (h : Hyps m sb so o) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so)).run m = .ok (.void, after m sb so o) := by
  have e := init_RL_returns E m sb so o hstack h (fuel - 1)
  rw [show fuel - 1 + 1 = fuel by unfold fuelBound at hfuel; omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "init_RL"`), in any `Env`,
given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  rintro args m hstack ⟨sb, so, o, rfl, h⟩
  refine ⟨.void, _, entry_run E hstack h fuel hfuel, ?_⟩
  intro sb' so' o' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E hstack h' fuel hfuel
  rw [← hargs, entry_run E hstack h fuel hfuel] at e
  simpa using e

end Bzip2.Bridge.Fn.init_RL
