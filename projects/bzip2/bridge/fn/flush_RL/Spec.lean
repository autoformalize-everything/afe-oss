import fn.flush_RL.Proof

/-!
# What a caller may assume of `flush_RL`

`flush_RL (s)` (`bzlib.c:251-256`) has one caller, `handle_compress` (`bzlib.c:385`), with the
`EState` pointer it was given. `Spec E call` says what `E.call "flush_RL"` must do, given that
its callees meet their `Spec`s (`Callees`): called with `callArgs sb so` on a memory that meets
`Hyps` for some Oracle state `S` (`Bzip2.Oracle.Stream.Compress.State`) and has room for the
function's stack objects (`StackRoom E m 0`: it has none, and neither have its callees), it
returns `void` and leaves `after m sb so bk bo S.rl.block.size S.flushRL.rl`, the memory of
`flush_RL_refines`.

`Post` holds for every reading of the arguments that meets `Hyps`: the run is one run, so two
readings leave the same memory.

`entry_spec`: the lifted `entry` meets it, with `fuelBound` (3) blocks of fuel or more.
-/

namespace Bzip2.Bridge.Fn.flush_RL

open Bzip2.Bridge
open Bzip2.Oracle

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The least fuel `entry` needs: `bb`, `bb3` and `bb4`. -/
def fuelBound : Nat := 3

/-- The calls `Spec` speaks of: those whose argument points at an `EState` that holds an Oracle
state `S` as `Hyps` says. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so bk bo : Nat) (os ob : Obj) (S : Stream.Compress.State),
    args = callArgs sb so ∧ Hyps glob m sb so bk bo os ob S

/-- What such a call does: it returns `void` and leaves `after` for `S.flushRL`. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so bk bo : Nat) (os ob : Obj) (S : Stream.Compress.State),
    args = callArgs sb so → Hyps glob m sb so bk bo os ob S →
      r = .void ∧ m' = after m sb so bk bo S.rl.block.size S.flushRL.rl

/-- What a caller may assume of `E.call "flush_RL"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre E.glob args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post E.glob args m r m'

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `flush_RL_refines`'s result. -/
theorem entry_run (E : Env) (hc : Callees E) {m : Mem} {sb so bk bo : Nat} {os ob : Obj}
    {S : Stream.Compress.State} (hroom : StackRoom E m 0) (h : Hyps E.glob m sb so bk bo os ob S)
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so)).run m =
      .ok (.void, after m sb so bk bo S.rl.block.size S.flushRL.rl) := by
  have e := flush_RL_refines E hc hroom h (fuel - 3)
  rw [show fuel - 3 + 3 = fuel by unfold fuelBound at hfuel; omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "flush_RL"`), in any `Env`
whose callees meet their `Spec`s, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (hc : Callees E) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hroom ⟨sb, so, bk, bo, os, ob, S, rfl, h⟩
  refine ⟨.void, _, entry_run E hc hroom h fuel hfuel, ?_⟩
  intro sb' so' bk' bo' os' ob' S' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E hc hroom h' fuel hfuel
  rw [← hargs, entry_run E hc hroom h fuel hfuel] at e
  simpa using e

end Bzip2.Bridge.Fn.flush_RL
