import fn.prepare_new_block.Proof

/-!
# What a caller may assume of `prepare_new_block`

`prepare_new_block (s)` is called by `BZ2_bzCompressInit` (`bzlib.c:209`) and by
`handle_compress` (`bzlib.c:375`), each with the `EState` pointer it holds. `Spec E call` says
what `E.call "prepare_new_block"` must do: called with `callArgs sb so` on a memory that meets
`Hyps` for some Oracle state `S` and has room for the function's stack objects
(`StackRoom E m 0`: it has none), it returns `void` and leaves
`after m sb so os S.prepareNewBlock`, the memory of `prepare_new_block_refines`. `entry_spec`:
the lifted `entry` meets it, with `fuelBound` (515) blocks of fuel or more.

`Post` holds for every reading of the arguments that meets `Hyps`: the run is one run, so two
readings leave the same memory.

For a caller's proof: `after_sb` and `after_ne` say which object changed; `est_get!`,
`est_other`, `est_u`, `readBytes_est_nblock`, `readBytes_est_numZ`, `readBytes_est_outPos`,
`readBytes_est_crc` and `readBytes_est_blockNo` (`Layout.lean`) read the `EState`'s bytes back.
-/

namespace Bzip2.Bridge.Fn.prepare_new_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream.Compress

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`, for some Oracle
state `S`. -/
def Pre (args : List Val) (m : Mem) : Prop :=
  ∃ (sb so : Nat) (os : Obj) (S : State), args = callArgs sb so ∧ Hyps m sb so os S

/-- What such a call does: it returns `void` and leaves `after m sb so os S.prepareNewBlock`, the
Oracle's `prepareNewBlock` of the state `S` the `EState` holds. -/
def Post (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (sb so : Nat) (os : Obj) (S : State), args = callArgs sb so → Hyps m sb so os S →
    r = .void ∧ m' = after m sb so os S.prepareNewBlock

/-- What a caller may assume of `E.call "prepare_new_block"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 0 → Pre args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ Post args m r m'

section
variable {m : Mem} {sb so : Nat} {os : Obj} {S : State}

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `prepare_new_block_refines`'s result. -/
theorem entry_run (E : Env) (hroom : StackRoom E m 0) (h : Hyps m sb so os S) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs sb so)).run m =
      .ok (.void, after m sb so os S.prepareNewBlock) := by
  have e := prepare_new_block_refines E hroom h (fuel - fuelBound)
  rw [show fuel - fuelBound + fuelBound = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "prepare_new_block"`), in any
`Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hroom ⟨sb, so, os, S, rfl, h⟩
  refine ⟨.void, _, entry_run E hroom h fuel hfuel, ?_⟩
  intro sb' so' os' S' hargs h'
  refine ⟨rfl, ?_⟩
  have e := entry_run E hroom h' fuel hfuel
  rw [← hargs, entry_run E hroom h fuel hfuel] at e
  simpa using e

/-! ## Reading `after` -/

theorem after_sb (h : Hyps m sb so os S) :
    (after m sb so os S.prepareNewBlock)[sb]? =
      some { os with bytes := est os.bytes so S.prepareNewBlock } :=
  get?_set!_self (lt_size_of_get? h.s_obj) _

/-- The other objects are as they were. -/
theorem after_ne {b : Nat} {T : State} (h1 : b ≠ sb) : (after m sb so os T)[b]? = m[b]? := by
  simp only [after, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1)]

end

end Bzip2.Bridge.Fn.prepare_new_block
