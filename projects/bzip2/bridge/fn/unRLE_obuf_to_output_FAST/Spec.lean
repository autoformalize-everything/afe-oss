import fn.unRLE_obuf_to_output_FAST.Proof

/-!
# What a caller may assume of `unRLE_obuf_to_output_FAST`

`unRLE_obuf_to_output_FAST (s)` is called by `BZ2_bzDecompress` (`bzlib.c:820-823`) with its
`DState` pointer, when `s->smallDecompress` is false. `Spec glob call` says what
`E.call "unRLE_obuf_to_output_FAST"` must do, for `glob = E.glob` (the function reads
`BZ2_crc32Table` and, for a randomised block, `BZ2_rNums`): called with `callArgs sb so` on a
memory that meets `Hyps` for some layout `L` (with `L.sb = sb`, `L.so = so`), Oracle state `o`,
room `A` and `total_out` `lo`, `hi`, it returns the `Bool` `1` exactly when
`Output.run false o A` reports the block corrupt, and leaves `after`, the memory of
`unRLE_obuf_to_output_FAST_refines`.
`entry_spec`: the lifted `entry` meets it, with `fuelBound` (`2 ^ 40`) blocks of fuel or more.

`Post` holds for every reading of the arguments that meets `Hyps`: the run is one run, so two
readings give the same result and leave the same memory.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress.Output

/-- The arguments of a call: `s` at byte `so` of object `sb`. -/
def callArgs (sb so : Nat) : List Val := [.ptr (.mem sb so)]

/-- The calls `Spec` speaks of: those whose arguments and memory meet `Hyps`. -/
def Pre (glob : String → Ptr) (args : List Val) (m : Mem) : Prop :=
  ∃ (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32),
    args = callArgs L.sb L.so ∧ Hyps glob m L o A lo hi

/-- What such a call does: it returns whether the Oracle reports the block corrupt, as a byte,
and leaves `after`. -/
def Post (glob : String → Ptr) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ (L : Lay) (o : State) (A : Nat) (lo hi : BitVec 32),
    args = callArgs L.sb L.so → Hyps glob m L o A lo hi →
      r = .int 8 (if (run false o A).corrupt then 1 else 0) ∧ m' = after m L o A lo hi

/-- What a caller may assume of `E.call "unRLE_obuf_to_output_FAST"`, with `glob = E.glob`. -/
def Spec (glob : String → Ptr) (call : List Val → M Val) : Prop :=
  ∀ args m, Pre glob args m → ∃ r m', (call args).run m = .ok (r, m') ∧ Post glob args m r m'

section
variable {m : Mem} {L : Lay} {o : State} {A : Nat} {lo hi : BitVec 32}

/-- `entry`, as `Env.call` runs it, with the arguments of a call that meets `Hyps` and at least
`fuelBound` fuel: `unRLE_obuf_to_output_FAST_refines`'s result. -/
theorem entry_run (E : Env) (h : Hyps E.glob m L o A lo hi) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) :
    (entry E fuel (callArgs L.sb L.so)).run m =
      .ok (.int 8 (if (run false o A).corrupt then 1 else 0), after m L o A lo hi) := by
  obtain ⟨k, hk, hkf⟩ := unRLE_obuf_to_output_FAST_refines E h
  have e := hkf (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "unRLE_obuf_to_output_FAST"`),
in any `Env`, given at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E.glob (entry E fuel) := by
  rintro args m ⟨L, o, A, lo, hi, rfl, h⟩
  refine ⟨_, _, entry_run E h fuel hfuel, ?_⟩
  intro L' o' A' lo' hi' hargs h'
  have e := entry_run E h' fuel hfuel
  rw [← hargs, entry_run E h fuel hfuel] at e
  simp only [Except.ok.injEq, Prod.mk.injEq] at e
  exact e

end

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
