import fn.BZ2_blockSort.Proof

/-!
# What a caller may assume of `BZ2_blockSort`

The only caller is `BZ2_compressBlock` (`compress.c:616`), for a block that is not empty. `Pre` is
what it must meet and `Post` what it may use (`State.lean`). `Post` leaves the `EState` as it was,
`s->origPtr` apart, and the arrays as large as they were, with `ftab` free of pointer bytes if it
was, so that the next block's call can meet `Pre` again.
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Bridge

/-- What a caller may assume of `E.call "BZ2_blockSort"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (sb pb bb fb : Nat) (s op ob oh : Obj) (w : ByteArray) (wf : Nat) (verb : BitVec 32),
    StackRoom E m 4704 → Pre E.glob m sb pb bb fb s op ob oh w wf verb →
    ∃ m', Post m sb pb bb fb s op ob oh w wf m' ∧
      (call [.ptr (.mem sb 0)]).run m = .ok (.void, m')

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel or more and the `Spec`s of the two
sorts. -/
theorem entry_spec (E : Env) (hmain : mainSort.Spec E (E.call "mainSort"))
    (hfb : fallbackSort.Spec E (E.call "fallbackSort")) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  intro m sb pb bb fb s op ob oh w wf verb hs h
  obtain ⟨k, hk, m', hp, hrun⟩ :=
    BZ2_blockSort_refines E hmain hfb m hs sb pb bb fb s op ob oh w wf verb h
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + k := ⟨fuel - k, by omega⟩
  refine ⟨m', hp, ?_⟩
  simp only [entry, Val.asPtr, pure_bind, run_bind, hrun f, run_pure]

end Bzip2.Bridge.Fn.BZ2_blockSort
