import fn.fallbackSort.Proof

/-!
# What a caller may assume of `fallbackSort`

The library calls `fallbackSort (s->arr1, s->arr2, ftab, nblock, verb)` only from `BZ2_blockSort`
(`blocksort.c:1045`, `:1079`). The three arrays are separate allocations of `100000 *
  blockSize100k`,
`100000 * blockSize100k + BZ_N_OVERSHOOT` and `65537` words (`bzlib.c:177-179`), and `nblock` is
below `900000` (`bzlib.c:160`, `:194`), so `Args` holds.

`Spec E call` says what `E.call "fallbackSort"` must do for `verb < 4`: return, and leave the memory
`Left` describes (`Proof.lean`). For every block `w` that the first `nblock` bytes of `eclass` hold
(`Block`; there is one, `block_exists`), `fmap[0 .. nblock - 1]` is then the Oracle's
`FallbackSort.sort w`, and those bytes of `eclass` are `w` again (`blocksort.c:322-327`):
`BZ2_blockSort`'s callers read the block there. `entry_spec`: the lifted `entry` meets `Spec` with
`fuelBound` blocks of fuel or more.

`sort w` sorts the rotations of `w`: `Bzip2.Proofs.Compress.Fallback.Sort.fallbackSortSorts`.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open Bzip2.Oracle.Compress (FallbackSort.sort)

/-- What a caller may assume of `E.call "fallbackSort"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (bf be bh : Nat) (of oe oh : Obj) (N : Nat) (v : BitVec 32), StackRoom E m 2912 →
    Args m bf be bh of oe oh N → Input oe oh N → v.toInt < 4 →
    ∃ m', Left m bf be bh of oe oh N m' ∧
      (∀ w : ByteArray, Block oe N w →
        (∃ fb, m'[bf]? = some { of with bytes := fb } ∧
          ∀ j < N, readBytes fb (4 * j) 4 = encode 32 (BitVec.ofNat 32 (FallbackSort.sort w)[j]!)) ∧
        ∃ eb, m'[be]? = some { oe with bytes := eb } ∧
          ∀ j < N, eb[j]! = .val (w.get! j).toBitVec) ∧
      (call [.ptr (.mem bf 0), .ptr (.mem be 0), .ptr (.mem bh 0), .int 32 (BitVec.ofNat 32 N),
        .int 32 v]).run m = .ok (.void, m')

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel or more, with `fallbackQSort3.Spec`
  as
the only assumption about a callee. -/
theorem entry_spec (E : Env) (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro m bf be bh of oe oh N v hs A I hv
  obtain ⟨w, W⟩ := block_exists A I
  obtain ⟨k, hk, m', hl, hmap, hblock, hrun⟩ :=
    fallbackSort_refines E hspec m hs bf be bh of oe oh N v A I hv w W
  refine ⟨m', hl, fun w' W' => ?_, ?_⟩
  · obtain rfl := block_unique W W'
    exact ⟨hmap, hblock⟩
  have := blocks_mono (Nat.le_of_lt A.N_lt)
  unfold fuelBound at hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + k := ⟨fuel - k, by omega⟩
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, hrun f, run_pure]

end Bzip2.Bridge.Fn.fallbackSort
