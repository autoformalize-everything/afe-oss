import fn.fallbackSimpleSort.Proof

/-!
# What a caller may assume of `fallbackSimpleSort`

The library calls `fallbackSimpleSort (fmap, eclass, lo, hi)` only from `fallbackQSort3`
(`blocksort.c:115`), on a popped range with `hi - lo < 10`, which may be empty (`hi = lo - 1`:
`n = lo - 1` or `m = hi + 1`, `blocksort.c:169-178`).
`fmap` and `eclass` are `fallbackSort`'s, the starts of
`s->arr1` and `s->arr2`; `fmap` holds indices below `nblock`, and the loop of
`blocksort.c:267-271` sets `eclass[k]` for each of them.

`Spec E call` says what `E.call "fallbackSimpleSort"` must do on such a call: from a memory that
meets `Hyps` (`Words.lean`) and in which `fmap[lo..hi]` holds values below `N` (`Win`), it
returns, and the memory it leaves differs only in the bytes of `fmap[lo..hi]`, which still hold
values below `N`. For every pair of arrays representing the input words (`Holds`), the
output words agree with the Oracle's `simpleSort` when `hi` is nonnegative. The empty
range leaves the object unchanged even when `hi = -1`. The representations exist by
`input_arrays` and are quantified in the postcondition.

`entry_spec`: the lifted `entry` meets `Spec` with `fuelBound` blocks of fuel or more.
-/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge
open private simpleSort from Bzip2.Oracle.Compress.FallbackSort

/-- What a caller may assume of `E.call "fallbackSimpleSort"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (bf be : Nat) (of oe : Obj) (lo hi : Int) (N : Nat), StackRoom E m 0 →
    Hyps m bf be of oe hi N → 0 ≤ lo → lo ≤ hi + 1 → hi + 4 < 2 ^ 31 → Win of.bytes lo hi N →
    ∃ bs', bs'.size = of.bytes.size ∧ Win bs' lo hi N ∧ Out of.bytes bs' lo hi ∧
      (hi < lo → bs' = of.bytes) ∧
      (0 ≤ hi → ∀ p eclass, Holds of.bytes lo hi p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Holds bs' lo hi (simpleSort p eclass lo.toNat hi.toNat)) ∧
      (call [.ptr (.mem bf 0), .ptr (.mem be 0), .int 32 (BitVec.ofInt 32 lo),
        .int 32 (BitVec.ofInt 32 hi)]).run m = .ok (.void, fm m bf of bs')

/-- Enough fuel for every range `fallbackSimpleSort_run` covers (`0 ≤ lo`, `hi < 2 ^ 31`). -/
def fuelBound : Nat := blocks (2 ^ 31)

theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b := by
  unfold blocks
  have := Nat.mul_le_mul h (show 3 * a + 4 ≤ 3 * b + 4 by omega)
  omega

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel or more. -/
theorem entry_spec (E : Env) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  intro m bf be of oe lo hi N hs h h0 hlo hhi hw
  obtain ⟨k, bs', hk, hs', hw', ho', hempty, hexact, hrun⟩ :=
    fallbackSimpleSort_refines E m hs bf be of oe lo hi N h h0 hlo hhi hw
  have hk' : k ≤ fuel := by
    have := blocks_mono (show (hi - lo + 1).toNat ≤ 2 ^ 31 by omega)
    unfold fuelBound at hfuel
    omega
  refine ⟨bs', hs', hw', ho', hempty, hexact, ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + k := ⟨fuel - k, by omega⟩
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, hrun f, run_pure]

end Bzip2.Bridge.Fn.fallbackSimpleSort
