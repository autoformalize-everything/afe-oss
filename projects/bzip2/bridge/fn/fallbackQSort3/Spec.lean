import fn.fallbackQSort3.Safe

/-!
# What a caller may assume of `fallbackQSort3`

The library calls `fallbackQSort3 (fmap, eclass, l, r)` only from `fallbackSort`
(`blocksort.c:297`), on a bucket `[l, r]` with `0 ≤ l < r < nblock`. `fmap` and `eclass` are the
starts of `s->arr1` and `s->arr2` (`blocksort.c:1079`, `bzlib.c:177-178`).

`Spec E call` says what `E.call "fallbackQSort3"` must do on such a call: from a memory with room
for its two stack arrays (`StackRoom E m 832`) that meets `Hyps` (`fn/fallbackSimpleSort/Words.lean`),
in which every `eclass` word below `N` is below `2 ^ 31` and `fmap[loSt .. hiSt]` hold values below
`N` (`Win`), it returns. The memory it leaves is the caller's `m` with `fmap`'s bytes replaced by
`bs'` (`fm`), then its two stack arrays `stackLo` and `stackHi` (`stk`), dead (`killStack m.size`).
`bs'` has `fmap`'s size, its words `loSt .. hiSt` still hold values below `N` (`Win`), and every
other byte is as before (`Out`). For every pair of arrays `p`, `eclass` that the memory holds
(`fallbackSimpleSort.Holds`), the words `loSt .. hiSt` of `bs'` are exactly those of the Oracle's
`quickSort p eclass loSt hiSt`, which is a permutation of `p` and is `p` outside `loSt .. hiSt`.
Such arrays exist, by `fallbackSimpleSort.input_arrays`.

The preconditions are those of `fallbackQSort3_refines` (`Safe.lean`); its module doc says why
`fallbackSort` meets each.

`entry_spec`: the lifted `entry` meets `Spec` with `fuelBound` blocks of fuel or more.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open fallbackSimpleSort (fm Win Out Hyps Holds)
open private quickSort from Bzip2.Oracle.Compress.FallbackSort

/-- What a caller may assume of `E.call "fallbackQSort3"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ (m : Mem) (bf be : Nat) (of oe : Obj) (loSt hiSt : Int) (N : Nat), StackRoom E m 832 →
    Hyps m bf be of oe hiSt N →
    (∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31) →
    0 ≤ loSt → loSt ≤ hiSt + 1 → hiSt < 2 ^ 30 → Win of.bytes loSt hiSt N →
    ∃ L H bs', bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧ Out of.bytes bs' loSt hiSt ∧
      (∀ p eclass, Holds of.bytes loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Holds bs' loSt hiSt (quickSort p eclass loSt.toNat hiSt.toNat) ∧
          (quickSort p eclass loSt.toNat hiSt.toNat).Perm p ∧
          ∀ x : Nat, ((x : Int) < loSt ∨ hiSt < x) →
            (quickSort p eclass loSt.toNat hiSt.toNat)[x]! = p[x]!) ∧
      (call [.ptr (.mem bf 0), .ptr (.mem be 0), .int 32 (BitVec.ofInt 32 loSt),
        .int 32 (BitVec.ofInt 32 hiSt)]).run m =
        .ok (.void, killStack m.size (fm (stk E m L H) bf of bs'))

/-- **`entry` meets `Spec`**, given `fuelBound` blocks of fuel or more, with
`fallbackSimpleSort.Spec` as the only assumption about a callee. -/
theorem entry_spec (E : Env) (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) : Spec E (entry E fuel) := by
  intro m bf be of oe loSt hiSt N hs h he h0 hlo h30 hw
  obtain ⟨k, L, H, bs', hk, hs', hw', ho', hexact, hrun⟩ :=
    fallbackQSort3_refines E hspec m hs bf be of oe loSt hiSt N h he h0 hlo h30 hw
  refine ⟨L, H, bs', hs', hw', ho', hexact, ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + k := ⟨fuel - k, by omega⟩
  simp only [entry, Val.asPtr, Val.asInt, ↓reduceDIte, pure_bind, run_bind, hrun f, run_pure]

end Bzip2.Bridge.Fn.fallbackQSort3
