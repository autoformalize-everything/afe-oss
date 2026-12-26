import fn.fallbackQSort3.Loop

/-!
# `fallbackQSort3`: the run of the lifted function

`fallbackQSort3_refines`: a call `fallbackQSort3 (fmap, eclass, loSt, hiSt)`
(`blocksort.c:92-180`) returns, without undefined behaviour, for every bucket `[loSt, hiSt]` with
`0 ≤ loSt ≤ hiSt + 1` and `hiSt < 2 ^ 30`, and leaves in `fmap` exactly what the Oracle's
`quickSort` (`oracle/Bzip2/Oracle/Compress/FallbackSort.lean`) returns: for any arrays `p` and
`eclass` that the memory holds (`fallbackSimpleSort.Holds`; `fallbackSimpleSort.input_arrays` gives
them), the words `loSt .. hiSt` after the call are held by `quickSort p eclass loSt hiSt`, which is
a permutation of `p` that is `p` outside the bucket. Its only assumption about a callee is
`fallbackSimpleSort.Spec` (`fn/fallbackSimpleSort/Spec.lean`), whose preconditions it meets at every
call. `BZ2_bz__AssertH__fail` is never called: the stack depth stays at most 28 (`Inv.len`),
below the 99 of `blocksort.c:111`. When it returns, the memory is the caller's with the two stack
arrays dead (`killStack`, the `frame` of `lifted`) and the bytes of `fmap` changed only in the words
`loSt .. hiSt`, which still hold values below `N`.

`fallbackQSort3_run` is the same without the Oracle, and `fallbackQSort3_safe` in the form of an L1
statement.

The preconditions, and why `fallbackSort` (`blocksort.c:297`, its only caller) meets them:
* `StackRoom E m 832`: room for `stackLo` and `stackHi` (`Stack.lean`).
* `Hyps m bf be of oe hiSt N`: `fmap` and `eclass` are the starts of two different live objects,
  `fmap` writable with room for words `0 .. hiSt`, `eclass` with `N ≤ 2 ^ 31` defined words. They are
  `s->arr1` and `s->arr2` (`blocksort.c:1045`, `:1079`; `bzlib.c:177-178`), and `hiSt = r < nblock`.
* `Win of.bytes loSt hiSt N`: `fmap[loSt .. hiSt]` hold values below `N` (`fmap[k] = i` for each
  `i < nblock`, `blocksort.c:236-241`).
* `eclass` words below `2 ^ 31`: `eclass[k] = j` with `j < nblock` (`blocksort.c:267-271`, the store
  at `:270`). This keeps the `sub nsw` of `eclass[fmap[unLo]] - med` (`blocksort.c:138`, `:149`)
  from overflowing.
* `0 ≤ loSt ≤ hiSt + 1` and `hiSt < 2 ^ 30`: `fallbackSort` calls it with `0 ≤ l < r < nblock`, and
  `nblock` is below `nblockMAX = 100000 * blockSize100k - 19` with
  `blockSize100k <= 9` (`bzlib.c:194`, `:160`). `hiSt < 2 ^ 30` keeps `lo + hi`
  (`blocksort.c:129`) and `lo + unLo` (`blocksort.c:169`) from overflowing.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open fallbackSimpleSort (fm Win Out Hyps Holds)
open private quickSort from Bzip2.Oracle.Compress.FallbackSort

/-- Enough blocks of fuel for every bucket `fallbackQSort3_run` covers (`hiSt < 2 ^ 30`): the
loop runs at most `8 * phi + 2` blocks (`loop`), and `phi` starts at `s * s + 1` for the
`s = hiSt - loSt + 1 ≤ 2 ^ 30` words of the bucket. -/
def fuelBound : Nat := 8 * (2 ^ 30 * 2 ^ 30 + 1) + 3

/-- **The run of the lifted `fallbackQSort3`**: it returns, and leaves in `fmap` the words of the
Oracle's `quickSort`, a permutation of the old ones. -/
theorem fallbackQSort3_refines (E : Env)
    (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (m : Mem) (hs : StackRoom E m 832) (bf be : Nat) (of oe : Obj) (loSt hiSt : Int) (N : Nat)
    (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (h0 : 0 ≤ loSt) (hlo : loSt ≤ hiSt + 1) (h30 : hiSt < 2 ^ 30)
    (hw : Win of.bytes loSt hiSt N) :
    ∃ k L H bs', k ≤ fuelBound ∧ bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧
      Out of.bytes bs' loSt hiSt ∧
      (∀ p eclass, Holds of.bytes loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
        Holds bs' loSt hiSt (quickSort p eclass loSt.toNat hiSt.toNat) ∧
          (quickSort p eclass loSt.toNat hiSt.toNat).Perm p ∧
          ∀ x : Nat, ((x : Int) < loSt ∨ hiSt < x) →
            (quickSort p eclass loSt.toNat hiSt.toNat)[x]! = p[x]!) ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 loSt)
        (BitVec.ofInt 32 hiSt)).run m = .ok ((), killStack m.size (fm (stk E m L H) bf of bs')) := by
  have hI : Inv loSt hiSt (upd (fun _ => none) 0 (BitVec.ofInt 32 loSt).toNat)
      (upd (fun _ => none) 0 (BitVec.ofInt 32 hiSt).toNat) (fun _ => (loSt, hiSt)) 1 :=
    ⟨by omega, fun i hi => by obtain rfl : i = 0 := by omega
                              simp [upd],
      fun i hi => by obtain rfl : i = 0 := by omega
                     simp [upd],
      fun _ _ => le_refl _, fun _ _ => hlo, fun _ _ => le_refl _,
      fun i hi => by obtain rfl : i = 0 := by omega
                     simp [sz]⟩
  have hout : Out of.bytes of.bytes loSt hiSt := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨k, L, H, bs', r1, r2, r3, rx, hk, hrun⟩ :=
    loop h he hspec hs loSt h0 h30 _ 1 _ _ _ of.bytes 0 rfl hI rfl hw hout
  have hkb : k + 1 ≤ fuelBound := by
    have hp : phi (fun _ => (loSt, hiSt)) 1 =
        (sz (loSt, hiSt)).toNat * (sz (loSt, hiSt)).toNat + 1 := by simp [phi]
    have hsz : (sz (loSt, hiSt)).toNat ≤ 2 ^ 30 := by simp only [sz]; omega
    have := Nat.mul_le_mul hsz hsz
    unfold fuelBound
    omega
  have hx : ∀ p eclass, Holds of.bytes loSt hiSt p → Holds oe.bytes 0 (N - 1 : Int) eclass →
      Holds bs' loSt hiSt (quickSort p eclass loSt.toNat hiSt.toNat) ∧
        (quickSort p eclass loSt.toNat hiSt.toNat).Perm p ∧
        ∀ x : Nat, ((x : Int) < loSt ∨ hiSt < x) →
          (quickSort p eclass loSt.toNat hiSt.toNat)[x]! = p[x]! := by
    intro p eclass hp hke
    refine ⟨?_, quickSort_perm p eclass loSt hiSt h0 hlo hp.1⟩
    have hrest := rx p eclass hp hke
    rw [show (0 : BitVec 32).toNat = 0 from rfl] at hrest
    by_cases hlh : loSt ≤ hiSt
    · rw [quickSort_eq_qrun]
      simpa only [ostack, ent, ite_eq_left hlh, List.nil_append] using hrest
    · rw [quickSort_trivial _ _ _ _ (by omega)]
      simp only [ostack, ent, ite_eq_right hlh, List.append_nil, qrun_nil] at hrest
      exact hrest
  refine ⟨k + 1, L, H, bs', hkb, r1, r2, r3, hx, fun fuel => ?_⟩
  apply run_frame
  rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_step_succ, step,
    run_bb E m _ _ (BitVec.ofInt 32 loSt) (BitVec.ofInt 32 hiSt) hs]
  dsimp only
  rw [← fallbackSimpleSort.fm_self (stk_hyps h E _ _),
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
  exact hrun fuel

/-- The size, index bound and frame guarantees alone. -/
theorem fallbackQSort3_run (E : Env)
    (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (m : Mem) (hs : StackRoom E m 832) (bf be : Nat) (of oe : Obj) (loSt hiSt : Int) (N : Nat)
    (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (h0 : 0 ≤ loSt) (hlo : loSt ≤ hiSt + 1) (h30 : hiSt < 2 ^ 30)
    (hw : Win of.bytes loSt hiSt N) :
    ∃ k L H bs', k ≤ fuelBound ∧ bs'.size = of.bytes.size ∧ Win bs' loSt hiSt N ∧
      Out of.bytes bs' loSt hiSt ∧
      ∀ fuel, (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 loSt)
        (BitVec.ofInt 32 hiSt)).run m = .ok ((), killStack m.size (fm (stk E m L H) bf of bs')) := by
  obtain ⟨k, L, H, bs', hk, hs', hw', ho', -, hrun⟩ :=
    fallbackQSort3_refines E hspec m hs bf be of oe loSt hiSt N h he h0 hlo h30 hw
  exact ⟨k, L, H, bs', hk, hs', hw', ho', hrun⟩

/-- **L1: `fallbackQSort3` has no undefined behaviour and returns**, under the preconditions of
`fallbackQSort3_run`, with `fallbackSimpleSort.Spec` as its only assumption about a callee. -/
theorem fallbackQSort3_safe (E : Env)
    (hspec : fallbackSimpleSort.Spec E (E.call "fallbackSimpleSort"))
    (m : Mem) (hs : StackRoom E m 832) (bf be : Nat) (of oe : Obj) (loSt hiSt : Int) (N : Nat)
    (h : Hyps m bf be of oe hiSt N)
    (he : ∀ x < N, ∀ c : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 c → c.toNat < 2 ^ 31)
    (h0 : 0 ≤ loSt) (hlo : loSt ≤ hiSt + 1) (h30 : hiSt < 2 ^ 30)
    (hw : Win of.bytes loSt hiSt N) :
    ∃ k, ∀ fuel, ∃ r m', (lifted E (fuel + k) (.mem bf 0) (.mem be 0) (BitVec.ofInt 32 loSt)
        (BitVec.ofInt 32 hiSt)).run m = .ok (r, m') := by
  obtain ⟨k, L, H, bs', -, -, -, -, hrun⟩ :=
    fallbackQSort3_run E hspec m hs bf be of oe loSt hiSt N h he h0 hlo h30 hw
  exact ⟨k, fun fuel => ⟨(), _, hrun fuel⟩⟩

end Bzip2.Bridge.Fn.fallbackQSort3
