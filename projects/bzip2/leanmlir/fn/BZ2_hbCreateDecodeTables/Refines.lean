import BZ2_hbCreateDecodeTables.Loops

/-!
# `BZ2_hbCreateDecodeTables` refines the Oracle's `createDecodeTables` (L2)

`hbCreateDecodeTables_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run
by the track's CFG semantics: on any memory where `limit`, `base`, `perm` and `length` point at
live regions that do not overlap, with the bounds of the theorem on the lengths, `alphaSize`,
`minLen` and `maxLen`, the run has no UB and returns (`sem` is UB on a run that never
returns), changes no bit outside `limit[0..23)`, `base[0..23)` and `perm[0..nPerm)`, and leaves
there the `limit`, `base` and `perm` of the Oracle's
`Bzip2.Oracle.Decompress.Huffman.createDecodeTables` of the `alphaSize` lengths at `length`.

`perm` past `nPerm` (the number of symbols whose length is in `minLen..maxLen`) is not written:
the C leaves those entries as they were and the Oracle's array has 0 there.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables Bzip2.Proofs.Huffman.Loops

/-- The arguments `(limit, base, perm, length, minLen, maxLen, alphaSize)`: four pointers and
three `Int32`s. -/
def args (limit base perm len : Pointer) (mn mx a : Nat) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from .value limit) ::ₕ (show SLLVM.Ptr from .value base) ::ₕ
  (show SLLVM.Ptr from .value perm) ::ₕ (show SLLVM.Ptr from .value len) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 mn)) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 mx)) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 a)) ::ₕ .nil

/-- At node 21 (`ret`) the run returns, with no UB. -/
theorem runFuel_ret (env : Env) (m : Nat) (st : St) (s : GlobalState) :
    (fn.runFuel env (m + 1) 21 st : StateT GlobalState PoisonOr _) s = .value (some .nil, s) := by
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq, step21]
  rfl

theorem v32_nat (n : Nat) : v32 (n : Int) = PoisonOr.value (BitVec.ofNat 32 n) := by
  simp only [v32, BitVec.ofInt_natCast]

/-- No pass of the fix-up loop: `base` as it was. -/
theorem fixAt_zero (Lim B : Array Int) (mn : Nat) : fixAt Lim B mn 0 = B := rfl

/-- **`BZ2_hbCreateDecodeTables` computes the Oracle's `createDecodeTables`.**

Let `length` point at the `alphaSize` bytes `L` (each at most 21, `alphaSize ≤ 258`), `minLen`
and `maxLen` be non-negative `Int32`s with `minLen + 1` not overflowing and `maxLen ≤ 21` when
`minLen ≤ maxLen`, and `limit`, `base` and `perm` point at 23, 23 and `nPerm L minLen maxLen`
words, every region inside a live block, below `2^64`, and no two overlapping (they may share a
block). Then the imported function returns, without UB, a memory `s'` in which:
* nothing outside `limit[0..23)`, `base[0..23)` and `perm[0..nPerm)` has changed (`Frame`: the
  same allocator and blocks, live ones with the same length and bits);
* `limit[0..23)` and `base[0..23)` hold, as `Int32`s, the Oracle's `limit` and `base` of
  `createDecodeTables L minLen maxLen`;
* `perm[0..nPerm)` holds the Oracle's `perm[0..nPerm)`. -/
theorem hbCreateDecodeTables_refines (X : Env) (s : GlobalState) (limit base perm len : Pointer)
    (mn mx : Nat) (L : Array UInt8)
    (ha : L.size ≤ 258) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21)
    (hmn : mn + 1 < 2 ^ 31) (hmx : mx < 2 ^ 31) (hmx21 : mn ≤ mx → mx ≤ 21)
    (hlen : Bytes s len L) (hlen64 : len.offset.toNat + L.size ≤ 2 ^ 64)
    (hlimit : Live s limit (4 * 23)) (hlimit64 : limit.offset.toNat + 4 * 23 ≤ 2 ^ 64)
    (hbase : Live s base (4 * 23)) (hbase64 : base.offset.toNat + 4 * 23 ≤ 2 ^ 64)
    (hperm : Live s perm (4 * nPerm L mn mx))
    (hperm64 : perm.offset.toNat + 4 * nPerm L mn mx ≤ 2 ^ 64)
    (dLB : Apart limit (4 * 23) base (4 * 23))
    (dLP : Apart limit (4 * 23) perm (4 * nPerm L mn mx))
    (dBP : Apart base (4 * 23) perm (4 * nPerm L mn mx))
    (dNL : Apart len L.size limit (4 * 23)) (dNB : Apart len L.size base (4 * 23))
    (dNP : Apart len L.size perm (4 * nPerm L mn mx)) :
    ∃ s', (sem X (args limit base perm len mn mx L.size) : StateT GlobalState PoisonOr _) s =
        .value (.nil, s') ∧
      Frame s s' (Written limit base perm (nPerm L mn mx)) ∧
      Words s' limit 23 (createDecodeTables L mn mx).limit ∧
      Words s' base 23 (createDecodeTables L mn mx).base ∧
      ∀ k < nPerm L mn mx, Bits s' perm.id (8 * (perm.offset.toNat + 4 * k)) 32
        (BitVec.ofNat 32 (createDecodeTables L mn mx).perm[k]!) := by
  have K : Call s limit base perm len mn mx L := ⟨ha, hL, hmn, hmx, hmx21, hlen, hlen64, hlimit,
    hlimit64, hbase, hbase64, hperm, hperm64, dLB, dLP, dBP, dNL, dNB, dNP⟩
  -- the entry state: the arguments in slots 0 to 6
  have hA0 : Args (fn.init (env X) (args limit base perm len mn mx L.size)) limit base perm len mn mx
      L.size := ⟨rfl, rfl, rfl, rfl, (v32_nat mn).symm, (v32_nat mx).symm, (v32_nat L.size).symm⟩
  -- `huffman.c:180-183`: `perm`
  obtain ⟨st1, s1, hR1, hA1, h121, hF1, hB1, hS1⟩ := perm_phase (X := X) K _ hA0
  -- `huffman.c:185`: `base[0..23) = 0`
  obtain ⟨st2, s2, hR2, hA2, h122, hF2, hB2, hS2, hZ2⟩ :=
    zero_base (X := X) K st1 s1 hA1 h121 hF1 hB1 hS1 23 le_rfl
  have e7 := step7_ge (env X) st2 s2 23 le_rfl (by norm_num) h122
  -- `huffman.c:186`: the counts
  obtain ⟨st4, s4, hR4, hA4, h134, hF4, hB4, hS4, hW4⟩ :=
    count_loop (X := X) K (Function.update st2 13 (v32 0)) s2 (hA2.update (by omega) _) (by simp)
      hF2 hB2 hS2 (fun k hk => by
        have : (cntAt L 0)[k]! = 0 := by simp [cntAt, maxCodeLen, hk]
        rw [this]; exact hZ2 k hk) L.size le_rfl
  have e9 := step9_ge (env X) st4 s4 L.size L.size (by omega) (by omega) hA4.a h134 le_rfl
  -- `huffman.c:188`: the prefix sums
  obtain ⟨st6, s6, hR6, hA6, h146, hF6, hS6, hW6⟩ :=
    sum_loop (X := X) K (Function.update st4 14 (v32 1)) s4 (hA4.update (by omega) _) (by simp)
      hF4 hS4 hW4 22 le_rfl
  have e11 := step11_ge (env X) st6 s6 23 le_rfl (by norm_num) h146
  rw [sumAt_full] at hW6
  -- `huffman.c:190`: `limit[0..23) = 0`
  obtain ⟨st8, s8, hR8, hA8, h158, hF8, hS8, hWb8, hZ8⟩ :=
    zero_limit (X := X) K (Function.update st6 15 (v32 0)) s6 (hA6.update (by omega) _) (by simp)
      hF6 hS6 _ hW6 23 le_rfl
  have e13 := step13_ge (env X) st8 s8 23 le_rfl (by norm_num) h158
  have hA9 : Args (Function.update (Function.update st8 16 (st8 4)) 17 (v32 0)) limit base perm
      len mn mx L.size := (hA8.update (by omega) _).update (by omega) _
  -- `huffman.c:191-197`: `limit`
  obtain ⟨st10, s10, hR10, hA10, h1610, hF10, hS10, hWb10, hWl10, hgt10, h3110⟩ :
      ∃ st10 s10, Steps X 15 (Function.update (Function.update st8 16 (st8 4)) 17 (v32 0)) s8 15
        st10 s10 ∧ Args st10 limit base perm len mn mx L.size ∧
        st10 16 = v32 (max mn (mx + 1) : Nat) ∧
        Frame s s10 (Written limit base perm (nPerm L mn mx)) ∧ Syms s10 perm (permList L mn mx) ∧
        Words s10 base 23 (sumLoop (countLoop L)) ∧
        Words s10 limit 23 (limitLoop (sumLoop (countLoop L)) mn mx).1 ∧
        mx < max mn (mx + 1) ∧ max mn (mx + 1) < 2 ^ 31 := by
    have hWl : Words s8 limit 23 (limAt (sumLoop (countLoop L)) mn 0).1 := fun k hk => by
      have : (limAt (sumLoop (countLoop L)) mn 0).1[k]! = 0 := by
        simp [limAt, maxCodeLen, hk]
      rw [this]; exact hZ8 k hk
    by_cases hle : mn ≤ mx
    · have := hmx21 hle
      obtain ⟨st10, s10, hR, hA', h16', -, hF', hS', hWb', hWl'⟩ :=
        limit_loop (X := X) K hle _ s8 hA9 (by simp [hA8.mn]) (by simp) hF8 hS8 hWb8 hWl
          (mx + 1 - mn) le_rfl
      rw [limAt_full] at hWl'
      exact ⟨st10, s10, hR, hA', by rw [h16', max_eq_right (by omega)]; congr 2; omega, hF', hS',
        hWb', hWl', by omega, by omega⟩
    · refine ⟨_, s8, Steps.refl _ _ _, hA9, by simp [hA8.mn, max_eq_left (show mx + 1 ≤ mn by
        omega)], hF8, hS8, hWb8, ?_, by omega, by omega⟩
      rw [← limAt_full, show mx + 1 - mn = 0 by omega]
      exact hWl
  have e15 := step15_gt (env X) st10 s10 mx (max mn (mx + 1)) hmx h3110 hA10.mx h1610 hgt10
  have e17 := step17 (env X) st10 s10 mn hmn hA10.mn
  -- `huffman.c:198-199`: the fix-up of `base`
  obtain ⟨st12, s12, hR12, hA12, h1812, hF12, hS12, hWl12, hWb12, hgt12, h3112⟩ :
      ∃ st12 s12, Steps X 18 (Function.update st10 18 (v32 (mn + 1 : Nat))) s10 18 st12 s12 ∧
        Args st12 limit base perm len mn mx L.size ∧
        st12 18 = v32 (max (mn + 1) (mx + 1) : Nat) ∧
        Frame s s12 (Written limit base perm (nPerm L mn mx)) ∧ Syms s12 perm (permList L mn mx) ∧
        Words s12 limit 23 (limitLoop (sumLoop (countLoop L)) mn mx).1 ∧
        Words s12 base 23 (fixLoop (limitLoop (sumLoop (countLoop L)) mn mx).1
          (sumLoop (countLoop L)) mn mx) ∧
        mx < max (mn + 1) (mx + 1) ∧ max (mn + 1) (mx + 1) < 2 ^ 31 := by
    by_cases hle : mn + 1 ≤ mx
    · have := hmx21 (by omega)
      obtain ⟨st12, s12, hR, hA', h18', hF', hS', hWl', hWb'⟩ :=
        fix_loop (X := X) K hle (Function.update st10 18 (v32 (mn + 1 : Nat))) s10
          (hA10.update (by omega) _) (by simp) hF10 hS10 hWl10 (by rw [fixAt_zero]; exact hWb10)
          (mx - mn) le_rfl
      rw [show mx - mn = mx + 1 - (mn + 1) by omega, fixAt_full] at hWb'
      exact ⟨st12, s12, hR, hA', by rw [h18', max_eq_right (by omega)]; congr 2; omega, hF', hS',
        hWl', hWb', by omega, by omega⟩
    · refine ⟨_, s10, Steps.refl _ _ _, hA10.update (by omega) _, by
        simp [max_eq_left (show mx + 1 ≤ mn + 1 by omega)], hF10, hS10, hWl10, ?_, by omega,
        by omega⟩
      rw [← fixAt_full, show mx + 1 - (mn + 1) = 0 by omega, fixAt_zero]
      exact hWb10
  have e18 := step18_gt (env X) st12 s12 mx (max (mn + 1) (mx + 1)) hmx h3112 hA12.mx h1812 hgt12
  have e20 := step20 (env X) st12 s12
  -- the whole run
  obtain ⟨n, hn⟩ := hR1.trans (hR2.trans ((Steps.of_step e7).trans (hR4.trans
    ((Steps.of_step e9).trans (hR6.trans ((Steps.of_step e11).trans (hR8.trans
    ((Steps.of_step e13).trans (hR10.trans ((Steps.of_step e15).trans ((Steps.of_step e17).trans
    (hR12.trans ((Steps.of_step e18).trans (Steps.of_step e20))))))))))))))
  have hT := createDecodeTables_eq L mn mx
  refine ⟨s12, ?_, hF12, ?_, ?_, ?_⟩
  · apply Fn.run_of_runFuel (env X) fn _ s s12 (n + 1) .nil
    rw [hn 1]
    exact runFuel_ret (env X) 0 _ s12
  · rw [hT]; exact hWl12
  · rw [hT]; exact hWb12
  · intro k hk
    rw [hT]
    have h := hS12 k (by rw [permList_length]; exact hk)
    rw [BitVec.ofInt_natCast] at h
    simp only
    rw [permLoop_get L mn mx ha k hk]
    exact h

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables
