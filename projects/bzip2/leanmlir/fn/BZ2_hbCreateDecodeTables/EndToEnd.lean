import BZ2_hbCreateDecodeTables.Refines

/-!
# `BZ2_hbCreateDecodeTables` builds the Spec's decoding tables (L4)

`hbCreateDecodeTables_refines` (L2) chained with the project's `Oracle ⊑ Spec` theorem
`Bzip2.Proofs.Huffman.DecodeTables.tablesOf_eq_spec`: called as `BZ2_decompress` calls it
(`decompress.c:339-352`), with `minLen` and `maxLen` the least and greatest of the `alphaSize`
lengths, each in `1..20` (`decompress.c:327`), the imported function leaves in `limit[0..23)`,
`base[0..23)` and `perm[0..alphaSize)` the Oracle's `createDecodeTables`, which are the Spec's
`Huffman.limit`, `Huffman.base` and `Huffman.perm`.

With those `minLen` and `maxLen` every symbol's length is in `minLen..maxLen`, so the C writes
all of `perm[0..alphaSize)` (`nPerm = alphaSize`, `nPerm_full`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables

/-- With `minLen` and `maxLen` bounds of every length, every symbol has an entry in `perm`. -/
theorem nPerm_full (L : Array UInt8) (mn mx : Nat)
    (h : ∀ j < L.size, mn ≤ L[j]!.toNat ∧ L[j]!.toNat ≤ mx) : nPerm L mn mx = L.size := by
  unfold nPerm
  rw [List.filter_eq_self.mpr, List.length_range]
  intro j hj
  simpa using h j (List.mem_range.mp hj)

/-- **End to end.** Let `length` point at the `alphaSize` bytes `L` (`0 < alphaSize ≤ 258`, each
length in `1..20`), `minLen` and `maxLen` be the least and greatest of them (the Spec's
`Huffman.minLen`/`maxLen` of the lengths, as `BZ2_decompress` computes them), and `limit`,
`base` and `perm` point at 23, 23 and `alphaSize` words, every region inside a live block, below
`2^64`, and no two overlapping (they may share a block). Then the imported function returns,
without UB, a memory `s'` in which:
* nothing outside `limit[0..23)`, `base[0..23)` and `perm[0..alphaSize)` has changed;
* those hold, as `Int32`s, the Oracle's `createDecodeTables L minLen maxLen`;
* and so the Spec's tables: `limit[n]` and `base[n]` (`n < 23`) are `Huffman.limit` and
  `Huffman.base` of the lengths, and `perm[0..alphaSize)` is `Huffman.perm`, which has exactly
  `alphaSize` entries. -/
theorem hbCreateDecodeTables_spec (X : Env) (s : GlobalState) (limit base perm len : Pointer)
    (L : Array UInt8) (hne : 0 < L.size) (ha : L.size ≤ 258)
    (hlegal : ∀ j < L.size, 1 ≤ L[j]!.toNat ∧ L[j]!.toNat ≤ 20)
    (hlen : Bytes s len L) (hlen64 : len.offset.toNat + L.size ≤ 2 ^ 64)
    (hlimit : Live s limit (4 * 23)) (hlimit64 : limit.offset.toNat + 4 * 23 ≤ 2 ^ 64)
    (hbase : Live s base (4 * 23)) (hbase64 : base.offset.toNat + 4 * 23 ≤ 2 ^ 64)
    (hperm : Live s perm (4 * L.size)) (hperm64 : perm.offset.toNat + 4 * L.size ≤ 2 ^ 64)
    (dLB : Apart limit (4 * 23) base (4 * 23)) (dLP : Apart limit (4 * 23) perm (4 * L.size))
    (dBP : Apart base (4 * 23) perm (4 * L.size))
    (dNL : Apart len L.size limit (4 * 23)) (dNB : Apart len L.size base (4 * 23))
    (dNP : Apart len L.size perm (4 * L.size)) :
    ∃ s', (sem X (args limit base perm len (Bzip2.Spec.Huffman.minLen (lensOf L))
        (Bzip2.Spec.Huffman.maxLen (lensOf L)) L.size) : StateT GlobalState PoisonOr _) s =
        .value (.nil, s') ∧
      Frame s s' (Written limit base perm L.size) ∧
      -- the Oracle's tables
      Words s' limit 23 (createDecodeTables L (Bzip2.Spec.Huffman.minLen (lensOf L))
        (Bzip2.Spec.Huffman.maxLen (lensOf L))).limit ∧
      Words s' base 23 (createDecodeTables L (Bzip2.Spec.Huffman.minLen (lensOf L))
        (Bzip2.Spec.Huffman.maxLen (lensOf L))).base ∧
      (∀ k < L.size, Bits s' perm.id (8 * (perm.offset.toNat + 4 * k)) 32
        (BitVec.ofNat 32 (createDecodeTables L (Bzip2.Spec.Huffman.minLen (lensOf L))
          (Bzip2.Spec.Huffman.maxLen (lensOf L))).perm[k]!)) ∧
      -- the Spec's tables
      (∀ n < 23, Bits s' limit.id (8 * (limit.offset.toNat + 4 * n)) 32
        (BitVec.ofInt 32 (Bzip2.Spec.Huffman.limit (lensOf L) n))) ∧
      (∀ n < 23, Bits s' base.id (8 * (base.offset.toNat + 4 * n)) 32
        (BitVec.ofInt 32 (Bzip2.Spec.Huffman.base (lensOf L) n))) ∧
      (Bzip2.Spec.Huffman.perm (lensOf L)).length = L.size ∧
      ∀ k < L.size, Bits s' perm.id (8 * (perm.offset.toNat + 4 * k)) 32
        (BitVec.ofNat 32 ((Bzip2.Spec.Huffman.perm (lensOf L)).getD k 0)) := by
  have hlegal' : ∀ x ∈ lensOf L, 1 ≤ x ∧ x ≤ 20 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_lensOf hx
    exact hlegal j hj
  have hne' : lensOf L ≠ [] := by
    intro h
    have := lensOf_length L
    rw [h, List.length_nil] at this
    omega
  obtain ⟨h1, h2, h3, h4⟩ := minLen_maxLen (lensOf L) hne' hlegal'
  have hin : ∀ j < L.size, Bzip2.Spec.Huffman.minLen (lensOf L) ≤ L[j]!.toNat ∧
      L[j]!.toNat ≤ Bzip2.Spec.Huffman.maxLen (lensOf L) := by
    intro j hj
    apply h4
    unfold lensOf
    rw [getElem!_pos L j hj]
    exact List.mem_map.mpr ⟨L[j], Array.getElem_mem_toList hj, rfl⟩
  have hnP := nPerm_full L _ _ hin
  have hpl : (Bzip2.Spec.Huffman.perm (lensOf L)).length = L.size := by
    rw [perm_length (lensOf L) hne' hlegal', lensOf_length]
  have hT := tablesOf_eq_spec L hne ha hlegal'
  have hTab : tablesOf L = createDecodeTables L (Bzip2.Spec.Huffman.minLen (lensOf L))
      (Bzip2.Spec.Huffman.maxLen (lensOf L)) := by
    unfold tablesOf
    rw [minLenOf_eq, maxLenOf_eq]
  rw [hTab] at hT
  obtain ⟨-, hTl, hTb, -, hTp⟩ := hT
  obtain ⟨s', hrun, hF, hWl, hWb, hP⟩ :=
    hbCreateDecodeTables_refines X s limit base perm len (Bzip2.Spec.Huffman.minLen (lensOf L))
      (Bzip2.Spec.Huffman.maxLen (lensOf L)) L ha (fun j hj => by have := hlegal j hj; omega)
      (by omega) (by omega) (fun _ => by omega) hlen hlen64 hlimit hlimit64 hbase hbase64
      (by rw [hnP]; exact hperm) (by rw [hnP]; exact hperm64) dLB (by rw [hnP]; exact dLP)
      (by rw [hnP]; exact dBP) dNL dNB (by rw [hnP]; exact dNP)
  rw [hnP] at hF hP
  refine ⟨s', hrun, hF, hWl, hWb, hP, fun n hn => ?_, fun n hn => ?_, hpl, fun k hk => ?_⟩
  · have h := hWl n hn
    rwa [hTl n] at h
  · have h := hWb n hn
    rwa [hTb n hn] at h
  · have h := hP k hk
    rwa [hTp k (by rw [hpl]; exact hk)] at h

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables
