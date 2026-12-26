import fn.generateMTFValues.Spec

/-!
# `generateMTFValues` end to end: the specification's `encode` (L4)

`Bzip2.Proofs.Rle.MtfEncode.generateMtf_syms` proves the Oracle's symbols to be the
specification's `rle2Aux 0 (mtfIndices (usedOf inUse) bwt) ++ [EOB]`. When `inUse` marks exactly
the bytes of the column (the C's callers: `prepare_new_block` clears all 256 flags,
`bzlib.c:124`, and `ADD_CHAR_TO_BLOCK` sets the flag of each byte it stores, `bzlib.c:223-243`,
`bzlib.c:268-269`; the column is a permutation of the block once `ptr` is a permutation of
`0 .. nblock - 1`, as `BZ2_blockSort` leaves it), `usedOf inUse` is the specification's
`used` of the column (`usedOf_eq_used`), and the symbols are `Bzip2.Spec.MtfRle2.encode` of the
column. `generateMTFValues_encode` chains this with `generateMTFValues_refines`.
-/

namespace Bzip2.Bridge.Fn.generateMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Mtf (generateMtf)
open Bzip2.Proofs.Rle.MtfEncode (usedOf generateMtf_syms)

/-- The bytes marked in `inUse` are the specification's `used` bytes of `bs` when `inUse`
marks exactly the bytes of `bs`. -/
theorem usedOf_eq_used (inUse : Array Bool) (bs : List UInt8)
    (hiff : ∀ i < 256, inUse[i]! = true ↔ UInt8.ofNat i ∈ bs) :
    usedOf inUse = Bzip2.Spec.MtfRle2.used bs := by
  rw [usedOf, Bzip2.Spec.MtfRle2.used, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i hi
  have hi' : i < 256 := List.mem_range.1 hi
  simp only [Function.comp_apply, Bzip2.Spec.MtfRle2.inUse]
  by_cases h : inUse[i]! = true
  · rw [h]; exact (decide_eq_true ((hiff i hi').1 h)).symm
  · rw [Bool.not_eq_true] at h
    rw [h]
    exact (decide_eq_false fun hm => by simp [(hiff i hi').2 hm] at h).symm

/-- **L4: `generateMTFValues` computes the specification's `encode` of the column**
(`compress.c:119-231`, `Bzip2.Spec.MtfRle2.encode`). Under the hypotheses of
`generateMTFValues_refines`, and when every byte marked in `inUse` occurs in the column
`block[ptr[i] - 1]` (`hexact`), the run returns within `fuelBound` blocks and leaves `mtfv[0 ..
nMTF)` holding `encode` of the column, `nMTF` its length, `mtfFreq[x]` the count of each
`x < nInUse + 2` in it, every later byte of `arr1` and every other byte of the `EState` as
`generateMTFValues_refines` says, and `yy` dead. -/
theorem generateMTFValues_encode (E : Env) (hmm : makeMaps_e.Spec E (E.call "makeMaps_e"))
    (c : Ctx) (hs : StackRoom E c.m 272) (h : Hyps E c)
    (hexact : ∀ x < 256, c.u x ≠ 0 → ∃ i < c.n, (c.blk (jOf c i)).toNat = x) :
    ∃ k, k ≤ fuelBound ∧ ∃ Y P B, Y.size = 256 ∧
      PR c P (Bzip2.Spec.MtfRle2.encode (bwtOf c).data.toList) ∧
      SR c B (Bzip2.Spec.MtfRle2.encode (bwtOf c).data.toList).length
        (fun x => (Bzip2.Spec.MtfRle2.encode (bwtOf c).data.toList).count x) ∧
      At32 B (c.so + 124) (Bzip2.Spec.MtfRle2.nInUse (bwtOf c).data.toList) ∧
      ∀ fuel, (lifted E (fuel + k) (.mem c.sb (c.so : Int))).run c.m =
        .ok ((), killStack c.m.size (memA c Y P B)) := by
  have hin := inUse_bwtOf h
  have hiff : ∀ i < 256, (makeMaps_e.inUseOf c.u)[i]! = true ↔
      UInt8.ofNat i ∈ (bwtOf c).data.toList := by
    intro i hi
    constructor
    · intro hm
      rw [inUseOf_get _ _ hi] at hm
      obtain ⟨j, hj, hjx⟩ := hexact i hi (by simpa using hm)
      simp only [bwtOf, List.toList_toArray, List.mem_map, List.mem_range]
      refine ⟨j, hj, ?_⟩
      apply UInt8.toNat_inj.1
      rw [UInt8.toNat_ofBitVec, hjx, UInt8.toNat_ofNat_of_lt' (by change i < 256; omega)]
    · intro hm
      have := hin _ hm
      rwa [UInt8.toNat_ofNat_of_lt' (by change i < 256; omega)] at this
  have hu := usedOf_eq_used _ _ hiff
  have henc : symsOf c = Bzip2.Spec.MtfRle2.encode (bwtOf c).data.toList := by
    rw [symsOf, generateMtf_syms _ _ hin, hu]
    rfl
  have hN : N c = Bzip2.Spec.MtfRle2.nInUse (bwtOf c).data.toList := by
    rw [Bzip2.Spec.MtfRle2.nInUse, ← hu, N, R, (Bzip2.Proofs.Rle.MtfEncode.makeMaps_eq _).1]
  obtain ⟨k, hk, Y, P, B, hY, hP, hB, hnu, hrun⟩ := generateMTFValues_refines E hmm c hs h
  obtain ⟨hfreq, -⟩ := syms_facts h
  have hnu' : (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).nInUse = N c :=
    (generateMtf_eq (bwtOf c) (makeMaps_e.inUseOf c.u) hin).2.2
  have hlen : (generateMtf (bwtOf c) (makeMaps_e.inUseOf c.u)).syms.size =
      (symsOf c).length := by
    simp [symsOf]
  refine ⟨k, hk, Y, P, B, hY, henc ▸ hP, ?_, by rw [← hN, ← hnu']; exact hnu, hrun⟩
  refine ⟨hB.1, hB.2.1, henc ▸ hlen ▸ hB.2.2.1, fun x hx => ?_⟩
  show At32 B _ ((Bzip2.Spec.MtfRle2.encode (bwtOf c).data.toList).count x)
  rw [← henc, ← hfreq x hx]
  exact hB.2.2.2 x hx

end Bzip2.Bridge.Fn.generateMTFValues
