import BZ2_hbAssignCodes.Refines
import Bzip2.Proofs.Huffman.Codes

/-!
# `BZ2_hbAssignCodes` assigns the Spec's codes (L4)

`hbAssignCodes_refines` (L2) chained with the project's `Oracle ⊑ Spec` theorem
`Bzip2.Proofs.Huffman.Codes.assignCodes_eq_spec`: called as `sendMTFValues` calls it
(`compress.c:481-491`), with `minLen` and `maxLen` the least and greatest of the `alphaSize`
lengths, the imported function leaves in `code[0..alphaSize)` the Oracle's `assignCodes`, which is
the Spec's canonical code `Bzip2.Spec.Huffman.code` of each symbol.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes

open LeanMLIR Bzip2LeanMLIR.CFG

/-- **End to end.** With the memory hypotheses of `hbAssignCodes_refines`, `alphaSize ≤ 258`,
`minLen` and `maxLen` the least and greatest of the lengths `length[0..alphaSize)` (32 and 0 when
there are none; `compress.c:482-487`) and `maxLen ≤ 20`, the imported function returns without
UB, changes only `code[0..alphaSize)`, and leaves there the Oracle's `assignCodes`, which is the
Spec's `Huffman.code` of each symbol. -/
theorem hbAssignCodes_spec (X : Env) (s : GlobalState) (code len : Pointer) (a : Nat)
    {ncb nlb : Nat} {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)}
    (hc : s.mem.mem[code.id]? = some (.live ⟨ncb, C⟩))
    (hl : s.mem.mem[len.id]? = some (.live ⟨nlb, Lb⟩))
    (hcb : code.offset.toNat + 4 * a ≤ ncb) (hc64 : code.offset.toNat + 4 * a ≤ 2 ^ 64)
    (hlb : len.offset.toNat + a ≤ nlb) (hl64 : len.offset.toNat + a ≤ 2 ^ 64)
    (hdisj : len.id ≠ code.id ∨ len.offset.toNat + a ≤ code.offset.toNat ∨
      code.offset.toNat + 4 * a ≤ len.offset.toNat)
    (ha : a ≤ 258) (hmx : (bytes Lb len.offset.toNat a).foldl max 0 ≤ 20) :
    ∃ s', (sem X (args code len ((bytes Lb len.offset.toNat a).foldl min 32)
        ((bytes Lb len.offset.toNat a).foldl max 0) a) : StateT GlobalState PoisonOr _) s =
        .value (.nil, s') ∧
      s'.alloc = s.alloc ∧ (∀ id, id ≠ code.id → s'.mem.mem[id]? = s.mem.mem[id]?) ∧
      ∃ B : BitVec (8 * ncb), s'.mem.mem[code.id]? = some (.live ⟨ncb, B⟩) ∧
        words B code.offset.toNat a =
          Bzip2.Oracle.Compress.Huffman.assignCodes (bytes Lb len.offset.toNat a)
            ((bytes Lb len.offset.toNat a).foldl min 32)
            ((bytes Lb len.offset.toNat a).foldl max 0) ∧
        (words B code.offset.toNat a).toList =
          (List.range a).map (Bzip2.Spec.Huffman.code (bytes Lb len.offset.toNat a).toList) ∧
        ∀ k, (k < 8 * code.offset.toNat ∨ 8 * (code.offset.toNat + 4 * a) ≤ k) →
          B.getLsbD k = C.getLsbD k := by
  set L := bytes Lb len.offset.toNat a with hL
  have hLs : L.size = a := by simp [L, bytes]
  have hmin := Bzip2.Proofs.Huffman.DecodeTables.foldl_min_le L.toList 32
  have hmax := Bzip2.Proofs.Huffman.DecodeTables.le_foldl_max L.toList 0
  rw [Array.foldl_toList] at hmin hmax
  have hmem : ∀ i < a, L[i]! ∈ L.toList := by
    intro i hi
    rw [getElem!_pos L i (by omega)]
    exact Array.getElem_mem_toList _
  obtain ⟨s', h, h1, h2, B, hB, hw, hh⟩ :=
    hbAssignCodes_refines X s code len (L.foldl min 32) (L.foldl max 0) a hc hl hcb hc64 hlb hl64
      hdisj ha (by omega) hmx
      (fun i hi => ⟨hmin.2.1 _ (hmem i hi), hmax.2.1 _ (hmem i hi)⟩)
  refine ⟨s', h, h1, h2, B, hB, hw, ?_, hh⟩
  rw [hw, Bzip2.Proofs.Huffman.Codes.assignCodes_eq_spec, hLs]

end Bzip2LeanMLIR.Fn.BZ2_hbAssignCodes
