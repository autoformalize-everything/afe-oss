import BZ2_hbMakeCodeLengths.Refines
import Bzip2.Proofs.Huffman.Tables

/-!
# `BZ2_hbMakeCodeLengths` makes a complete prefix code (L4)

`hbMakeCodeLengths_refines` (L2) chained with the project's `Oracle ⊑ Spec` theorem
`Bzip2.Proofs.Huffman.Tables.table_lengths`: called as `sendMTFValues` calls it
(`compress.c:450-451`, `maxLen = 17`), the imported function leaves in `len[0..alphaSize)` the
Oracle's `makeCodeLengths F 17`, which has `alphaSize` lengths, each in `1..17`, that make a
complete prefix code (the Spec's `Huffman.Complete`: Kraft sum exactly 1).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman

/-- **End to end.** Let `freq` point at the `alphaSize` counts `F` (32-bit words,
`2 ≤ alphaSize ≤ 258`, adding up to at most `2^22`) and `len` at `alphaSize` bytes, both inside
live blocks of `s` below the allocator's next id and below `2^64`, and `maxLen = 17`. Then the
imported function returns, without UB, a memory `s'` in which:
* nothing outside `len[0..alphaSize)` has changed but the three local arrays the run allocates
  (`Out`);
* `len[0..alphaSize)` holds the Oracle's `makeCodeLengths F 17`;
* and so `alphaSize` lengths, each in `1..17`, with the Spec's `Huffman.Complete` (a complete
  prefix code). -/
theorem hbMakeCodeLengths_spec (X : Env) (s : GlobalState) (ln fr : Pointer) (F : Array Nat)
    (h2 : 2 ≤ F.size) (h258 : F.size ≤ 258)
    (hsum : ∑ i ∈ Finset.range F.size, F[i]! ≤ 2 ^ 22)
    (hfr : FreqAt s fr F) (hfr64 : fr.offset.toNat + 4 * F.size ≤ 2 ^ 64)
    (hfrb : fr.id.id < s.alloc.nextFreeBlock)
    (hln : Live s ln F.size) (hln64 : ln.offset.toNat + F.size ≤ 2 ^ 64)
    (hlnb : ln.id.id < s.alloc.nextFreeBlock) :
    ∃ s', (sem X (args ln fr F.size 17) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      Out s s' ln F.size ∧
      (∀ j < F.size, Bits s' ln.id (8 * (ln.offset.toNat + j)) 8
        (BitVec.ofNat 8 (makeCodeLengths F maxCodeLen)[j]!)) ∧
      (makeCodeLengths F maxCodeLen).size = F.size ∧
      (∀ l ∈ makeCodeLengths F maxCodeLen, 1 ≤ l ∧ l ≤ 17) ∧
      Bzip2.Spec.Huffman.Complete (makeCodeLengths F maxCodeLen).toList := by
  obtain ⟨s', hrun, hout, hlen⟩ :=
    hbMakeCodeLengths_refines X s ln fr F 17 h2 h258 hsum (by decide) (by decide) hfr hfr64 hfrb
      hln hln64 hlnb
  obtain ⟨hsize, hrange, hcomplete⟩ := Bzip2.Proofs.Huffman.Tables.table_lengths F h2 h258
  exact ⟨s', hrun, hout, hlen, hsize, hrange, hcomplete⟩

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
