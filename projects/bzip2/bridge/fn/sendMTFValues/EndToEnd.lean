import fn.sendMTFValues.Proof

/-!
# `sendMTFValues` against the Spec (L4)

`sendMTFValues_spec` chains `sendMTFValues_refines` with the `Oracle ⊑ Spec` theorems about the
tables of `Oracle.Compress.Huffman.choose` (`Bzip2.Proofs.Huffman.Tables`) and the bits of the
Oracle's writers (`Bzip2.Proofs.Compress.*`). Besides what `sendMTFValues_refines` says, the call
leaves:

* in `code`, for each table `t` and symbol `v`, the Spec's canonical code of the table's lengths,
  `Spec.Huffman.code` (`Tables.choose_code_getElem`, from `Codes.assignCodes_eq_spec`), and each
  table of lengths a complete prefix code, `Spec.Huffman.Complete` (`Tables.choose_lengths`);
* in the bit writer the bits of the writer at the entry followed by the map (`mapBits`), the
  selectors (`selBits`), the tables (`tablesBits`), and then each symbol `i` of `mtfv` as the Spec's
  codeword `Spec.Huffman.codeword` of the table its group of 50 selects
  (`WriteSymbols.writes_writeSymbols`), in the Spec's reading of bytes (`view`, from
  `Spec.Format.bits`). These are `Compress.Symbols.symBits`, the bits that
  `Compress.Symbols.reads_readSymbols` reads back with the Spec's tables when the block ends in
  `EOB`, as `generateMTFValues` leaves it (not a precondition here).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle.Compress.Huffman (choose)
open Bzip2.Proofs.Compress.Writer (view)
open Bzip2.Proofs.Compress.Lengths (tablesBits)
open Bzip2.Proofs.Compress.Selectors (selBits)

/-- The tables' lengths as the Spec's lists. -/
def lensLists (T : Bzip2.Oracle.Compress.Huffman.Tables) : List (List Nat) :=
  T.len.toList.map Array.toList

/-- The symbols as the Spec's list. -/
def symList (c : Call) : List Nat := c.mtfv.toList.map UInt16.toNat

/-- **`sendMTFValues` against the Spec** (L4): `sendMTFValues_refines`, and the tables and bits it
leaves as the Spec reads them. -/
theorem sendMTFValues_spec (E : Env) (hb : bsW.Spec E (E.call "bsW"))
    (hmk : BZ2_hbMakeCodeLengths.Spec E (E.call "BZ2_hbMakeCodeLengths"))
    (hac : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) (c : Call) (m : Mem)
    (hs : StackRoom E m 5312) (h : Hyps m c) (hr : Room m c) :
    ∃ m', (∀ fuel, fuelBound ≤ fuel →
        (lifted E fuel (.mem c.sb c.so)).run m = .ok ((), m')) ∧
      WriterAt m' c (blockWrite c (choose c.mtfv (c.nInUse + 2)) (bsW.writer c.Z c.buff c.live))
        (blockLast c (choose c.mtfv (c.nInUse + 2))) ∧
      TablesAt m' c (choose c.mtfv (c.nInUse + 2)) ∧ Unchanged (callWrites c) m m' ∧
      -- the bits: the map, the selectors, the tables, and the symbols as the Spec's codewords
      view (blockWrite c (choose c.mtfv (c.nInUse + 2)) (bsW.writer c.Z c.buff c.live)) =
        view (bsW.writer c.Z c.buff c.live) ++ mapBits c ++
          selBits c.nGroups (choose c.mtfv (c.nInUse + 2)).selector.toList ++
          tablesBits (lensLists (choose c.mtfv (c.nInUse + 2))) ++
          (List.range (symList c).length).flatMap (fun i =>
            Bzip2.Spec.Huffman.codeword (lensLists (choose c.mtfv (c.nInUse + 2)))[
              (choose c.mtfv (c.nInUse + 2)).selector.toList[i / 50]!]! (symList c)[i]!) ∧
      -- the tables: complete prefix codes, and `code` the Spec's canonical codes
      ∀ t < c.nGroups,
        Bzip2.Spec.Huffman.Complete ((choose c.mtfv (c.nInUse + 2)).len[t]!).toList ∧
        ∀ v < c.nInUse + 2,
          readBytes (bytesOf m' c.sb) (c.so + 39256 + 1032 * t + 4 * v) 4 =
            encode 32 (BitVec.ofNat 32
              (Bzip2.Spec.Huffman.code ((choose c.mtfv (c.nInUse + 2)).len[t]!).toList v)) := by
  obtain ⟨m', hrun, hw, ht, hu⟩ := sendMTFValues_refines E hb hmk hac c m hs h hr
  have hin := h.nInUse_le
  have h2 : 2 ≤ c.alpha := by unfold Call.alpha; omega
  have h258 : c.alpha ≤ 258 := by unfold Call.alpha; omega
  refine ⟨m', hrun, hw, ht, hu, ?_, fun t hlt => ?_⟩
  · have hW := (writes_oracleWrite h.toInputs) (bsW.writer c.Z c.buff c.live)
      (bsW.wf_writer _ _ _)
    rw [oracleWrite_eq] at hW
    rw [show choose c.mtfv (c.nInUse + 2) = c.tables from rfl, hW.2]
    simp only [writeBitsOf, List.append_assoc]
    rfl
  · rw [show choose c.mtfv (c.nInUse + 2) = choose c.mtfv c.alpha from rfl] at ht ⊢
    have hlt' : t < (choose c.mtfv c.alpha).nGroups := by
      rw [ht.nGroups_eq]
      exact hlt
    refine ⟨((Bzip2.Proofs.Huffman.Tables.choose_lengths c.mtfv c.alpha h2 h258).2 t
      hlt').2.2, fun v hv => ?_⟩
    rw [ht.code_words t hlt v hv,
      Bzip2.Proofs.Huffman.Tables.choose_code_getElem c.mtfv c.alpha h2 h258 t hlt' v hv]

end Bzip2.Bridge.Fn.sendMTFValues
