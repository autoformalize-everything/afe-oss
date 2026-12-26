import fn.sendMTFValues.CodesMtf
import fn.sendMTFValues.CodesTables
import Bzip2.Proofs.Compress.WriteSelectors

/-!
# `sendMTFValues`: selectors and codes

The section from `Chosen` to `Coded` (`compress.c:455-492`). `codes_sect` is `CodeSect`: from the
chosen cut the run

* passes assertions 3002 and 3003 (`codes_count_asserts`, `compress.c:455-458`);
* writes to `selectorMtf` the position of each selector in the move-to-front list of the tables
  (`codes_mtf` in `CodesMtf.lean`, `compress.c:461-478`);
* for each table finds the shortest and the longest length, passes assertions 3004 and 3005 and
  calls `BZ2_hbAssignCodes` through its `Spec` (`codes_tables` in `CodesTables.lean`,
  `compress.c:481-492`);

and reaches the coded cut with `code` and `selectorMtf` as `Coded` says.

`writeSelectors_positions` sets this against the Oracle's writer: what
`Compress.Stream.writeSelectors` writes for each selector is the unary code of the position in
`selectorPositions`, the one stored in `selectorMtf`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Proofs.Compress.Writer (Writes)
open Bzip2.Proofs.Huffman.Tables (written)
open Bzip2.Proofs.Compress.Selectors (unary selBits)

/-- Assertions 3002 and 3003 take their successful branches. -/
theorem codes_count_asserts (E : Env) (c : Call) (st : Nat) (m : Mem)
    (h : AtChosen E c st m) :
    Reach E 2 (chosenCut c st) m
      (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
  have hb := assert_bounds h.1.hyps.toInputs
  have hg : c.nGroups < 8 := hb.2.1
  have hs : c.nSelectors < 32768 ∧ c.nSelectors ≤ 18002 := hb.2.2.1
  have h1 : Reach E 1 (chosenCut c st) m
      (.bb2113 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
    refine Reach.block ?_
    have b : ((Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 c.nGroups))
        (Bits.ofBitVec (8 : BitVec 32))).branch).run m = .ok (true, m) := by
      have e8 : (8 : BitVec 32) = BitVec.ofNat 32 8 := by decide
      rw [e8]
      rw [br_slt c.nGroups 8 (by omega) (by omega)]
      simp [hg]
    simp only [step, chosenCut, bb2110, run_bind, b, run_pure, ↓reduceIte]
  have h2 : Reach E 1
      (.bb2113 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m
      (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m := by
    refine Reach.block ?_
    have b : ((Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors))
        (Bits.ofBitVec (32768 : BitVec 32)) &&&
        Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 c.nSelectors))
          (Bits.ofBitVec (18002 : BitVec 32))).branch).run m = .ok (true, m) := by
      have e1 : (32768 : BitVec 32) = BitVec.ofNat 32 32768 := by decide
      have e2 : (18002 : BitVec 32) = BitVec.ofNat 32 18002 := by decide
      rw [e1, e2, Bits.slt_ofBitVec, Bits.sle_ofBitVec,
        slt_ofNat32 c.nSelectors 32768 (by omega) (by omega),
        bsW.sle_ofNat32 c.nSelectors 18002 (by omega) (by omega)]
      have hand : Bits.ofBool true &&& Bits.ofBool true = Bits.ofBool true := by decide
      simp [hs.1, hs.2, hand, Bits.run_branch]
    simp only [step, bb2113, run_bind, b, run_pure, ↓reduceIte]
  simpa using h1.trans h2

/-- **The second section** (`compress.c:455-492`): `CodeSect`, for every `E` whose
`BZ2_hbAssignCodes` meets its `Spec`. -/
theorem codes_sectK (E : Env) (hE : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) :
    SectK E 262502 (AtChosen E) chosenCut codedCut codeWrites (AtCoded E) := by
  intro c st m h
  obtain ⟨hcut, hch⟩ := h
  have r0 := codes_count_asserts E c st m ⟨hcut, hch⟩
  obtain ⟨k1, hk1, m1, r1, u1, w1⟩ := codes_mtf E c st m hcut hch
  have h1 : AtCut E c st m1 := hcut.of_codeWrites u1
  have c1 : Chosen m1 c := hch.of_codeWrites hcut u1
  obtain ⟨k2, hk2, m2, r2, u2, w2⟩ := codes_tables E c st hE m1 h1 c1.len_bytes
  have hg := nGroups_bounds c
  have u2' : Unchanged (codeWrites c st) m1 m2 :=
    u2.mono fun b i e => Or.inr (Or.inl ⟨e.1, e.2.1, by omega⟩)
  have hsb := h1.hyps.s_obj.lt
  have hn : c.nSelectors ≤ 18002 := by
    have := h1.hyps.nMTF_le
    unfold Call.nSelectors
    omega
  refine ⟨2 + k1 + k2, by omega, m2, (r0.trans r1).trans r2, u1.trans u2',
    h1.of_codeWrites u2', ?_⟩
  refine { c1.of_codeWrites h1 u2' with code_words := w2, selectorMtf_bytes := ?_ }
  intro i hi
  rw [u2.byte hsb (by omega)]
  exact w1 i hi

/-- `codes_sectK` as `State.lean` states the second section, `CodeSect`. -/
theorem codes_sect (E : Env) (hE : BZ2_hbAssignCodes.Spec E (E.call "BZ2_hbAssignCodes")) :
    CodeSect E :=
  (codes_sectK E hE).sect

/-- **The move-to-front against the Oracle's writer.** `Compress.Stream.writeSelectors` appends the
two counts (`compress.c:519-520`) and then, for each selector, the unary code
(`compress.c:521-524`) of its position in `selectorPositions`, which `Coded` says `selectorMtf`
holds. -/
theorem writeSelectors_positions (m : Mem) (c : Call) (h : Inputs m c) :
    Writes (fun w => Compress.Stream.writeSelectors w c.tables)
      (written 3 c.nGroups ++ written 15 c.nSelectors ++
        (selectorPositions c).flatMap unary) := by
  obtain ⟨-, hg, hn, -, hlt, hsize⟩ := assert_bounds h
  have eg : c.tables.nGroups = c.nGroups :=
    Bzip2.Proofs.Compress.Selectors.choose_nGroups_eq _ _
  have W := Bzip2.Proofs.Compress.WriteSelectors.writes_writeSelectors c.tables
    (by omega) (by omega) (fun s hs => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      have hi' : i < c.tables.selector.size := by simpa using hi
      have := hlt i (by omega)
      rw [getElem!_pos c.tables.selector i hi'] at this
      simpa [eg] using this)
  unfold selBits at W
  rwa [eg, Array.length_toList, hsize] at W

end Bzip2.Bridge.Fn.sendMTFValues
