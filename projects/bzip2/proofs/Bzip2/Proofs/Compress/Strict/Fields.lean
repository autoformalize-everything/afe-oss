import Bzip2.Proofs.Compress.Selectors
import Bzip2.Proofs.Compress.Lengths
import Bzip2.Proofs.Huffman

/-!
# The strict reader reads the selectors and the code tables the compressor writes

`Bzip2.Proofs.Compress.Selectors.reads_readSelectors` and
`Bzip2.Proofs.Compress.Lengths.reads_readTables` say that the specification's readers take the
bits the compressor writes for the selectors and the tables of a block back as those fields, with
`Quirks.upstream`. The strict reader (`Quirks.strict`) adds checks to each
(`Bzip2.Spec.Format.readSelectors`, `readTables`), and this module proves the same for it, given
what the writer guarantees:

* at most `BZ_MAX_SELECTORS` = 18002 selectors (`bzlib_private.h:125`). `sendMTFValues` asserts
  `nSelectors <= BZ_MAX_SELECTORS` (`compress.c:456-458`); `Block.selector_size_bounds` proves it
  for the selectors of a good block, from the size of the block, and `reads_readSelectors` here
  asks for it, as the lemma it varies asks for it;
* every table is a Huffman code: its Kraft sum is exactly 1 (`reads_readTables`, which asks for
  `Huffman.Complete` of each table). The writer builds each table with `BZ2_hbMakeCodeLengths`
  (`huffman.c:63-148`): a Huffman tree over all `alphaSize` symbols, unused ones with weight 1
  (`huffman.c:79-80`); when a code is longer than 17 bits it replaces the count `c` of each
  symbol, the upper bits of its weight, by `1 + c / 2` and builds the tree again
  (`huffman.c:114-123`, `huffman.c:142-146`), and every tree is a full binary tree. That the
  lengths it returns have Kraft sum 1, with that loop, is proved of the oracle's construction in
  `Bzip2.Proofs.Huffman`: `Tree.pass_spec` for one tree, `Outer.makeCodeLengths_spec` for the
  loop, `Tables.table_lengths` for `makeCodeLengths freq 17` and `choose_lengths` for the tables
  `choose` picks.
  `kraftSum_makeCodeLengths` and `kraftSum_choose` here say it in the terms of the strict
  reader's check, `Bzip2.Spec.Format.kraftSum`, and `kraft_checks` that a table with that sum
  passes both of its checks.

The proofs are those of the two lemmas above, with the new check, which holds, in place of the one
that `Quirks.upstream` turns off. `mapM_const_congr` is a copy of the private lemma of that name
in `Lengths` and in `Selectors`.
-/

namespace Bzip2.Proofs.Compress.Strict.Fields

open Bzip2.Oracle.Compress.Huffman Bzip2.Spec.Format Bzip2.Proofs.Compress.Parse
  Bzip2.Proofs.Compress.Selectors Bzip2.Proofs.Compress.Lengths Bzip2.Proofs.Huffman.Tables

/-! ### The Kraft sums -/

/-- The lengths `BZ2_hbMakeCodeLengths` returns for 2 to 258 symbols, with the limit the compressor
passes, have Kraft sum exactly 1 (`2 ^ 20` in the units of `kraftSum`): the tree is full, also
after the counts are scaled down and the tree is built again (`huffman.c:114-146`). -/
theorem kraftSum_makeCodeLengths (freq : Array Nat) (h2 : 2 ≤ freq.size)
    (h258 : freq.size ≤ 258) :
    kraftSum (makeCodeLengths freq maxCodeLen).toList = 2 ^ 20 :=
  (table_lengths freq h2 h258).2.2

/-- Every table `choose` picks for a block has Kraft sum exactly 1. -/
theorem kraftSum_choose (mtfv : Array UInt16) (alphaSize : Nat) (h2 : 2 ≤ alphaSize)
    (h258 : alphaSize ≤ 258) (t : Nat) (ht : t < (choose mtfv alphaSize).nGroups) :
    kraftSum (choose mtfv alphaSize).len[t]!.toList = 2 ^ 20 :=
  ((Bzip2.Proofs.Huffman.choose_lengths mtfv alphaSize h2 h258).2 t ht).2.2

/-- A table with Kraft sum 1 passes both checks of the strict reader: neither below 1 nor above
1. -/
theorem kraft_checks {lens : List Nat} (h : Spec.Huffman.Complete lens) :
    (2 ^ 20 ≤ kraftSum lens || Spec.Quirks.strict.allowIncompleteHuffman) = true ∧
    (kraftSum lens ≤ 2 ^ 20 || Spec.Quirks.strict.allowOversubscribedHuffman) = true := by
  have h' : kraftSum lens = 2 ^ 20 := h
  simp [h']

/-! ### The selectors -/

/-- `mapM` with a parser that ignores its argument depends only on the length of the list. -/
theorem mapM_const_congr {α β γ : Type} (p : Parser γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      l₁.mapM (fun _ => p) = l₂.mapM (fun _ => p)
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [List.mapM_cons]
    rw [mapM_const_congr p l₁ l₂ (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The strict reader reads the selectors the compressor writes: the number of tables, the
selectors, and the bits that follow. It checks that there are at most 18002 of them
(`Quirks.ignoreExcessSelectors`), which `hmax` says. -/
theorem reads_readSelectors (nGroups : Nat) (selector : List Nat) (h2 : 2 ≤ nGroups)
    (h6 : nGroups ≤ 6) (hpos : 0 < selector.length) (hmax : selector.length ≤ 18002)
    (hlt : ∀ s ∈ selector, s < nGroups) (rest : List Bool) :
    Reads (readSelectors .strict) (selBits nGroups selector ++ rest) (nGroups, selector)
      rest := by
  have hlen := length_positions selector (List.range nGroups)
  have hplt : ∀ p ∈ positions (List.range nGroups) selector, p < nGroups := by
    intro p hp
    have h := positions_lt selector (List.range nGroups)
      (fun x hx => List.mem_range.2 (hlt x hx)) p hp
    simpa using h
  have e : selBits nGroups selector ++ rest = written 3 nGroups ++ (written 15 selector.length ++
      ((positions (List.range nGroups) selector).flatMap unary ++ rest)) := by
    simp only [selBits, List.append_assoc]
  rw [e]
  unfold readSelectors
  refine Reads.bind (reads_readNat 3 nGroups (by omega) _) ?_
  refine Reads.bind (reads_require _ (by simp; omega) _ _) ?_
  refine Reads.bind (reads_readNat 15 selector.length (by omega) _) ?_
  refine Reads.bind (reads_require _ (by simpa using hpos) _ _) ?_
  refine Reads.bind (reads_require _ (by simpa using hmax) _ _) ?_
  refine Reads.bind (a := positions (List.range nGroups) selector) (s' := rest) ?_ ?_
  · rw [mapM_const_congr (readUnary nGroups nGroups 0) (List.range selector.length)
      (positions (List.range nGroups) selector) (by rw [hlen, List.length_range])]
    have h := reads_mapM (fun _ => readUnary nGroups nGroups 0) unary id
      (positions (List.range nGroups) selector) (fun x hx rest => by
        have h := reads_readUnary nGroups x nGroups 0 (hplt x hx) (by simpa using hplt x hx) rest
        simpa using h) rest
    simpa using h
  · rw [List.take_of_length_le (by omega), undoSelectors_positions nGroups selector hlt]
    exact Reads.pure _ _

/-! ### The tables -/

/-- `mapM` of a parser that reads each table's bits reads `tablesBits` and returns the tables. -/
theorem reads_mapM_tables (f : List Nat → Parser (List Nat)) (tables : List (List Nat))
    (hx : ∀ t ∈ tables, ∀ r, Reads (f t) (tableBits t ++ r) t r) (rest : List Bool) :
    Reads (tables.mapM f) (tablesBits tables ++ rest) tables rest := by
  have h := reads_mapM f tableBits id tables hx rest
  simpa [tablesBits, List.flatMap_def] using h

/-- The strict reader reads the bits of `groups` tables of `size` lengths each, all in `1 .. 20`
and each with Kraft sum 1, back as those tables. -/
theorem reads_readTables (groups size : Nat) (tables : List (List Nat))
    (hg : tables.length = groups) (hs : ∀ t ∈ tables, t.length = size)
    (hlegal : ∀ t ∈ tables, ∀ x ∈ t, 1 ≤ x ∧ x ≤ 20)
    (hcomplete : ∀ t ∈ tables, Spec.Huffman.Complete t) (rest : List Bool) :
    Reads (readTables .strict groups size) (tablesBits tables ++ rest) tables rest := by
  unfold readTables
  rw [mapM_const_congr _ (List.range groups) tables (by simp [hg])]
  refine reads_mapM_tables _ tables (fun x hx r => ?_) rest
  have e : readLengths size = readLengths x.length := by rw [hs x hx]
  refine Reads.bind (a := x) (s' := r) ?_ ?_
  · rw [e]
    exact reads_readLengths x (hlegal x hx) r
  · exact Reads.bind (reads_require _ (kraft_checks (hcomplete x hx)).1 _ _)
      (Reads.bind (reads_require _ (kraft_checks (hcomplete x hx)).2 _ _) (Reads.pure _ _))

end Bzip2.Proofs.Compress.Strict.Fields
