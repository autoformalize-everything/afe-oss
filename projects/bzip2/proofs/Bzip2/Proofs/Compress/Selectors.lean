import Bzip2.Proofs.Compress.Writer
import Bzip2.Proofs.Compress.Parse
import Bzip2.Proofs.Huffman.Choose

/-!
# The selectors: what the specification reads, and what `choose` makes of them

The compressor writes the selectors of a block as the number of coding tables in 3 bits
(`compress.c:519`), the number of selectors in 15 bits (`compress.c:520`), and each selector as
the unary code of its position in a move-to-front list of the tables: as many one bits as the
position, then a zero bit (`compress.c:521-524`). The positions are those of
`compress.c:461-478`: the list starts as `0, 1, .., nGroups - 1`, and the selector found at
position `j` moves to the front. The decoder reads the same fields (`decompress.c:287-304`) and
undoes the move-to-front (`decompress.c:308-320`); it rejects a number of tables outside `2 .. 6`
(`decompress.c:288`; 6 is `BZ_N_GROUPS`, `bzlib_private.h:121`), no selectors
(`decompress.c:290`) and a unary code of `nGroups` or more ones (`decompress.c:297`), and it reads
but ignores the selectors after the first `BZ_MAX_SELECTORS = 18002` (`decompress.c:299-306`,
`bzlib_private.h:125`).
`Spec.Format.readSelectors` models this reading with `Quirks.upstream`, which the proofs here
take.

This module defines the bits (`selBits`) and proves that the specification reads them back
(`reads_readSelectors`): the unary code of a position `j` below `nGroups` is read as `j`
(`reads_readUnary`), and undoing the move-to-front of the positions of the selectors gives the
selectors (`undoSelectors_positions`), when each of them names a table and there are at most
18002. It also proves what `Oracle.Compress.Huffman.choose` makes of the tables and the selectors,
which the stream writer needs for the bits to be readable: the number of tables is 2 to 6, from
the number of symbols (`choose_nGroups`, `compress.c:273-277`), and the loop over the groups of 50
symbols (`BZ_G_SIZE`, `bzlib_private.h:122`; the last group possibly shorter,
`compress.c:349-350`) pushes one selector per group, each the index of a table
(`choose_selector`, `compress.c:342-434`; the index is the first table of least cost,
`compress.c:399-405`). `sendMTFValues` asserts that a block has symbols (`nMTF > 0`,
`compress.c:272`; the last one is `EOB`, `compress.c:228`), which `choose_selector` takes as
`hne`, and that `nGroups < 8` and `nSelectors < 32768 && nSelectors <= BZ_MAX_SELECTORS`
(`compress.c:455-458`): the first two are the widths of the two fields, the last is the 18002
that `reads_readSelectors` asks for.
-/

namespace Bzip2.Proofs.Compress.Selectors

open Bzip2.Oracle Bzip2.Oracle.Compress.Huffman Bzip2.Spec.Format Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.Compress.Parse Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Tables

/-- The unary code of a position `j`: `j` ones and a zero. -/
def unary (j : Nat) : List Bool := List.replicate j true ++ [false]

/-- The position of each selector in the move-to-front list `order` of the tables, in turn;
the selector then moves to the front (`compress.c:461-478`). -/
def positions : List Nat → List Nat → List Nat
  | _, [] => []
  | order, s :: ss => order.idxOf s :: positions (s :: order.erase s) ss

/-- The bits of the selectors: the number of tables in 3 bits, the number of selectors in 15
bits, then the unary code of each selector's position (`compress.c:519-524`). -/
def selBits (nGroups : Nat) (selector : List Nat) : List Bool :=
  written 3 nGroups ++ written 15 selector.length ++
    (positions (List.range nGroups) selector).flatMap unary

/-! ### The positions -/

/-- There is one position for each selector. -/
theorem length_positions (sel : List Nat) :
    ∀ order : List Nat, (positions order sel).length = sel.length := by
  induction sel with
  | nil => intro order; rfl
  | cons s ss ih => intro order; simp only [positions, List.length_cons, ih]

/-- When every selector is in the list, every position is below the length of the list. -/
theorem positions_lt (sel : List Nat) :
    ∀ order : List Nat, (∀ x ∈ sel, x ∈ order) → ∀ p ∈ positions order sel, p < order.length := by
  induction sel with
  | nil => intro order _ p hp; simp [positions] at hp
  | cons s ss ih =>
    intro order hsel p hp
    have hs : s ∈ order := hsel s (List.mem_cons_self ..)
    rw [positions.eq_2, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact List.idxOf_lt_length_of_mem hs
    · have hmem : ∀ x ∈ ss, x ∈ s :: order.erase s := by
        intro x hx
        by_cases hxs : x = s
        · simp [hxs]
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxs).2
            (hsel x (List.mem_cons_of_mem _ hx)))
      have h := ih (s :: order.erase s) hmem p hp
      have hpos := List.length_pos_of_mem hs
      rw [List.length_cons, List.length_erase_of_mem hs] at h
      omega

/-- One step of `undoSelectors` (`decompress.c:313-319`): the list of tables with the one at
position `i` moved to the front, and that table pushed on the selectors read so far. -/
private def undoStep (s : List Nat × List Nat) (i : Nat) : List Nat × List Nat :=
  (s.1.getD i 0 :: s.1.erase (s.1.getD i 0), s.1.getD i 0 :: s.2)

/-- `undoSelectors` is a fold of `undoStep` from the tables in numerical order. -/
private theorem undoSelectors_eq (groups : Nat) (codes : List Nat) :
    undoSelectors groups codes = ((codes.foldl undoStep (List.range groups, [])).2).reverse :=
  rfl

/-- Undoing the positions of the selectors, from any list of tables that holds them, pushes
the selectors themselves, most recent first. -/
private theorem foldl_undoStep (sel : List Nat) :
    ∀ order out : List Nat, (∀ x ∈ sel, x ∈ order) →
      ((positions order sel).foldl undoStep (order, out)).2 = sel.reverse ++ out := by
  induction sel with
  | nil => intro order out _; simp [positions]
  | cons s ss ih =>
    intro order out hsel
    have hs : s ∈ order := hsel s (List.mem_cons_self ..)
    have hlt := List.idxOf_lt_length_of_mem hs
    have hget : order.getD (order.idxOf s) 0 = s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_idxOf hlt
    have hstep : undoStep (order, out) (order.idxOf s) = (s :: order.erase s, s :: out) := by
      simp only [undoStep, hget]
    have hmem : ∀ x ∈ ss, x ∈ s :: order.erase s := by
      intro x hx
      by_cases hxs : x = s
      · simp [hxs]
      · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hxs).2
          (hsel x (List.mem_cons_of_mem _ hx)))
    rw [positions.eq_2, List.foldl_cons, hstep, ih (s :: order.erase s) (s :: out) hmem]
    simp

/-- Undoing the move-to-front of the positions of the selectors gives the selectors, when each
of them names a table (`decompress.c:308-320`). -/
theorem undoSelectors_positions (groups : Nat) (sel : List Nat) (hlt : ∀ s ∈ sel, s < groups) :
    undoSelectors groups (positions (List.range groups) sel) = sel := by
  rw [undoSelectors_eq, foldl_undoStep sel (List.range groups) [] fun x hx =>
    List.mem_range.2 (hlt x hx)]
  simp

/-! ### Reading the selectors -/

/-- The unary code of `j` is read from `index` as `index + j`, when that is below `groups` and
the fuel is more than `j` (`decompress.c:293-298`). -/
theorem reads_readUnary (groups : Nat) :
    ∀ (j fuel index : Nat), j < fuel → index + j < groups → ∀ rest : List Bool,
      Reads (readUnary groups fuel index) (unary j ++ rest) (index + j) rest := by
  intro j
  induction j with
  | zero =>
    intro fuel index hf hi rest
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readUnary.eq_2]
    have e : unary 0 ++ rest = false :: rest := by simp [unary]
    rw [e]
    refine Reads.bind (reads_readBit false rest) ?_
    exact Reads.pure index rest
  | succ j ih =>
    intro fuel index hf hi rest
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [readUnary.eq_2]
    have e : unary (j + 1) ++ rest = true :: (unary j ++ rest) := by
      simp [unary, List.replicate_succ]
    rw [e]
    refine Reads.bind (reads_readBit true _) ?_
    show Reads (if true = true then (if index + 1 ≥ groups then throw Spec.Format.Error.data
      else readUnary groups f (index + 1)) else pure index) _ _ _
    rw [ite_eq_left rfl, ite_eq_right (by omega)]
    have h := ih f (index + 1) (by omega) (by omega) rest
    rwa [show index + 1 + j = index + (j + 1) by omega] at h

/-- `mapM` of a parser that ignores its argument depends only on the length of the list. -/
private theorem mapM_const_congr {α β γ : Type} (p : Parser γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      l₁.mapM (fun _ => p) = l₂.mapM (fun _ => p) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp at h
  | cons a l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.mapM_cons]
      rw [ih l₂ (by simpa using h)]

/-- The specification reads the selectors the compressor writes: the number of tables, the
selectors, and the bits that follow. -/
theorem reads_readSelectors (nGroups : Nat) (selector : List Nat) (h2 : 2 ≤ nGroups)
    (h6 : nGroups ≤ 6) (hpos : 0 < selector.length) (hmax : selector.length ≤ 18002)
    (hlt : ∀ s ∈ selector, s < nGroups) (rest : List Bool) :
    Reads (readSelectors .upstream) (selBits nGroups selector ++ rest) (nGroups, selector)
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
  refine Reads.bind (reads_require _ (by simp) _ _) ?_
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

/-! ### What `choose` makes of the selectors -/

/-- The number of tables is 2 to 6 whatever the number of symbols (`compress.c:273-277`). -/
theorem numTables_bounds (nMTF : Nat) : 2 ≤ numTables nMTF ∧ numTables nMTF ≤ 6 := by
  unfold numTables
  split_ifs <;> omega

/-- The number of tables `choose` picks is the one for the number of symbols. -/
theorem choose_nGroups_eq (mtfv : Array UInt16) (alphaSize : Nat) :
    (choose mtfv alphaSize).nGroups = numTables mtfv.size := by
  rw [Choose.choose_eq_copy, Choose.chooseCopy_eq]

/-- The number of tables `choose` picks is 2 to 6 (`compress.c:273-277`). -/
theorem choose_nGroups (mtfv : Array UInt16) (alphaSize : Nat) :
    2 ≤ (choose mtfv alphaSize).nGroups ∧ (choose mtfv alphaSize).nGroups ≤ 6 := by
  rw [choose_nGroups_eq]
  exact numTables_bounds mtfv.size

/-- The loop of `bestTable` over the tables keeps the table it holds below `n` when it starts
with one and the tables it looks at are. -/
private theorem foldl_snd_lt (cost : Array Nat) (n : Nat) :
    ∀ (l : List Nat) (init : Nat × Nat), (∀ t ∈ l, t < n) → init.2 < n →
      (l.foldl (fun (r : Nat × Nat) t =>
        if cost[t]! < r.1 then (cost[t]!, t) else (r.1, r.2)) init).2 < n := by
  intro l
  induction l with
  | nil => intro init _ h; exact h
  | cons a l ih =>
    intro init hl h
    rw [List.foldl_cons]
    apply ih
    · intro t ht
      exact hl t (List.mem_cons_of_mem _ ht)
    · by_cases hc : cost[a]! < init.1
      · rw [ite_eq_left hc]
        exact hl a (List.mem_cons_self ..)
      · rw [ite_eq_right hc]
        exact h

/-- The table a group goes to is one of the tables (`compress.c:399-401`). -/
theorem bestTable_lt (nGroups : Nat) (cost : Array Nat) (hg : 0 < nGroups) :
    Choose.bestTable nGroups cost < nGroups := by
  unfold Choose.bestTable
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, Loops.ite_pure_yield,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  exact foldl_snd_lt cost nGroups _ _ (fun t ht => by simpa using (List.mem_range'_1.1 ht).2) hg

/-- The loop over the groups of 50 symbols pushes one selector for each group, the last group
being the shorter if the number of symbols is not a multiple of 50, and each selector names a
table (`compress.c:342-434`). -/
theorem groupsLoop_selector (mtfv : Array UInt16) (nGroups alphaSize : Nat)
    (len : Array (Array Nat)) (hn : 0 < mtfv.size) (hg : 0 < nGroups) :
    (Choose.groupsLoop mtfv nGroups alphaSize len).1.size = (mtfv.size + 49) / 50 ∧
      ∀ x ∈ (Choose.groupsLoop mtfv nGroups alphaSize len).1.toList, x < nGroups := by
  unfold Choose.groupsLoop
  refine Loops.forIn_loop_rel (β := Array Nat × Array (Array Nat) × Nat)
    (fun s => s.2.2 = min (50 * s.1.size) mtfv.size ∧
      (s.1.size = 0 ∨ 50 * (s.1.size - 1) < mtfv.size) ∧ ∀ x ∈ s.1.toList, x < nGroups)
    (fun _ r => r.1.size = (mtfv.size + 49) / 50 ∧ ∀ x ∈ r.1.toList, x < nGroups)
    (fun s => mtfv.size - s.2.2) (Choose.groupsBody mtfv nGroups len) ?_ ?_ _ ?_
  · intro b v hb h
    unfold Choose.groupsBody at h
    split at h
    · cases h
    · rename_i hge
      injection h with h
      subst h
      obtain ⟨h1, h2, h3⟩ := hb
      exact ⟨by omega, h3⟩
  · intro b v hb h
    unfold Choose.groupsBody at h
    split at h
    · rename_i hlt
      injection h with h
      subst h
      obtain ⟨h1, h2, h3⟩ := hb
      have hgs : groupSize = 50 := rfl
      have hbt := bestTable_lt nGroups
        (Choose.groupCosts mtfv nGroups len b.2.2 (min (b.2.2 + groupSize - 1) (mtfv.size - 1))) hg
      refine ⟨⟨?_, Or.inr ?_, ?_⟩, ?_, fun r hr => hr⟩
      · simp only [Array.size_push]
        omega
      · simp only [Array.size_push]
        omega
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h3 x hx
        · exact hbt
      · show mtfv.size - (min (b.2.2 + groupSize - 1) (mtfv.size - 1) + 1) < mtfv.size - b.2.2
        omega
    · cases h
  · exact ⟨by simp, Or.inl (by simp), by simp⟩

/-- After at least one pass of the refinement, the selectors are those of the loop over the groups
in the last pass, from the tables of the pass before. -/
theorem foldl_improve_snd (mtfv : Array UInt16) (nGroups alphaSize : Nat) (l : List Nat)
    (hl : l ≠ []) (init : Array (Array Nat) × Array Nat) :
    ∃ len, (l.foldl (fun s _ => Choose.improve mtfv nGroups alphaSize s.1) init).2 =
      (Choose.groupsLoop mtfv nGroups alphaSize len).1 := by
  induction l generalizing init with
  | nil => exact absurd rfl hl
  | cons i t ih =>
    by_cases ht : t = []
    · subst ht
      exact ⟨init.1, rfl⟩
    · exact ih ht _

/-- The selectors `choose` keeps are those of the loop over the groups in its last pass
(`compress.c:322-452`). -/
theorem passes_selector (mtfv : Array UInt16) (alphaSize : Nat) :
    ∃ len, (Choose.passes mtfv alphaSize).2 =
      (Choose.groupsLoop mtfv (numTables mtfv.size) alphaSize len).1 :=
  foldl_improve_snd mtfv (numTables mtfv.size) alphaSize (List.range' 0 numIters) (by decide) _

/-- `choose` gives one selector per group of 50 symbols, and each names a table
(`compress.c:342-434`). -/
theorem choose_selector (mtfv : Array UInt16) (alphaSize : Nat) (hne : 0 < mtfv.size) :
    (choose mtfv alphaSize).selector.size = (mtfv.size + 49) / 50 ∧
      ∀ s ∈ (choose mtfv alphaSize).selector.toList, s < (choose mtfv alphaSize).nGroups := by
  obtain ⟨len, hlen⟩ := passes_selector mtfv alphaSize
  have h := groupsLoop_selector mtfv (numTables mtfv.size) alphaSize len hne
    (by have := numTables_bounds mtfv.size; omega)
  rw [← hlen] at h
  rw [choose_nGroups_eq, Choose.choose_eq_copy, Choose.chooseCopy_eq]
  exact h

end Bzip2.Proofs.Compress.Selectors
