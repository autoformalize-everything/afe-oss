import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: the tables `choose` returns

`Oracle.Compress.Huffman.choose` is the table selection of `sendMTFValues` (`compress.c:273-277`
the number of tables, `compress.c:283-316` the initial tables, `compress.c:322-452` the passes of
the refinement, `compress.c:480-492` the codes). Whatever the symbols, and however the groups of
50 are given to the tables, the lengths it returns are what `BZ2_hbMakeCodeLengths` makes of the
symbol counts of each table (`compress.c:449-451`), and the codes are what `BZ2_hbAssignCodes`
makes of the lengths (`compress.c:490-491`). `choose_eq` says this, and that the counts of every
table are an array of `alphaSize` numbers, so that the properties of the lengths and of the
codes are those of `makeCodeLengths` and `assignCodes` on arrays of that size.

The loops of `choose` are copied as functions of their own, and `choose_eq_copy` shows with `rfl`
that the copy put together is the oracle's function (a copy that computed something else would
not close that goal). The initial tables (`initialLens`) take no part in what is proved: they
only cost the groups of the first pass, and every pass replaces all the tables, from counts that
start as zeros (`compress.c:326-328`). The loop over the groups ends because each group moves
`gs` on (`compress.c:434`).
-/

namespace Bzip2.Proofs.Huffman.Choose

open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Loops
open private initialLens from Bzip2.Oracle.Compress.Huffman

/-- How often each symbol of `mtfv` occurs: the `mtfFreq` that `generateMTFValues` counts as it
emits the symbols (`compress.c:157-228`) and from which the initial tables are cut
(`compress.c:290-300`). -/
def symbolFreq (mtfv : Array UInt16) (alphaSize : Nat) : Array Nat := Id.run do
  let mut mtfFreq : Array Nat := Array.replicate alphaSize 0
  for s in mtfv do
    mtfFreq := mtfFreq.modify s.toNat (· + 1)
  return mtfFreq

/-- The cost of the group of the symbols `gs .. ge` of `mtfv` under each of the `nGroups`
tables of lengths `len` (`compress.c:356-393`). -/
def groupCosts (mtfv : Array UInt16) (nGroups : Nat) (len : Array (Array Nat)) (gs ge : Nat) :
    Array Nat := Id.run do
  let mut cost : Array Nat := Array.replicate nGroups 0
  for i in [gs:ge + 1] do
    let icv := mtfv[i]!.toNat
    for t in [0:nGroups] do
      cost := cost.modify t (· + len[t]![icv]!)
  return cost

/-- The first table of least cost (`compress.c:399-401`). -/
def bestTable (nGroups : Nat) (cost : Array Nat) : Nat := Id.run do
  let mut bc := 999999999
  let mut bt := 0
  for t in [0:nGroups] do
    if cost[t]! < bc then
      bc := cost[t]!
      bt := t
  return bt

/-- The symbol counts `rfreq` after the symbols `gs .. ge` of `mtfv` are counted for table `bt`
(`compress.c:430-431`). -/
def addCounts (mtfv : Array UInt16) (bt gs ge : Nat) (rfreq : Array (Array Nat)) :
    Array (Array Nat) := Id.run do
  let mut rfreq := rfreq
  for i in [gs:ge + 1] do
    rfreq := rfreq.modify bt fun r => r.modify mtfv[i]!.toNat (· + 1)
  return rfreq

/-- One trip of the loop over the groups of 50 symbols (`compress.c:345-435`): the state is the
selectors so far, the symbol counts of the tables, and the start `gs` of the next group. A group
is the next 50 symbols or what is left, goes to its best table, and its symbols are counted for
that table; the loop ends past the last symbol (`compress.c:348-350`). -/
def groupsBody (mtfv : Array UInt16) (nGroups : Nat) (len : Array (Array Nat)) (_ : Unit)
    (s : Array Nat × Array (Array Nat) × Nat) :
    Id (ForInStep (Array Nat × Array (Array Nat) × Nat)) :=
  if s.2.2 < mtfv.size then
    let ge := min (s.2.2 + groupSize - 1) (mtfv.size - 1)
    let bt := bestTable nGroups (groupCosts mtfv nGroups len s.2.2 ge)
    pure (ForInStep.yield (s.1.push bt, addCounts mtfv bt s.2.2 ge s.2.1, ge + 1))
  else pure (ForInStep.done s)

/-- The selectors, the symbol counts of the tables and the end position after the loop over the
groups, from the tables of lengths `len` that cost the groups (`compress.c:342-435`). -/
def groupsLoop (mtfv : Array UInt16) (nGroups alphaSize : Nat) (len : Array (Array Nat)) :
    Array Nat × Array (Array Nat) × Nat :=
  Id.run (forIn Lean.Loop.mk ((#[], Array.replicate nGroups (Array.replicate alphaSize 0), 0) :
    Array Nat × Array (Array Nat) × Nat) (groupsBody mtfv nGroups len))

/-- One pass of the refinement (`compress.c:322-452`): the new tables of lengths, made from the
symbol counts of the groups as the tables `len` give them, and the selectors. -/
def improve (mtfv : Array UInt16) (nGroups alphaSize : Nat) (len : Array (Array Nat)) :
    Array (Array Nat) × Array Nat :=
  let r := groupsLoop mtfv nGroups alphaSize len
  (r.2.1.map fun f => makeCodeLengths f maxCodeLen, r.1)

/-- `choose` as the pieces above put together. -/
def chooseCopy (mtfv : Array UInt16) (alphaSize : Nat) : Tables := Id.run do
  let nMTF := mtfv.size
  let nGroups := numTables nMTF
  let mut len := initialLens (symbolFreq mtfv alphaSize) alphaSize nMTF nGroups
  let mut selector : Array Nat := #[]
  for _ in [0:numIters] do
    let r := improve mtfv nGroups alphaSize len
    len := r.1
    selector := r.2
  let code := len.map fun l =>
    assignCodes l (l.foldl min 32) (l.foldl max 0)
  return { nGroups, len, code, selector }

/-- The oracle's `choose` is the pieces above put together. -/
theorem choose_eq_copy (mtfv : Array UInt16) (alphaSize : Nat) :
    choose mtfv alphaSize = chooseCopy mtfv alphaSize := by
  unfold choose chooseCopy improve groupsLoop groupsBody groupCosts bestTable addCounts symbolFreq
  rfl

/-- The lengths and the selectors after the passes of the refinement, from the initial
tables. -/
def passes (mtfv : Array UInt16) (alphaSize : Nat) : Array (Array Nat) × Array Nat :=
  (List.range' 0 numIters).foldl
    (fun s _ => improve mtfv (numTables mtfv.size) alphaSize s.1)
    (initialLens (symbolFreq mtfv alphaSize) alphaSize mtfv.size (numTables mtfv.size), #[])

theorem chooseCopy_eq (mtfv : Array UInt16) (alphaSize : Nat) :
    chooseCopy mtfv alphaSize =
      { nGroups := numTables mtfv.size
        len := (passes mtfv alphaSize).1
        code := (passes mtfv alphaSize).1.map fun l =>
          assignCodes l (l.foldl min 32) (l.foldl max 0)
        selector := (passes mtfv alphaSize).2 } := by
  unfold chooseCopy passes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ### The shape of the symbol counts -/

/-- `rf` is `nGroups` arrays of `alphaSize` counts each. -/
def Shape (nGroups alphaSize : Nat) (rf : Array (Array Nat)) : Prop :=
  rf.size = nGroups ∧ ∀ t, t < rf.size → rf[t]!.size = alphaSize

theorem shape_replicate (n a : Nat) :
    Shape n a (Array.replicate n (Array.replicate a 0)) := by
  refine ⟨by simp only [Array.size_replicate], fun t ht => ?_⟩
  have ht' : t < n := by simpa only [Array.size_replicate] using ht
  rw [getElem!_replicate, ite_of_true ht', Array.size_replicate]

/-- Counting one more symbol keeps the shape. -/
theorem Shape.modify {n a : Nat} {rf : Array (Array Nat)} (h : Shape n a rf) (bt k : Nat) :
    Shape n a (rf.modify bt fun r => r.modify k (· + 1)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [Array.size_modify, h1], fun t ht => ?_⟩
  rw [Array.size_modify] at ht
  rw [getElem!_modify]
  by_cases hc : bt = t ∧ bt < rf.size
  · rw [ite_of_true hc, Array.size_modify]
    exact h2 t ht
  · rw [ite_of_false hc]
    exact h2 t ht

theorem addCounts_eq (mtfv : Array UInt16) (bt gs ge : Nat) (rfreq : Array (Array Nat)) :
    addCounts mtfv bt gs ge rfreq = (List.range' gs (ge + 1 - gs)).foldl
      (fun r i => r.modify bt fun r => r.modify mtfv[i]!.toNat (· + 1)) rfreq := by
  unfold addCounts
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

theorem addCounts_shape {n a : Nat} (mtfv : Array UInt16) (bt gs ge : Nat)
    {rf : Array (Array Nat)} (h : Shape n a rf) : Shape n a (addCounts mtfv bt gs ge rf) := by
  rw [addCounts_eq]
  generalize List.range' gs (ge + 1 - gs) = l
  induction l generalizing rf with
  | nil => exact h
  | cons i l ih => exact ih (h.modify bt mtfv[i]!.toNat)

/-- The loop over the groups ends, and the counts it leaves have the shape it started with. -/
theorem groupsLoop_shape (mtfv : Array UInt16) (nGroups alphaSize : Nat)
    (len : Array (Array Nat)) :
    Shape nGroups alphaSize (groupsLoop mtfv nGroups alphaSize len).2.1 := by
  unfold groupsLoop
  refine forIn_loop_rel (β := Array Nat × Array (Array Nat) × Nat)
    (fun s => Shape nGroups alphaSize s.2.1) (fun _ r => Shape nGroups alphaSize r.2.1)
    (fun s => mtfv.size - s.2.2) (groupsBody mtfv nGroups len) ?_ ?_ _
    (shape_replicate nGroups alphaSize)
  · intro b v hb h
    unfold groupsBody at h
    split at h
    · cases h
    · injection h with h
      subst h
      exact hb
  · intro b v hb h
    unfold groupsBody at h
    split at h
    · rename_i hlt
      injection h with h
      subst h
      have hg : groupSize = 50 := rfl
      refine ⟨addCounts_shape mtfv _ _ _ hb, ?_, fun r hr => hr⟩
      show mtfv.size - (min (b.2.2 + groupSize - 1) (mtfv.size - 1) + 1) < mtfv.size - b.2.2
      omega
    · cases h

/-- After any positive number of passes the lengths are those of counts of the right shape. -/
theorem foldl_improve (mtfv : Array UInt16) (nGroups alphaSize : Nat) (l : List Nat)
    (hl : l ≠ []) (init : Array (Array Nat) × Array Nat) :
    ∃ rf, Shape nGroups alphaSize rf ∧
      (l.foldl (fun s _ => improve mtfv nGroups alphaSize s.1) init).1 =
        rf.map (fun f => makeCodeLengths f maxCodeLen) := by
  induction l generalizing init with
  | nil => exact absurd rfl hl
  | cons i t ih =>
    by_cases ht : t = []
    · subst ht
      exact ⟨_, groupsLoop_shape mtfv nGroups alphaSize init.1, rfl⟩
    · exact ih ht _

/-- The tables `choose` returns: the lengths are those `BZ2_hbMakeCodeLengths` makes of the
symbol counts of the `nGroups` tables, each an array of `alphaSize` counts (`compress.c:449-451`),
and the codes are those `BZ2_hbAssignCodes` makes of each table of lengths, from its least and
greatest length (`compress.c:480-492`). -/
theorem choose_eq (mtfv : Array UInt16) (alphaSize : Nat) :
    ∃ rfreq : Array (Array Nat),
      rfreq.size = (choose mtfv alphaSize).nGroups ∧
      (∀ t, t < rfreq.size → rfreq[t]!.size = alphaSize) ∧
      (choose mtfv alphaSize).len = rfreq.map (fun f => makeCodeLengths f maxCodeLen) ∧
      (choose mtfv alphaSize).code = (choose mtfv alphaSize).len.map
        (fun l => assignCodes l (l.foldl min 32) (l.foldl max 0)) := by
  obtain ⟨rf, ⟨hsz, hrf⟩, hlen⟩ := foldl_improve mtfv (numTables mtfv.size) alphaSize
    (List.range' 0 numIters) (by decide) (initialLens (symbolFreq mtfv alphaSize) alphaSize
      mtfv.size (numTables mtfv.size), #[])
  rw [choose_eq_copy, chooseCopy_eq]
  exact ⟨rf, hsz, hrf, hlen, rfl⟩

end Bzip2.Proofs.Huffman.Choose
