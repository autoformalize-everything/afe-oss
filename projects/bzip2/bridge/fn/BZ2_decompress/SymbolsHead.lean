import fn.BZ2_decompress.SymbolsState
import fn.BZ2_decompress.SymbolsTop

/-!
# The head of `GET_MTF_VAL`

`symHead` (`decompress.c:76-88`) ends the arms of the symbols that go on to the next symbol.
`head_end` takes the Oracle through it, given the blocks that do the same.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- The next selector's group is taken. -/
def nextS (s : PState) : PState :=
  { s with groupsUsed := s.groupsUsed + 1, groupPos := 50, gSel := s.selector[s.groupsUsed]! }

/-- One symbol of the group is taken. -/
def headS (s : PState) : PState :=
  { s with groupPos := s.groupPos - 1, zn := s.tables[s.gSel]!.minLen }

theorem symHead_same {s : PState} (h : s.groupPos ≠ 0) :
    symHead.run.run s = (.ok (), headS s) := by
  have e : (s.groupPos == 0) = false := by simpa using h
  unfold symHead
  rw [run_gets_bind]
  simp only [e, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem symHead_err {s : PState} (h0 : s.groupPos = 0) (h : s.nSelectors ≤ s.groupsUsed) :
    symHead.run.run s = (.error .dataError, s) := by
  have e : (s.groupPos == 0) = true := by simpa using h0
  unfold symHead
  rw [run_gets_bind]
  simp only [e, ↓reduceIte]
  unfold Machine.test
  rw [run_gets_bind]
  rw [if_pos (decide_eq_true (show s.groupsUsed ≥ s.nSelectors from h))]
  rfl

theorem symHead_next {s : PState} (h0 : s.groupPos = 0) (h : s.groupsUsed < s.nSelectors) :
    symHead.run.run s = (.ok (), headS (nextS s)) := by
  have e : (s.groupPos == 0) = true := by simpa using h0
  unfold symHead
  rw [run_gets_bind]
  simp only [e, ↓reduceIte]
  unfold Machine.test
  rw [run_gets_bind]
  rw [if_neg (show ¬ decide (s.groupsUsed ≥ s.nSelectors) = true by
    simp only [decide_eq_true_eq]
    omega)]
  rfl

/-- `>>=` of the Oracle's monad, on a state. -/
theorem run_om_bind {α β : Type} (x : OM α) (f : α → OM β) (s : PState) :
    (x >>= f).run.run s =
      match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  have e : (x >>= f).run.run s = (ExceptT.bindCont f (x.run.run s).1).run (x.run.run s).2 := rfl
  rw [e]
  rcases x.run.run s with ⟨a, s'⟩
  cases a <;> rfl

theorem run_head (s : PState) (q : Pc) :
    (symHead >>= fun _ => (pure (Next.label q) : OM Next)).run.run s =
      match symHead.run.run s with
      | (.ok _, s') => (.ok (.label q), s')
      | (.error e, s') => (.error e, s') := by
  rw [run_om_bind]
  rcases symHead.run.run s with ⟨a, s'⟩
  cases a <;> rfl

/-! ## The state after -/

theorem Mid.head {L g y s m} (h : Mid L g y s m) (hp : s.groupPos ≠ 0) :
    Mid L g (headLocals y s.groupPos) (headS s) m := by
  have c := h.core
  have r := h.reader
  have b := h.body
  have i := h.inv
  have j := i.symbols
  have t := b.symbols
  have lt := j.groupPos_lt
  have hi : SymInv (headS s) :=
    { tables_size := j.tables_size, tables_ok := j.tables_ok, groupsUsed_pos := j.groupsUsed_pos,
      groupsUsed_le := j.groupsUsed_le,
      groupPos_lt := by
        show s.groupPos - 1 < 50
        omega,
      gSel := j.gSel, nblockMAX := j.nblockMAX, nblock_le := j.nblock_le, tt_lt := j.tt_lt,
      unzftab_size := j.unzftab_size, unzftab_le := j.unzftab_le, histogram := j.histogram,
      mtf_size := j.mtf_size, mtf_onto := j.mtf_onto, mtf_used := j.mtf_used }
  refine ⟨c.congr rfl rfl rfl rfl rfl,
    ⟨r.buff, r.live, r.availIn, r.totalLo, r.totalHi, r.cursor,
      fun l => let i := r.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_,
    ⟨i.pos_le, i.inEnd_le, i.avail, i.bsLive, i.inUse16_size, i.level, i.arrays, i.origPtr,
      i.used, i.nGroups, i.nSelectors, i.selector, hi⟩, h.state⟩
  exact
    { level := b.level, blockCrc := b.blockCrc, randomised := b.randomised, origPtr := b.origPtr,
      seqToUnseq := b.seqToUnseq, nSelectors := b.nSelectors, selector := b.selector,
      symbols :=
        { eob := t.eob, nblockMAX := t.nblockMAX, nblock := t.nblock, groupNo := t.groupNo,
          groupPos := rfl, gSel := t.gSel, gMinlen := t.gMinlen, gLimit := t.gLimit,
          gBase := t.gBase, gPerm := t.gPerm, zn := t.gMinlen, tables := t.tables,
          unzftab := t.unzftab, mtf := t.mtf, tt := t.tt, ll16 := t.ll16 } }

/-- The group number of `nextS`, its table and what the blocks read for it. -/
theorem Mid.sel {L g y s m} (h : Mid L g y s m) (hn : s.groupsUsed < s.nSelectors) :
    s.selector[s.groupsUsed]! < s.nGroups ∧
      Sel L m (s.groupsUsed - 1) s.selector[s.groupsUsed]!
        s.tables[s.selector[s.groupsUsed]!]!.minLen := by
  have i := h.inv
  have j := i.symbols
  have pos := j.groupsUsed_pos
  have ns := i.nSelectors
  have sz := i.selector.1
  have lt : s.selector[s.groupsUsed]! < s.nGroups := i.selector.2 _ (by omega)
  have ng := i.nGroups
  have e : s.groupsUsed - 1 + 1 = s.groupsUsed := by omega
  refine ⟨lt, ⟨h.core.dreg, h.core.dalign, by omega, by omega, ?_, ?_⟩⟩
  · rw [e]
    exact h.body.selector _ (by omega)
  · exact (h.body.symbols.tables _ lt).minLen

theorem Mid.next {L g y s m} (h : Mid L g y s m) (hn : s.groupsUsed < s.nSelectors) :
    Mid L g (headLocals (nextGroup L y (s.groupsUsed - 1) s.selector[s.groupsUsed]!
      s.tables[s.selector[s.groupsUsed]!]!.minLen) 50) (headS (nextS s)) m := by
  have c := h.core
  have r := h.reader
  have b := h.body
  have i := h.inv
  have j := i.symbols
  have t := b.symbols
  have pos := j.groupsUsed_pos
  have hi : SymInv (headS (nextS s)) :=
    { tables_size := j.tables_size, tables_ok := j.tables_ok,
      groupsUsed_pos := by
        show 1 ≤ s.groupsUsed + 1
        omega,
      groupsUsed_le := by
        show s.groupsUsed + 1 ≤ s.nSelectors
        omega,
      groupPos_lt := by
        show 50 - 1 < 50
        omega,
      gSel := by
        show s.selector[s.groupsUsed]! = s.selector[s.groupsUsed + 1 - 1]!
        rw [Nat.add_sub_cancel],
      nblockMAX := j.nblockMAX, nblock_le := j.nblock_le, tt_lt := j.tt_lt,
      unzftab_size := j.unzftab_size, unzftab_le := j.unzftab_le, histogram := j.histogram,
      mtf_size := j.mtf_size, mtf_onto := j.mtf_onto, mtf_used := j.mtf_used }
  have r' : Reader L g (headS (nextS s)) m :=
    ⟨r.buff, r.live, r.availIn, r.totalLo, r.totalHi, r.cursor,
      fun l => let i := r.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
  refine ⟨c.congr rfl rfl rfl rfl rfl, r', ?_,
    ⟨i.pos_le, i.inEnd_le, i.avail, i.bsLive, i.inUse16_size, i.level, i.arrays, i.origPtr,
      i.used, i.nGroups, i.nSelectors, i.selector, hi⟩, h.state⟩
  exact
    { level := b.level, blockCrc := b.blockCrc, randomised := b.randomised, origPtr := b.origPtr,
      seqToUnseq := b.seqToUnseq, nSelectors := b.nSelectors, selector := b.selector,
      symbols :=
        { eob := t.eob, nblockMAX := t.nblockMAX, nblock := t.nblock,
          groupNo := by
            show n32 (s.groupsUsed - 1 + 1) = BitVec.ofNat 32 (s.groupsUsed + 1 - 1)
            rw [Nat.add_sub_cancel, Nat.sub_add_cancel pos],
          groupPos := rfl, gSel := rfl, gMinlen := rfl, gLimit := rfl, gBase := rfl,
          gPerm := rfl, zn := rfl, tables := t.tables, unzftab := t.unzftab, mtf := t.mtf,
          tt := t.tt, ll16 := t.ll16 } }

/-! ## The stretch -/

/-- `GET_MTF_VAL`'s head, at the label `q` of the next symbol. The blocks from `l` do one of
three things, by `groupPos` and the selectors left. -/
theorem head_end {E L g y s m} {l : Label} {K : Nat} (q : Pc) (hq : q = .mtf3 ∨ q = .mtf5)
    (h : Mid L g y s m)
    (hrun : idx q = 28 ∨ idx q = 29 → (y.es = BitVec.ofInt 32 s.es ∧ y.N = BitVec.ofNat 32 s.N) ∧
      (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N)
    (same : 0 < s.groupPos → s.groupPos ≤ 50 →
      Steps E K l m (labelBlock L (headLocals y s.groupPos) q) m)
    (err : s.groupPos = 0 → s.nSelectors ≤ s.groupsUsed →
      ∃ x', Steps E K l m (exitBlock L x' (retCode .dataError)) m)
    (next : ∀ g' ml, s.groupPos = 0 → s.groupsUsed < s.nSelectors →
      Sel L m (s.groupsUsed - 1) g' ml →
      Steps E K l m (labelBlock L (headLocals (nextGroup L y (s.groupsUsed - 1) g' ml) 50) q) m) :
    End E L g K s ((symHead >>= fun _ => (pure (Next.label q) : OM Next)).run.run s) l m := by
  have hs : IsSym q := by rcases hq with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have lt := h.inv.symbols.groupPos_lt
  have finish : ∀ (y' : Locals) (s' : PState), Mid L g y' s' m → s'.zn = s'.tables[s'.gSel]!.minLen →
      s'.es = s.es → s'.N = s.N → y'.es = y.es → y'.N = y.N →
      Steps E K l m (labelBlock L y' q) m →
      End E L g K s (.ok (.label q), s') l m := by
    intro y' s' M zn es N yes yN st
    have rr : idx q = 28 ∨ idx q = 29 →
        (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s'.N = 2 ^ k) ∧ 0 ≤ s'.es ∧ s'.es ≤ 2 * s'.N := by
      rw [es, N]
      exact fun a => (hrun a).2
    have rep : Rep L g q y' s' m := M.rep q hs (by
      rw [es, N, yes, yN]
      exact fun a => (hrun a).1) (fun a => by
      rcases hq with rfl | rfl <;> exact absurd a (by decide))
    have inv : Inv q s' := by
      refine ⟨M.inv.invCommon q hs rr, fun _ _ => zn, fun a => ?_, fun a => by cases a⟩
      rcases hq with rfl | rfl <;> exact absurd a (by decide)
    exact ⟨_, _, st, Frame.refl _ _, post_label q _ rfl inv rep⟩
  rw [run_head]
  by_cases c : s.groupPos = 0
  · by_cases d : s.groupsUsed < s.nSelectors
    · rw [symHead_next c d]
      obtain ⟨_, sel⟩ := h.sel d
      have M := h.next d
      exact finish _ _ M rfl rfl rfl rfl rfl (next _ _ c d sel)
    · rw [symHead_err c (by omega)]
      obtain ⟨x', st⟩ := err c (by omega)
      exact End.error st h.failed
  · rw [symHead_same c]
    exact finish _ _ (h.head c) rfl rfl rfl rfl rfl (same (by omega) (by omega))

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
