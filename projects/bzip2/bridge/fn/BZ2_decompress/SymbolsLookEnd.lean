import fn.BZ2_decompress.SymbolsLookup
import fn.BZ2_decompress.SymbolsTopEnd

/-!
# The code of a symbol against its table

The loop of `GET_MTF_VAL` after a bit is read (`decompress.c:90-101`), with what follows a
symbol at each of its second labels: `lookupF label2`, from `bb2770`, `bb2993` and `bb3466`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- What holds of the code so far, when it is compared with the limit of its length. -/
structure LookOk (s : PState) : Prop where
  min : s.tables[s.gSel]!.minLen ≤ s.zn
  max : s.zn ≤ 21
  zvec : s.zvec < 2 ^ s.zn
  above : s.tables[s.gSel]!.minLen < s.zn →
    2 * (s.tables[s.gSel]!.limit[s.zn - 1]! + 1) ≤ (s.zvec : Int)

/-- A second label of `GET_MTF_VAL`. -/
def Second (q : Pc) : Prop := q = .mtf2 ∨ q = .mtf4 ∨ q = .mtf6

theorem Second.sym {q} (h : Second q) : IsSym q := by
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- `zn++`. -/
theorem Mid.setZn {L g x s m} (h : Mid L g x s m) (zn : Nat) :
    Mid L g { x with zn := n32 zn } { s with zn := zn } m := by
  have co := h.core
  have r := h.reader
  have bo := h.body
  have i := h.inv
  have j := i.symbols
  have t := bo.symbols
  have hi : SymInv { s with zn := zn } :=
    { tables_size := j.tables_size, tables_ok := j.tables_ok, groupsUsed_pos := j.groupsUsed_pos,
      groupsUsed_le := j.groupsUsed_le, groupPos_lt := j.groupPos_lt, gSel := j.gSel,
      nblockMAX := j.nblockMAX, nblock_le := j.nblock_le, tt_lt := j.tt_lt,
      unzftab_size := j.unzftab_size, unzftab_le := j.unzftab_le, histogram := j.histogram,
      mtf_size := j.mtf_size, mtf_onto := j.mtf_onto, mtf_used := j.mtf_used }
  refine ⟨co.congr rfl rfl rfl rfl rfl,
    ⟨r.buff, r.live, r.availIn, r.totalLo, r.totalHi, r.cursor,
      fun l => let i := r.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_,
    ⟨i.pos_le, i.inEnd_le, i.avail, i.bsLive, i.inUse16_size, i.level, i.arrays, i.origPtr,
      i.used, i.nGroups, i.nSelectors, i.selector, hi⟩, h.state⟩
  exact
    { level := bo.level, blockCrc := bo.blockCrc, randomised := bo.randomised,
      origPtr := bo.origPtr, seqToUnseq := bo.seqToUnseq, nSelectors := bo.nSelectors,
      selector := bo.selector,
      symbols :=
        { eob := t.eob, nblockMAX := t.nblockMAX, nblock := t.nblock, groupNo := t.groupNo,
          groupPos := t.groupPos, gSel := t.gSel, gMinlen := t.gMinlen, gLimit := t.gLimit,
          gBase := t.gBase, gPerm := t.gPerm, zn := rfl, tables := t.tables,
          unzftab := t.unzftab, mtf := t.mtf, tt := t.tt, ll16 := t.ll16 } }

/-- `zj` is a temporary: no clause names it. -/
theorem Mid.setZj {L g x s m} (h : Mid L g x s m) (zj : Bits 32) :
    Mid L g { x with zj := zj } s m := by
  have bo := h.body
  have t := bo.symbols
  exact
    ⟨h.core, h.reader,
      { level := bo.level, blockCrc := bo.blockCrc, randomised := bo.randomised,
        origPtr := bo.origPtr, seqToUnseq := bo.seqToUnseq, nSelectors := bo.nSelectors,
        selector := bo.selector,
        symbols :=
          { eob := t.eob, nblockMAX := t.nblockMAX, nblock := t.nblock, groupNo := t.groupNo,
            groupPos := t.groupPos, gSel := t.gSel, gMinlen := t.gMinlen, gLimit := t.gLimit,
            gBase := t.gBase, gPerm := t.gPerm, zn := t.zn, tables := t.tables,
            unzftab := t.unzftab, mtf := t.mtf, tt := t.tt, ll16 := t.ll16 } },
      h.inv, h.state⟩

theorem look_long {q : Pc} {s : PState} (h : 20 < s.zn) :
    (lookupF q).run.run s = (.error .dataError, s) := by
  unfold lookupF
  rw [run_gets_bind]
  dsimp only
  rw [if_pos (show s.zn > Bzip2.Oracle.Decompress.Huffman.longestCode from h)]
  rfl

theorem look_more {q : Pc} {s : PState} (h : s.zn ≤ 20)
    (gt : ¬ (s.zvec : Int) ≤ s.tables[s.gSel]!.limit[s.zn]!) :
    (lookupF q).run.run s = (.ok (.label q), { s with zn := s.zn + 1 }) := by
  unfold lookupF
  rw [run_gets_bind]
  dsimp only
  rw [if_neg (show ¬ s.zn > Bzip2.Oracle.Decompress.Huffman.longestCode by
    show ¬ 20 < s.zn
    omega), if_neg gt]
  rfl

theorem look_found {q : Pc} {s : PState} (h : s.zn ≤ 20)
    (le : (s.zvec : Int) ≤ s.tables[s.gSel]!.limit[s.zn]!)
    (lo : 0 ≤ (s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]!)
    (hi : (s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]! < 258) :
    (lookupF q).run.run s =
      (afterSymF q
        s.tables[s.gSel]!.perm[((s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]!).toNat]!).run.run
          s := by
  unfold lookupF
  rw [run_gets_bind]
  dsimp only
  rw [if_neg (show ¬ s.zn > Bzip2.Oracle.Decompress.Huffman.longestCode by
    show ¬ 20 < s.zn
    omega), if_pos le, if_neg]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
  refine ⟨by omega, ?_⟩
  show ¬ (258 : Int) ≤ _
  omega

theorem after_top {q : Pc} {s : PState} {sym : Nat} (h : q ≠ .mtf4) :
    (afterSymF q sym).run.run s = topF.run.run { s with nextSym := sym } := by
  unfold afterSymF
  rw [run_modify_bind]
  rw [if_neg (by simpa using h)]

theorem after_digit {s : PState} {sym : Nat} (h : sym < 2) :
    (afterSymF .mtf4 sym).run.run s =
      (Next.label <$> runDigit : OM Next).run.run { s with nextSym := sym } := by
  unfold afterSymF
  rw [run_modify_bind]
  rw [if_pos (by rfl), if_pos h]

theorem after_end {s : PState} {sym : Nat} (h : ¬ sym < 2) :
    (afterSymF .mtf4 sym).run.run s =
      (runEnd >>= fun _ => topF).run.run { s with nextSym := sym } := by
  unfold afterSymF
  rw [run_modify_bind]
  rw [if_pos (by rfl), if_neg h]

/-- **The lookup**, given the blocks at its head: what they do when the code is too long, when it
is above the limit, and when it is a symbol. -/
theorem look_gen {E L g x s m} {l : Label} (q : Pc) (hq : Second q) (h : Mid L g x s m)
    (ok : LookOk s) (hzv : x.zvec = n32 s.zvec)
    (run : q = .mtf4 → (x.es = i32 s.es ∧ x.N = n32 s.N) ∧
      (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N)
    (long : 20 < s.zn → Steps E 1 l m (exitBlock L x (retCode .dataError)) m)
    (more : ∀ lim bas, Tab L x m s.gSel s.zn s.zvec lim bas → lim < (s.zvec : Int) →
      Steps E 3 l m (labelBlock L { x with zn := n32 (s.zn + 1) } q) m)
    (found : ∀ lim bas sym, Tab L x m s.gSel s.zn s.zvec lim bas →
      Found L m s.gSel s.zvec bas sym → (s.zvec : Int) ≤ lim → sym ≤ s.usedBytes.size + 1 →
      Code s → End E L g 20000000 s ((afterSymF q sym).run.run s) l m) :
    End E L g 20000000 s ((lookupF q).run.run s) l m := by
  have gl := h.inv.gSel_lt
  have ng := h.inv.nGroups
  have tok := h.inv.table
  have tm := h.body.symbols.tables _ gl
  have used := h.inv.used
  by_cases c : 20 < s.zn
  · rw [look_long c]
    exact (End.error (x' := x) (long c) h.failed).mono (by omega)
  have zn20 : s.zn ≤ 20 := by omega
  have zv : s.zvec < 2097152 := by
    have := ok.zvec
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) zn20
    omega
  have tab : Tab L x m s.gSel s.zn s.zvec s.tables[s.gSel]!.limit[s.zn]!
      s.tables[s.gSel]!.base[s.zn]! :=
    { D := h.core.dreg, dal := h.core.dalign, hG := by omega, hzn := zn20, hv := zv,
      zn_ := h.body.symbols.zn, zvec := hzv, gLimit := h.body.symbols.gLimit,
      gBase := h.body.symbols.gBase, gPerm := h.body.symbols.gPerm,
      limit := tm.limit _ (by omega), base := tm.base _ (by omega),
      lim_range := tok.limit_bound _ (by omega), bas_range := tok.base_bound _ (by omega) }
  by_cases le : (s.zvec : Int) ≤ s.tables[s.gSel]!.limit[s.zn]!
  · have idx := tok.index s.zn s.zvec ok.min zn20 (fun _ => Int.natCast_nonneg _) ok.above le
    obtain ⟨lo, hi⟩ := idx
    have hi' : (s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]! < 258 := by omega
    obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]! :=
      ⟨_, Int.toNat_of_nonneg lo⟩
    have kv : ((s.zvec : Int) - s.tables[s.gSel]!.base[s.zn]!).toNat = k := by omega
    have klt : k < s.usedBytes.size + 2 := by omega
    have plt := tok.perm_lt k klt
    rw [look_found zn20 le lo hi', kv]
    refine found _ _ _ tab ⟨lo, hi', ?_⟩ le (by omega) ⟨ok.min, zn20, ok.zvec⟩
    rw [kv]
    exact tm.perm k klt
  rw [look_more zn20 le]
  have st := (more _ _ tab (by omega)).mono (show 3 ≤ 20000000 by omega)
  have M := h.setZn (s.zn + 1)
  have min := ok.min
  have rr : idx q = 28 ∨ idx q = 29 →
      (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N := by
    intro a
    rcases hq with rfl | rfl | rfl
    · exact absurd a (by decide)
    · exact (run rfl).2
    · exact absurd a (by decide)
  have rep : Rep L g q { x with zn := n32 (s.zn + 1) } { s with zn := s.zn + 1 } m := by
    refine M.rep q hq.sym (fun a => ?_) (fun _ => hzv)
    rcases hq with rfl | rfl | rfl
    · exact absurd a (by decide)
    · exact (run rfl).1
    · exact absurd a (by decide)
  have inv : Inv q { s with zn := s.zn + 1 } := by
    refine ⟨M.inv.invCommon q hq.sym rr, fun a => ?_, fun _ => ?_, fun a => by cases a⟩
    · rcases hq with rfl | rfl | rfl <;> exact absurd a (by decide)
    · refine ⟨show s.tables[s.gSel]!.minLen < s.zn + 1 by omega, show s.zn + 1 ≤ 21 by omega,
        ?_, ?_⟩
      · show s.zvec < 2 ^ (s.zn + 1 - 1)
        rw [Nat.add_sub_cancel]
        exact ok.zvec
      · show s.tables[s.gSel]!.limit[s.zn + 1 - 1]! < (s.zvec : Int)
        rw [Nat.add_sub_cancel]
        omega
  exact ⟨_, _, st, Frame.refl _ _, post_label q _ rfl inv rep⟩

/-- After the first symbol and after a byte: the loop goes on. -/
theorem sym_top {E L g x s m l} {q : Pc} (ne : q ≠ .mtf4) (h : Mid L g x s m) {sym : Nat}
    (le : sym ≤ s.usedBytes.size + 1) (code : Code s)
    (st : Steps E 5 l m (b2871 L { x with nextSym := n32 sym }) m) :
    End E L g 20000000 s ((afterSymF q sym).run.run s) l m := by
  rw [after_top ne]
  have M := h.set (n32 sym) x.es x.N x.zvec sym s.es s.N s.zvec
  have t := top_end (E := E) (x := { x with nextSym := n32 sym }) (s := { s with nextSym := sym })
    M rfl le ⟨code.min, code.max, code.zvec⟩
  exact (End.prepend st (Frame.refl _ _) (s := s) rfl t).mono (by omega)

theorem look1_end {E L g x s m} (h : Mid L g x s m) (ok : LookOk s)
    (hzv : x.zvec = n32 s.zvec) :
    End E L g 20000000 s ((lookupF .mtf2).run.run s) (b2770 L x) m := by
  have zn : x.zn = n32 s.zn := h.body.symbols.zn
  have max := ok.max
  refine look_gen .mtf2 (Or.inl rfl) h ok hzv (fun a => by cases a) ?_ ?_ ?_
  · intro a
    exact look1_err zn a (by omega)
  · intro lim bas t a
    exact look1_more t a
  · intro lim bas sym t f a le code
    exact sym_top (by decide) h le code (look1_found t f a)

theorem look5_end {E L g x s m} (h : Mid L g x s m) (ok : LookOk s)
    (hzv : x.zvec = n32 s.zvec) :
    End E L g 20000000 s ((lookupF .mtf6).run.run s) (b3466 L x) m := by
  have zn : x.zn = n32 s.zn := h.body.symbols.zn
  have max := ok.max
  refine look_gen .mtf6 (Or.inr (Or.inr rfl)) h ok hzv (fun a => by cases a) ?_ ?_ ?_
  · intro a
    exact look5_err zn a (by omega)
  · intro lim bas t a
    exact look5_more t a
  · intro lim bas sym t f a le code
    exact sym_top (by decide) h le code (look5_found t f a)

theorem look3_end {E L g x s m} (h : Mid L g x s m) (ok : LookOk s)
    (hzv : x.zvec = n32 s.zvec) (hes : x.es = i32 s.es) (hN : x.N = n32 s.N)
    (bnd : (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N) :
    End E L g 20000000 s ((lookupF .mtf4).run.run s) (b2993 L x) m := by
  have zn : x.zn = n32 s.zn := h.body.symbols.zn
  have max := ok.max
  refine look_gen .mtf4 (Or.inr (Or.inl rfl)) h ok hzv (fun _ => ⟨⟨hes, hN⟩, bnd⟩) ?_ ?_ ?_
  · intro a
    exact look3_err zn a (by omega)
  · intro lim bas t a
    exact look3_more t a
  · intro lim bas sym t f a le code
    have used := h.inv.used
    have st := look3_found (E := E) t f a (show sym < 4294967296 by omega)
    have M := h.set (n32 sym) x.es x.N x.zvec sym s.es s.N s.zvec
    by_cases small : sym < 2
    · rw [if_pos small] at st
      rw [after_digit small]
      have d := digit_end (E := E) (x := { x with nextSym := n32 sym })
        (s := { s with nextSym := sym }) M rfl small hN hes (Or.inr bnd)
      exact (End.prepend st (Frame.refl _ _) (s := s) rfl d).mono (by omega)
    · rw [if_neg small] at st
      rw [after_end small]
      have es1 : s.es ≤ 4194304 := by
        obtain ⟨⟨k, _, k21, hk⟩, _, h2⟩ := bnd
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) k21
        omega
      have d := fill_end (E := E) (x := { x with nextSym := n32 sym })
        (s := { s with nextSym := sym }) M rfl le ⟨code.min, code.max, code.zvec⟩ hes bnd.2.1 es1
      exact (End.prepend st (Frame.refl _ _) (s := s) rfl d).mono (by omega)

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
