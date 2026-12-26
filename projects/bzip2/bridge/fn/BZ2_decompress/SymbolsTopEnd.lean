import fn.BZ2_decompress.SymbolsByte

/-!
# The top of the loop over the symbols

`topOfLoop` with the next symbol read: the end of the block, a run digit, or a byte
(`decompress.c:381-427`); and the end of a run before it (`decompress.c:401-423`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

/-- The clauses of `Mid` name none of these. -/
theorem Mid.set {L g x s m} (h : Mid L g x s m) (a b c d : Bits 32) (sym : Nat) (es : Int)
    (N zvec : Nat) :
    Mid L g { x with nextSym := a, es := b, N := c, zvec := d }
      { s with nextSym := sym, es := es, N := N, zvec := zvec } m := by
  have co := h.core
  have r := h.reader
  have bo := h.body
  have i := h.inv
  have j := i.symbols
  have t := bo.symbols
  have hi : SymInv { s with nextSym := sym, es := es, N := N, zvec := zvec } :=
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
          gBase := t.gBase, gPerm := t.gPerm, zn := t.zn, tables := t.tables,
          unzftab := t.unzftab, mtf := t.mtf, tt := t.tt, ll16 := t.ll16 } }

/-! ## A run digit -/

/-- The run so far: none yet, or within `InvCommon`'s bounds. -/
def RunOk (s : PState) : Prop :=
  (s.es = -1 ∧ s.N = 1) ∨ ((∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N = 2 ^ k) ∧ 0 ≤ s.es ∧ s.es ≤ 2 * s.N)

theorem RunOk.es {s : PState} (h : RunOk s) (lt : s.N < 2097152) : -1 ≤ s.es ∧ s.es ≤ 4194304 := by
  rcases h with ⟨h1, _⟩ | ⟨_, h1, h2⟩ <;> omega

theorem RunOk.next {s : PState} (h : RunOk s) (lt : s.N < 2097152) {sym : Nat} (hs : sym < 2) :
    (∃ k, 1 ≤ k ∧ k ≤ 21 ∧ s.N * 2 = 2 ^ k) ∧ 0 ≤ s.es + ((sym + 1) * s.N : Nat) ∧
      s.es + ((sym + 1) * s.N : Nat) ≤ 2 * (s.N * 2 : Nat) := by
  rcases h with ⟨h1, h2⟩ | h
  · rw [h1, h2]
    refine ⟨⟨1, by omega, by omega, rfl⟩, ?_, ?_⟩ <;> omega
  · have := runDigit_bounds s.N s.es sym h.1 (by omega) h.2 hs
    exact ⟨this.1, this.2.1, by exact_mod_cast this.2.2⟩

theorem run_digit_err {s : PState} (h : 2097152 ≤ s.N) :
    (Next.label <$> runDigit : OM Next).run.run s = (.error .dataError, s) := by
  unfold runDigit Machine.test
  simp only [map_bind]
  rw [run_gets_bind]
  rw [if_pos (decide_eq_true (show s.N ≥ 2 * 1024 * 1024 by omega))]
  rfl

theorem run_digit_ok {s : PState} (h : s.N < 2097152) :
    (Next.label <$> runDigit : OM Next).run.run s =
      (symHead >>= fun _ => (pure (Next.label .mtf3) : OM Next)).run.run
        { s with es := s.es + ((s.nextSym + 1) * s.N : Nat), N := s.N * 2 } := by
  unfold runDigit Machine.test
  simp only [map_bind]
  rw [run_gets_bind]
  rw [if_neg (show ¬ decide (s.N ≥ 2 * 1024 * 1024) = true by
    simp only [decide_eq_true_eq]
    omega)]
  simp only [map_bind, map_pure]
  rfl

/-- **A run digit**, from `bb2879`. -/
theorem digit_end {E L g x s m} (h : Mid L g x s m) (hsym : x.nextSym = n32 s.nextSym)
    (small : s.nextSym < 2) (hN : x.N = n32 s.N) (hes : x.es = i32 s.es) (ok : RunOk s) :
    End E L g 7 s ((Next.label <$> runDigit : OM Next).run.run s) (b2879 L x) m := by
  by_cases big : 2097152 ≤ s.N
  · rw [run_digit_err big]
    have : s.N < 2147483648 := by
      rcases ok with ⟨_, h2⟩ | ⟨⟨k, _, k21, h2⟩, _⟩
      · omega
      · have := Nat.pow_le_pow_right (show 0 < 2 by omega) k21
        omega
    exact (End.error (x' := x) (run_err (E := E) hN big this) h.failed).mono (by omega)
  have lt : s.N < 2097152 := by omega
  obtain ⟨es, N'⟩ := ok.es lt, ok.next lt small
  obtain ⟨pw, e0, e1⟩ := N'
  rw [run_digit_ok lt]
  have s1 := run_digit (E := E) (L := L) (m := m) hN hes hsym small lt es
  refine End.pre (a := 3) (b := 4) s1 ?_
  have M := h.set x.nextSym (i32 (s.es + ((s.nextSym + 1) * s.N : Nat))) (n32 (s.N * 2)) x.zvec
    s.nextSym (s.es + ((s.nextSym + 1) * s.N : Nat)) (s.N * 2) s.zvec
  obtain ⟨y, hy⟩ : ∃ y : Locals,
      y = { x with es := i32 (s.es + ((s.nextSym + 1) * s.N : Nat)), N := n32 (s.N * 2) } :=
    ⟨_, rfl⟩
  have M' : Mid L g y
      { s with es := s.es + ((s.nextSym + 1) * s.N : Nat), N := s.N * 2 } m := by
    rw [hy]
    exact M
  have j := h.inv.symbols
  have t := h.body.symbols
  have gp : x.groupPos = n32 s.groupPos := t.groupPos
  have gn : x.groupNo = n32 (s.groupsUsed - 1) := t.groupNo
  have nS : x.nSelectors = n32 s.nSelectors := h.body.nSelectors
  have ns := h.inv.nSelectors
  have pos := j.groupsUsed_pos
  have gle := j.groupsUsed_le
  refine head_end (y := y) .mtf3 (Or.inl rfl) M' (fun _ => ?_) ?_ ?_ ?_
  · rw [hy]
    exact ⟨⟨rfl, rfl⟩, pw, e0, e1⟩
  · intro a b
    change 0 < s.groupPos at a
    change s.groupPos ≤ 50 at b
    have st := head3_more (E := E) (L := L) (m := m)
      (x := { x with es := i32 (s.es + ((s.nextSym + 1) * s.N : Nat)) })
      (gp := s.groupPos) gp a b (N := s.N) hN lt
    rw [hy]
    exact st.mono (by omega)
  · intro a b
    change s.groupPos = 0 at a
    change s.nSelectors ≤ s.groupsUsed at b
    obtain ⟨x', st⟩ := head3_err (E := E) (L := L) (m := m)
      (x := { x with es := i32 (s.es + ((s.nextSym + 1) * s.N : Nat)) })
      (N := s.N) (gn := s.groupsUsed - 1) (nS := s.nSelectors) hN
      (by show x.groupPos = _; rw [gp]; exact congrArg n32 a) lt gn nS (by omega) (by omega)
      (by omega)
    exact ⟨x', st.mono (by omega)⟩
  · intro g' ml a b sel
    change s.groupPos = 0 at a
    change s.groupsUsed < s.nSelectors at b
    change Sel L m (s.groupsUsed - 1) g' ml at sel
    have st := head3_next (E := E)
      (x := { x with es := i32 (s.es + ((s.nextSym + 1) * s.N : Nat)) })
      (N := s.N) (gn := s.groupsUsed - 1) (nS := s.nSelectors) hN
      (by show x.groupPos = _; rw [gp]; exact congrArg n32 a) lt gn nS (by omega) (by omega) sel
    rw [hy]
    exact st

/-! ## The end of the block's symbols, a digit or a byte -/

theorem top_finish_eq {s : PState} (h : s.nextSym = s.usedBytes.size + 1) :
    topF.run.run s = (.ok .finish, s) := by
  unfold topF
  rw [run_gets_bind]
  dsimp only
  rw [if_pos (beq_iff_eq.mpr h)]
  rfl

theorem top_digit_eq {s : PState} (ne : s.nextSym ≠ s.usedBytes.size + 1) (lt : s.nextSym < 2) :
    topF.run.run s = (Next.label <$> runDigit : OM Next).run.run { s with es := -1, N := 1 } := by
  unfold topF
  rw [run_gets_bind]
  dsimp only
  rw [if_neg (by simpa using ne), if_pos lt]
  rfl

theorem top_byte_eq {s : PState} (ne : s.nextSym ≠ s.usedBytes.size + 1) (ge : ¬ s.nextSym < 2) :
    topF.run.run s = (Next.label <$> byteSym : OM Next).run.run s := by
  unfold topF
  rw [run_gets_bind]
  dsimp only
  rw [if_neg (by simpa using ne), if_neg ge]

/-- What holds of the code of the symbol just read. -/
structure Code (s : PState) : Prop where
  min : s.tables[s.gSel]!.minLen ≤ s.zn
  max : s.zn ≤ 20
  zvec : s.zvec < 2 ^ s.zn

/-- **The top of the loop**, from `bb2871`. -/
theorem top_end {E L g x s m} (h : Mid L g x s m) (hsym : x.nextSym = n32 s.nextSym)
    (le : s.nextSym ≤ s.usedBytes.size + 1) (code : Code s) :
    End E L g 711 s (topF.run.run s) (b2871 L x) m := by
  have eobv : x.EOB = n32 (s.usedBytes.size + 1) := h.body.symbols.eob
  have used := h.inv.used
  by_cases eob : s.nextSym = s.usedBytes.size + 1
  · rw [top_finish_eq eob]
    have st := top_finish (E := E) (L := L) (m := m) hsym (by rw [eobv, eob])
    have q : IsSym .mtf1 := ⟨by decide, by decide⟩
    have rep := h.rep .mtf1 q (fun a => absurd a (by decide)) (fun a => absurd a (by decide))
    have inv := h.inv.invCommon .mtf1 q (fun a => absurd a (by decide))
    have fin := atFinish_of_eob x rep inv eob code.min code.max code.zvec h.state
    exact ⟨_, _, st.mono (by omega), Frame.refl _ _, g, rfl, rfl, rfl, rfl, fin⟩
  by_cases lt : s.nextSym < 2
  · rw [top_digit_eq eob lt]
    have s1 := top_run (E := E) (L := L) (m := m) hsym eobv (by omega) eob lt
    have M := h.set x.nextSym (i32 (-1)) (n32 1) x.zvec s.nextSym (-1) 1 s.zvec
    have d := digit_end (E := E) (x := { x with N := n32 1, es := i32 (-1) })
      (s := { s with es := -1, N := 1 }) M hsym lt rfl rfl (Or.inl ⟨rfl, rfl⟩)
    exact (End.prepend s1 (Frame.refl _ _) rfl d).mono (by omega)
  · rw [top_byte_eq eob lt]
    have s1 := top_byte (E := E) (L := L) (m := m) hsym eobv (by omega) (by omega) eob (by omega)
    exact (End.pre s1 (byte_end h hsym (by omega) (by omega))).mono (by omega)

/-! ## The end of a run -/

/-- The byte of the run. -/
abbrev front (s : PState) : UInt8 := s.usedBytes[(s.mtf.get! 0).toNat]!

/-- The state after a run of `n` copies. -/
def fillS (s : PState) (n : Nat) : PState :=
  { s with
    unzftab := s.unzftab.modify (front s).toNat (· + n.toUInt32),
    tt := pushRun s.tt (front s).toUInt32 n }

theorem run_end_over {s : PState} (h : s.nblockMAX < s.tt.size + (s.es + 1).toNat) :
    (runEnd >>= fun _ => topF).run.run s = (.error .dataError, s) := by
  unfold runEnd
  simp only [bind_assoc]
  rw [run_gets_bind]
  rw [if_pos (show s.tt.size + (s.es + 1).toNat > s.nblockMAX from h)]
  rfl

theorem run_end_fits {s : PState} (h : s.tt.size + (s.es + 1).toNat ≤ s.nblockMAX) :
    (runEnd >>= fun _ => topF).run.run s = topF.run.run (fillS s (s.es + 1).toNat) := by
  unfold runEnd
  simp only [bind_assoc]
  rw [run_gets_bind]
  rw [if_neg (show ¬ s.tt.size + (s.es + 1).toNat > s.nblockMAX by omega)]
  rfl

/-- **The end of a run**, from `bb3100`. -/
theorem fill_end {E L g x s m} (h : Mid L g x s m) (hsym : x.nextSym = n32 s.nextSym)
    (le : s.nextSym ≤ s.usedBytes.size + 1) (code : Code s) (hes : x.es = i32 s.es)
    (es0 : 0 ≤ s.es) (es1 : s.es ≤ 4194304) :
    End E L g 14000000 s ((runEnd >>= fun _ => topF).run.run s) (b3100 L x) m := by
  have j := h.inv.symbols
  have y := h.body.symbols
  have used := h.inv.used
  have l9 := h.inv.level.2
  have cap900 := SymInv.cap_le j l9
  have nle := j.nblock_le
  have capeq : cap s = s.nblockMAX := j.nblockMAX.symm
  obtain ⟨e, he⟩ : ∃ e : Nat, (e : Int) = s.es := ⟨s.es.toNat, Int.toNat_of_nonneg es0⟩
  obtain ⟨n, hn⟩ : ∃ n, n = e + 1 := ⟨_, rfl⟩
  have en : (s.es + 1).toNat = n := by omega
  have hc : (s.mtf.get! 0).toNat < s.usedBytes.size := j.mtf_used 0 (by omega)
  obtain ⟨u, hu⟩ : ∃ u, u = (front s).toNat := ⟨_, rfl⟩
  have u256 : u < 256 := by
    rw [hu]
    exact UInt8.toNat_lt _
  obtain ⟨base, mm⟩ := y.mtf
  have ese : x.es = n32 e := by rw [hes, ← he]; exact i32_natCast e
  have s1 := run_count (E := E) h mm hc ese (by omega)
  change Steps E 1 (b3100 L x) m
    (fillHead L { x with es := n32 (e + 1) } s.small (front s).toNat)
    (putUnz L m (front s).toNat (s.unzftab[(front s).toNat]! + (e + 1).toUInt32).toBitVec) at s1
  rw [← hu, ← hn] at s1
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = putUnz L m u (s.unzftab[u]! + n.toUInt32).toBitVec := ⟨_, rfl⟩
  rw [← hm1] at s1
  have nbv : x.nblock = n32 s.tt.size := y.nblock
  have filledEq : ({ x with es := n32 n } : Locals) = filled x n s.tt.size := by
    unfold filled
    rw [← nbv]
  rw [filledEq] at s1
  have max : x.nblockMAX = n32 (cap s) := by rw [capeq]; exact y.nblockMAX
  have F1 : Frame (AppW L s) m m1 := by
    rw [hm1]
    exact putUnz_frame L s m u _ u256
  have A1 : Arr L m1 s.small (cap s) := by
    have a := h.arr
    have ap := a.apart
    refine ⟨F1.reg a.D, a.dal, a.tal, a.cap_le, F1.reg a.reg, a.apart, ?_⟩
    rw [hm1]
    refine a.ptr.put ?_
    rw [encodePtr_length, enc32_length]
    unfold Disj
    cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have own : ∀ m2, Frame (ArrW L s.small (cap s)) m1 m2 → Frame (Own L s) m m2 := by
    intro m2 F2
    exact (F1.mono (appW_own h)).trans
      (F2.mono fun b k c => appW_own h b k (Or.inr (Or.inr c)))
  by_cases ovr : s.nblockMAX < s.tt.size + n
  · rw [run_end_over (by rw [en]; exact ovr)]
    obtain ⟨x', m2, s2, F2⟩ := fill_over E L x s.small (cap s) u u256 max (cap s - s.tt.size) n
      s.tt.size m1 A1 (by omega) (by omega) (by omega)
    refine ⟨_, _, (s1.trans s2).mono (by omega), own m2 F2, x', rfl,
      h.failed.frame (F1.trans (F2.mono fun _ _ c => Or.inr (Or.inr c))) fun k c => ?_⟩
    have ap := h.arr.apart
    rcases c with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨e, c1, c2⟩
    · omega
    · omega
    · unfold Disj at ap
      revert ap c1 c2
      cases s.small <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro ap c1 c2 <;> omega
  have fits : s.tt.size + n ≤ s.nblockMAX := by omega
  obtain ⟨m2, s2, F2, new, old⟩ := fill_fits E L x s.small (cap s) u u256 max n s.tt.size m1 A1
    (by omega)
  have W := Mid.write h (n32 0) u256 fits hm1 F2 new old
  have es : fillS s n =
      { s with unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n } := by
    subst hu
    unfold fillS
    rw [toUInt32_toNat]
  rw [run_end_fits (by rw [en]; exact fits), en, es]
  have W' : Mid L g (filled x 0 (s.tt.size + n))
      { s with unzftab := unzAdd s.unzftab u n, tt := pushRun s.tt u.toUInt32 n } m2 := W
  have t := top_end (E := E) (x := filled x 0 (s.tt.size + n)) W' hsym le
    ⟨code.min, code.max, code.zvec⟩
  exact (End.prepend (s1.trans s2) (own m2 F2) (s := s) rfl t).mono (by omega)

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
