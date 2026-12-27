import fn.BZ2_bzDecompress.BetweenState

/-!
# `BZ2_bzDecompress`: the relation after a parser call

`parsed o r` is the Oracle's state after `Parser.run` has returned `r`, as `loop` takes it
(`oracle/Bzip2/Oracle/Stream/Decompress.lean:118-131`): the output stage for a block, `idle` at
the end of the stream, `halted` after an error.

**`Handle.parsed`**: a `BZ2_decompress` call (`CallPost`) from the memory `Between` describes,
which `Handle` holds in the parsing stage, leaves the relation with `parsed` of what the Oracle's
parser returns.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Decompress.Block
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.Bwt.Links (cum cumArr)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv InvCommon Body Saved At Reg
  Frame GrowingFrame Preserves Bytes Disj cap idx pcCode IntBytes FirstByte Arr32 LLT Nib
  Related smallLinks smallState fastState related_start Failed CallPost Result Between Rep Core
  Own Reach WorkBytes Placed Workspaces FastExit SmallExit ExitState SaveW retCode kept
  kept_fields enc32_length encodePtr_length boolByte block bump)

/-! ## The Oracle's state after the parser -/

/-- The Oracle's state after `Parser.run` returned `r` from `o` (`Decompress.lean:118-131`). -/
def parsed (o : OState) (r : Ret × PState) : OState :=
  match r.1 with
  | .needInput => { o with parser := r.2 }
  | .block out => { o with stage := .output, parser := r.2, out := out }
  | .streamEnd => { o with stage := .idle, parser := r.2 }
  | .dataError => State.halt { o with parser := r.2 } .dataError
  | .dataErrorMagic => State.halt { o with parser := r.2 } .dataErrorMagic
  | .memError => State.halt { o with parser := r.2 } .memError

/-- The relation does not read the parser's input: `stepAt` clears it on return
(`Decompress.lean:153-154`). -/
theorem Handle.idle_parser {L g s m} (h : Handle L g s m) :
    Handle L g { s with parser := idleParser s.parser } m := by
  unfold Handle at h ⊢
  cases hst : s.stage with
  | parsing =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.input ByteArray.empty 0 0 {}⟩ }
  | output =>
    simp only [hst] at h ⊢
    obtain ⟨x, r⟩ := h.resume
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.input ByteArray.empty 0 0 {}⟩
        block := h.block }
  | idle =>
    simp only [hst] at h ⊢
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state }
  | halted status =>
    simp only [hst] at h ⊢
    exact { h with
      blocks := h.blocks.like rfl }

/-! ## What `Preserves` and the death of `pos` keep -/

theorem at_preserves {W : Nat → Nat → Prop} {m m' : Mem} {b o : Nat} {bs : List Byte}
    (P : Preserves W m m') (h : At m b o bs) (free : ∀ k, o ≤ k → k < o + bs.length → ¬ W b k) :
    At m' b o bs := by
  obtain ⟨x, hb, hs, he⟩ := h
  obtain ⟨y, hy, _, _, _, hz, _, hk⟩ := P b x hb
  exact ⟨y, hy, by rw [hz]; exact hs,
    fun k c => (hk _ (free _ (by omega) (by omega))).trans (he k c)⟩

theorem reg_preserves {W : Nat → Nat → Prop} {m m' : Mem} {b o n : Nat}
    (P : Preserves W m m') (h : Reg m b o n) : Reg m' b o n := by
  obtain ⟨x, hb, hl, hw, hs⟩ := h
  obtain ⟨y, hy, hl', hw', _, hz, _, _⟩ := P b x hb
  exact ⟨y, hy, hl'.trans hl, hw'.trans hw, by rw [hz]; exact hs⟩

theorem usable_preserves {W : Nat → Nat → Prop} {m m' : Mem} {p : Ptr}
    (P : Preserves W m m') (h : Usable m p) : Usable m' p := by
  cases p with
  | mem b o =>
    obtain ⟨x, hb, hl⟩ := h
    obtain ⟨y, hy, hl', _⟩ := P b x hb
    exact ⟨y, hy, hl'.trans hl⟩
  | null | fn => trivial
  | noprov | invalid => exact h

/-- A pointer that was usable before the call stays usable after `pos` dies: its object is older
than `pos`. -/
theorem usable_killStack {m m3 : Mem} {p : Ptr} (old : Usable m p) (h : Usable m3 p) :
    Usable (killStack m.size m3) p := by
  cases p with
  | mem b o =>
    obtain ⟨x, hb, _⟩ := old
    have lt : b < m.size := by
      rcases Nat.lt_or_ge b m.size with c | c
      · exact c
      · rw [Array.getElem?_eq_none c] at hb
        cases hb
    obtain ⟨y, hy, hl⟩ := h
    refine ⟨y, ?_, hl⟩
    simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hy, Option.map_some]
    simp [Nat.not_le.mpr lt]
  | null | fn => trivial
  | noprov | invalid => exact h

/-! ## The stream bytes a parser call keeps -/

/-- A parser call writes no byte of the stream from 20 on (`total_out`, `state`): the block
arrays it has or allocates are apart from the stream. -/
theorem call_keeps_stream {L L' : Layout} {g : Ghost} {p p2 : PState} {m : Mem}
    (b : Base L g p m) (pb : L.pb = m.size)
    (hl : L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l })
    (late : 4 ≤ idx p.pc → L' = L ∧ kept p2 = kept p)
    (early : idx p.pc ≤ 3 → Workspaces L L' m p2) :
    ∀ k, L.s + 20 ≤ k → k < L.s + 80 →
      ¬ (Reach L p L.sb k ∨ Own L' p2 L.sb k) := by
  intro k k1 k2 hit
  have ds := b.ds
  unfold Disj at ds
  have old : L.sb < m.size := by
    obtain ⟨x, hx, _⟩ := b.sreg
    rcases Nat.lt_or_ge L.sb m.size with c | c
    · exact c
    · rw [Array.getElem?_eq_none c] at hx
      cases hx
  have db' : L'.db = L.db := by rw [hl]
  have d' : L'.d = L.d := by rw [hl]
  have sb' : L'.sb = L.sb := by rw [hl]
  have s' : L'.s = L.s := by rw [hl]
  have pb' : L'.pb = L.pb := by rw [hl]
  have apart : ∀ b' o n, Disj b' o n L.sb L.s 80 → ¬ Bytes b' o n L.sb k := by
    intro b' o n h c
    unfold Disj at h
    unfold Bytes at c
    omega
  have dstate : ¬ Bytes L.db L.d 64144 L.sb k := by
    unfold Bytes
    omega
  have input : ¬ Bytes L.sb L.s 20 L.sb k := by
    unfold Bytes
    omega
  have pos : ¬ Bytes L.pb 0 6 L.sb k := by
    unfold Bytes
    omega
  have oldArrays : ¬ WorkBytes L p L.sb k := by
    rintro (c | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩)
    · exact pos c
    · exact apart _ _ _ (b.ttArr e).s c
    · exact apart _ _ _ (b.llArr e).s c
    · exact apart _ _ _ (b.ll4Arr e).s c
  rcases hit with (own | heap) | own
  · rcases own with c | c | c
    · exact dstate c
    · exact input c
    · exact oldArrays c
  · exact b.heapS k heap ⟨by omega, k2⟩
  · rcases own with c | c | c
    · exact dstate (by rwa [db', d'] at c)
    · exact input (by rwa [sb', s'] at c)
    rcases Nat.lt_or_ge (idx p.pc) 4 with e3 | e4
    · have W := early (by omega)
      have new : ∀ b' o n, Placed L m b' o n → ¬ Bytes b' o n L.sb k := by
        rintro b' o n (c | c) ⟨e, h1, h2⟩
        · omega
        · subst e
          exact b.heapS k (c k h1 h2) ⟨by omega, k2⟩
      rcases c with c | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩
      · exact pos (by rwa [pb'] at c)
      · exact new _ _ _ (W.2.1 e) c
      · exact new _ _ _ (W.2.2.1 e) c
      · exact new _ _ _ (W.2.2.2 e) c
    · obtain ⟨same, hk⟩ := late e4
      obtain ⟨_, ht, h16, h4, hb, _⟩ := kept_fields hk
      have hc : cap p2 = cap p := by unfold cap; rw [hb]
      rw [same] at c
      refine oldArrays ?_
      rcases c with c | ⟨e, c⟩ | ⟨e, c⟩ | ⟨e, c⟩
      · exact Or.inl c
      · exact Or.inr (Or.inl ⟨ht ▸ e, hc ▸ c⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h16 ▸ e, hc ▸ c⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h4 ▸ e, hc ▸ c⟩))

/-! ## After the call -/

/-- What every result of the parser leaves in `m3`, the memory before `pos` dies. -/
structure Left (L : Layout) (p : PState) (m3 : Mem) : Prop where
  strm : At m3 L.db L.d (encodePtr L.sp)
  tt : At m3 L.db (L.d + 3152) (encodePtr (if p.hasTt then .mem L.tb L.t else .null))
  ll16 : At m3 L.db (L.d + 3160) (encodePtr (if p.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m3 L.db (L.d + 3168) (encodePtr (if p.hasLl4 then .mem L.lb L.l else .null))

theorem Core.left {L g s m} (h : BZ2_decompress.Core L g s m) : Left L s m :=
  ⟨h.strm, h.tt, h.ll16, h.ll4⟩

theorem Failed.left {L s m} (h : Failed L s m) : Left L s m := ⟨h.strm, h.tt, h.ll16, h.ll4⟩

/-- What `BZ2_bzDecompressEnd` reads is there after every result. -/
theorem closeable_after {L L' : Layout} {g : Ghost} {p p2 : PState} {m m3 : Mem} {addr : Nat}
    {W : Nat → Nat → Prop} (b : Base L g p m)
    (same : Mem.Same (m.push (BZ2_decompress.posObj addr)) m3)
    (P : Preserves W m m3) (free : ∀ k, L.s + 20 ≤ k → k < L.s + 80 → ¬ W L.sb k)
    (hl : L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l })
    (left : Left L' p2 m3) (blocks : BZ2_decompress.Blocks L' p2 (killStack m.size m3)) :
    Closeable L' p2 (killStack m.size m3) := by
  have db' : L'.db = L.db := by rw [hl]
  have d' : L'.d = L.d := by rw [hl]
  have sb' : L'.sb = L.sb := by rw [hl]
  have s' : L'.s = L.s := by rw [hl]
  have dp' : L'.dp = L.dp := congrArg₂ (fun b (o : Nat) => Ptr.mem b o) db' d'
  refine
    { dreg := ?_, sreg := ?_, dalign := d' ▸ b.dalign, salign := s' ▸ b.salign, ds := ?_,
      strm := left.strm.killStack _, slot := ?_, tt := left.tt.killStack _,
      ll16 := left.ll16.killStack _, ll4 := left.ll4.killStack _, blocks := blocks }
  · rw [db', d']
    exact Reg.killStack_same (reg_preserves P b.dreg) same (by omega)
  · rw [sb', s']
    exact Reg.killStack_same (reg_preserves P b.sreg) same (by omega)
  · rw [db', d', sb', s']
    exact b.ds
  · rw [sb', s', dp']
    refine (at_preserves P b.slot fun k k1 k2 => ?_).killStack _
    rw [encodePtr_length] at k2
    exact free k (by omega) (by omega)

/-- `Base` after a result that leaves the parser able to go on: `Core` in `m3`. -/
theorem base_after {L L' : Layout} {g g' : Ghost} {p p2 : PState} {m m3 : Mem} {addr : Nat}
    {pc : Pc} {W : Nat → Nat → Prop} (b : Base L g p m)
    (same : Mem.Same (m.push (BZ2_decompress.posObj addr)) m3)
    (P : Preserves W m m3) (free : ∀ k, L.s + 20 ≤ k → k < L.s + 80 → ¬ W L.sb k)
    (hl : L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l })
    (core : BZ2_decompress.Core L' g' p2 m3) (inv : Inv pc p2)
    (totalLo : ∃ lo : BitVec 32, At m3 L'.sb (L'.s + 12) (encode 32 lo))
    (totalHi : ∃ hi : BitVec 32, At m3 L'.sb (L'.s + 16) (encode 32 hi))
    (blocks : BZ2_decompress.Blocks L' p2 (killStack m.size m3)) :
    Base L' g' p2 (killStack m.size m3) := by
  have sb' : L'.sb = L.sb := by rw [hl]
  have s' : L'.s = L.s := by rw [hl]
  have heap' : L'.heap = L.heap := by rw [hl]
  have ctx' : L'.context = L.context := congrArg (·.context) hl
  have db' : L'.db = L.db := by rw [hl]
  have d' : L'.d = L.d := by rw [hl]
  have arr : ∀ b' o n, (p2.hasTt = true ∨ p2.hasLl16 = true ∨ p2.hasLl4 = true) →
      cap p2 ≤ 2 * n → Reg m3 b' o n → Disj b' o n L'.db L'.d 64144 →
      Disj b' o n L'.sb L'.s 80 → WorkArray L' (killStack m.size m3) b' o n := by
    intro b' o n has hn r hd hs
    have := Inv.cap_of_arrays inv has
    exact ⟨Reg.killStack_same r same (by omega), hd, hs⟩
  refine
    { toCloseable := closeable_after b same P free hl (Core.left core) blocks
      talign := core.talign
      verbosity := core.verbosity.killStack _
      small := core.small.killStack _
      totalIn := ?_
      totalOut := ?_
      ttArr := fun e => ?_
      llArr := fun e => ?_
      ll4Arr := fun e => ?_
      llApart := fun e => (core.ll4Reg e).2.2.2.2
      heapD := ?_
      heapS := ?_
      context := ?_ }
  · obtain ⟨lo, h1⟩ := totalLo
    obtain ⟨hi, h2⟩ := totalHi
    exact ⟨lo, hi, h1.killStack _, h2.killStack _⟩
  · obtain ⟨lo, hi, h1, h2⟩ := b.totalOut
    have keep : ∀ o (v : BitVec 32), At m L.sb o (encode 32 v) → L.s + 20 ≤ o →
        o + 4 ≤ L.s + 80 → At (killStack m.size m3) L.sb o (encode 32 v) := fun o v ha h0 h1 => by
      refine (at_preserves P ha fun k k1 k2 => ?_).killStack _
      rw [enc32_length] at k2
      exact free k (by omega) (by omega)
    rw [sb', s']
    exact ⟨lo, hi, keep _ _ h1 (by omega) (by omega), keep _ _ h2 (by omega) (by omega)⟩
  · obtain ⟨r, hd, hs, _⟩ := core.ttReg e
    exact arr _ _ _ (Or.inl e) (by omega) r hd hs
  · obtain ⟨r, hd, hs, _⟩ := core.llReg e
    exact arr _ _ _ (Or.inr (Or.inl e)) (by omega) r hd hs
  · obtain ⟨r, hd, hs, _⟩ := core.ll4Reg e
    exact arr _ _ _ (Or.inr (Or.inr e)) (by omega) r hd hs
  · rw [heap', db', d']
    exact b.heapD
  · rw [heap', sb', s']
    exact b.heapS
  · rw [ctx']
    exact usable_killStack b.context (usable_preserves P b.context)

/-- `Resume` after a result that leaves the parser able to go on. -/
theorem resume_after {L : Layout} {g : Ghost} {pc : Pc} {x : Locals} {p : PState} {m m3 : Mem}
    (h : Rep L g pc x p m3) (hi : InvCommon pc p) (saved : Saved L x m3)
    (ctx : Usable m L.context) :
    Resume L g pc p x (killStack m.size m3) := by
  have K : Keeps L p m3 (killStack m.size m3) := Keeps.killStack L p m3 m.size
  refine
    { currBlockNo := h.core.currBlockNo.killStack _
      combinedCRC := h.core.combinedCRC.killStack _
      buff := h.reader.buff.killStack _
      live := h.reader.live.killStack _
      ll4Bits := fun e i hi => ?_
      body := Body.keeps h.body hi K fun c => usable_killStack ctx (h.body.allocator c).usable
      saved := fun _ => Saved.keeps saved K }
  obtain ⟨v, hv, ok⟩ := h.core.ll4Bits e i hi
  exact ⟨v, hv.killStack _, ok⟩

/-- **The relation after a parser call, with what it does to `currBlockNo`**: `Handle.parsed`
with the parts of `CallPost` as hypotheses, so that the layout `L'` is the caller's. The ghost's
`currBlockNo` is the one `Result` gives for the three results that are no error
(`decompress.c:237`). -/
theorem Handle.parsed_at {L : Layout} {g : Ghost} {o : OState} {m m' : Mem}
    {x0 : Locals} {inp : ByteArray} {pos inEnd : Nat} {a : Bzip2.Oracle.Stream.Alloc}
    {ib io st : Nat} {nx : List Byte} {t : BitVec 64}
    (hh : Handle L g o m) (stage : o.stage = .parsing)
    (inv : Inv o.parser.pc (renewState o.parser inp pos inEnd a))
    (pre : Between (renewLayout L m.size ib io st nx) { g with totalIn := t } o.parser.pc x0
      (renewState o.parser inp pos inEnd a) m)
    (L' : Layout) (x : Locals) (m2 m3 : Mem) (hm : m' = killStack m.size m3)
    (same : ∃ addr, Mem.Same (m.push (BZ2_decompress.posObj addr)) m3)
    (late : 4 ≤ idx (renewState o.parser inp pos inEnd a).pc →
      L' = renewLayout L m.size ib io st nx ∧
        kept (Parser.run (renewState o.parser inp pos inEnd a)).2 =
          kept (renewState o.parser inp pos inEnd a))
    (early : idx (renewState o.parser inp pos inEnd a).pc ≤ 3 →
      Workspaces (renewLayout L m.size ib io st nx) L' m
        (Parser.run (renewState o.parser inp pos inEnd a)).2)
    (hl : L' = { renewLayout L m.size ib io st nx with
      tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l })
    (P : Preserves (fun b k =>
      Reach (renewLayout L m.size ib io st nx) (renewState o.parser inp pos inEnd a) b k ∨
        Own L' (Parser.run (renewState o.parser inp pos inEnd a)).2 b k) m m3)
    (F23 : Frame (SaveW L') m2 m3) (saved : Saved L' x m3)
    (result : Result L' { g with totalIn := t } (renewState o.parser inp pos inEnd a).pc x
      (Parser.run (renewState o.parser inp pos inEnd a)).1
      (Parser.run (renewState o.parser inp pos inEnd a)).2 m2 m3)
    (blocks : BZ2_decompress.Blocks (renewLayout L m.size ib io st nx)
        (renewState o.parser inp pos inEnd a) m →
      BZ2_decompress.Blocks L' (Parser.run (renewState o.parser inp pos inEnd a)).2 m') :
    ∃ g' : Ghost, g'.verbosity = g.verbosity ∧
      ((Parser.run (renewState o.parser inp pos inEnd a)).1 = .needInput →
        g'.currBlockNo = g.currBlockNo +
          bump o.parser.pc (Parser.run (renewState o.parser inp pos inEnd a)).2.pc) ∧
      ((Parser.run (renewState o.parser inp pos inEnd a)).1 = .streamEnd →
        g'.currBlockNo = g.currBlockNo) ∧
      (∀ out, (Parser.run (renewState o.parser inp pos inEnd a)).1 = .block out →
        g'.currBlockNo = g.currBlockNo + bump o.parser.pc .mtf1) ∧
      Handle L' g' (parsed o (Parser.run (renewState o.parser inp pos inEnd a))) m' := by
  have P0 := hh.parsing stage
  generalize hL1 : renewLayout L m.size ib io st nx = L1 at pre late early hl P blocks ⊢
  generalize hp : renewState o.parser inp pos inEnd a = p at inv pre late early P result blocks ⊢
  have b : Base L1 g p m := by
    subst hL1 hp
    have h := P0.base
    exact
      { dreg := h.dreg, sreg := h.sreg, dalign := h.dalign, salign := h.salign, ds := h.ds,
        strm := h.strm, slot := h.slot, tt := h.tt, ll16 := h.ll16, ll4 := h.ll4,
        blocks := h.blocks.like rfl,
        talign := h.talign, verbosity := h.verbosity, small := h.small, totalIn := h.totalIn,
        totalOut := h.totalOut,
        ttArr := fun e => ⟨(h.ttArr e).reg, (h.ttArr e).d, (h.ttArr e).s⟩,
        llArr := fun e => ⟨(h.llArr e).reg, (h.llArr e).d, (h.llArr e).s⟩,
        ll4Arr := fun e => ⟨(h.ll4Arr e).reg, (h.ll4Arr e).d, (h.ll4Arr e).s⟩,
        llApart := h.llApart, heapD := h.heapD, heapS := h.heapS, context := h.context }
  have pb : L1.pb = m.size := by subst hL1; rfl
  have hpc : p.pc = o.parser.pc := by subst hp; rfl
  generalize hrun : Parser.run p = res at late early P result blocks ⊢
  obtain ⟨ret, p2⟩ := res
  obtain ⟨addr, same⟩ := same
  subst hm
  replace blocks := blocks b.blocks
  have free := call_keeps_stream b pb hl late early
  have sb' : L'.sb = L1.sb := by rw [hl]
  have ctx : Usable m L'.context := by
    have e : L'.context = L1.context := congrArg (·.context) hl
    rw [e]
    exact b.context
  have closed : Left L' p2 m3 → Closeable L' p2 (killStack m.size m3) :=
    fun left => closeable_after b same P free hl left blocks
  -- the input counters, from the reader
  have counters : ∀ {g' : Ghost} {pc : Pc} {p' : PState}, Rep L' g' pc x p' m3 →
      (∃ lo : BitVec 32, At m3 L'.sb (L'.s + 12) (encode 32 lo)) ∧
        (∃ hi : BitVec 32, At m3 L'.sb (L'.s + 16) (encode 32 hi)) := fun h =>
    ⟨⟨_, h.reader.totalLo⟩, ⟨_, h.reader.totalHi⟩⟩
  have idle : ∀ {pc : Pc} {p' : PState}, Inv pc p' → Inv pc (idleParser p') := fun h =>
    Inv.renew h ByteArray.empty 0 0 {} (Nat.le_refl _) (Nat.zero_le _) (by omega)
  cases ret with
  | needInput =>
    obtain ⟨g', hn, hv, _, hcrc, hi, hrep, hstate⟩ := result
    refine ⟨g', hv, fun _ => by rw [hn, hpc], fun c => by simp at c, fun _ c => by simp at c,
      Handle.of_parsing ?_ stage⟩
    have c := counters hrep
    exact
      { base := base_after b same P free hl hrep.core hi c.1 c.2 blocks
        state := hstate.killStack _
        combined := hcrc.trans P0.combined
        inv := idle hi
        resume := ⟨x, resume_after hrep hi.toInvCommon saved ctx⟩ }
  | streamEnd =>
    obtain ⟨g', hn, hv, _, _, hi, hrep, hstate⟩ := result
    refine ⟨g', hv, fun c => by simp at c, fun _ => hn, fun _ c => by simp at c,
      Handle.of_idle ?_ rfl⟩
    have c := counters hrep
    exact
      { base := base_after b same P free hl hrep.core hi c.1 c.2 blocks
        state := hstate.killStack _ }
  | block out =>
    obtain ⟨s1, hs1, _, hx, fast, small, hout, g', hn, hv, _, hcrc, hi, hrep⟩ := result
    refine ⟨g', hv, fun c => by simp at c, fun c => by simp at c,
      fun _ _ => by rw [hn, hpc], Handle.of_output ?_ rfl⟩
    have c := counters hrep
    have base : Base L' g' { p2 with pc := .blkhdr1 } (killStack m.size m3) :=
      base_after b same P free hl hrep.core hi c.1 c.2
        (blocks.like rfl)
    have level : At m3 L'.db (L'.d + 40) (encode 32 (BitVec.ofNat 32 p2.blockSize100k)) :=
      hrep.body.level (by decide)
    have l9 : p2.blockSize100k ≤ 9 := (hi.level (by decide)).2
    have mode : p2.small = s1.small := congrArg (·.small) hs1
    -- the output state's fields, from the exit of either mode
    have walking : ∀ mo : Output.State, ExitState L' mo m2 → mo.nblock = out.nblock →
        Walking L' (cap p2) mo (killStack m.size m3) := by
      intro mo E hn
      have E3 := E.save F23
      obtain ⟨bs, hbs, hle, hat⟩ := E3.level
      have e : bs = p2.blockSize100k := by
        have := congrArg BitVec.toNat (at_enc32_inj' hat level)
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
      have nbv : At m3 L'.db (L'.d + 64080) (encode 32 (BitVec.ofNat 32 mo.nblock)) := by
        have h := saved.nblock
        rw [hx, ← hn, bytes_ofBitVec] at h
        exact h
      exact
        { le := by unfold cap; rw [← e]; exact hle
          nbv := nbv.killStack _
          rnd := E3.rnd.killStack _
          ch := E3.ch.killStack _
          len := E3.len.killStack _
          first :=
            ⟨E3.first.tpos.killStack _, E3.first.k0.killStack _, E3.first.used.killStack _,
              fun c => (E3.first.rn c).killStack _, fun c => (E3.first.rt c).killStack _⟩
          crc := E3.crc.killStack _
          storedCrc := E3.storedCrc.killStack _
          walk := ⟨E3.tposLt, E3.rnLt, E3.rtLt⟩
          usedLe := E3.usedLe
          lenLt := E3.lenLt }
    have writing : Writing L' p2 out (killStack m.size m3) := by
      show ∃ mo, Tables L' p2.small mo out (killStack m.size m3) ∧
        Walking L' (cap p2) mo (killStack m.size m3)
      unfold Tables
      rw [mode]
      cases hsm : s1.small with
      | false =>
        have h := fast hsm
        have E := h.toExitState
        refine ⟨out, ?_, walking out E rfl⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have td := h.tapartD
        unfold Disj at td
        have db' : L'.db = L1.db := by rw [hl]
        refine ⟨trivial, fun j hj => ?_, h.links⟩
        refine (F23.at_ (h.table j hj) fun k k1 k2 w => ?_).killStack _
        unfold SaveW Bytes at w
        rw [enc32_length] at k2
        omega
      | true =>
        have h := small hsm
        obtain ⟨_, hmem⟩ := h.mem
        have rel : Related (block s1) s1.origPtr
            (smallState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC) out := by
          rw [hout]
          exact related_start _ _ h.hp h.hL _ _
        have hn := rel.fields.2.1
        have nb : (smallState (block s1) s1.origPtr s1.blockRandomised
            s1.storedBlockCRC).nblock = (block s1).length := rfl
        refine ⟨_, ?_, walking _ h.toExitState hn.symm⟩
        simp only [↓reduceIte]
        have tdp := hmem.tapart
        have ldp := hmem.lapart
        unfold Disj at tdp ldp
        have save : ∀ b' o n, (b' = L'.db → o + n ≤ L'.d ∨ L'.d + 64144 ≤ o) →
            ∀ k, o ≤ k → k < o + n → ¬ SaveW L' b' k := by
          intro b' o n h k k1 k2 w
          unfold SaveW Bytes at w
          have := h w.1
          omega
        have tsave : ∀ k, L'.t ≤ k → k < L'.t + 2 * (block s1).length → ¬ SaveW L' L'.tb k :=
          fun k k1 k2 => save _ L'.t (2 * (block s1).length) (fun e => by
            have := tdp.resolve_left (by simp [e]); omega) k k1 k2
        have lsave : ∀ k, L'.l ≤ k → k < L'.l + ((block s1).length + 1) / 2 →
            ¬ SaveW L' L'.lb k :=
          fun k k1 k2 => save _ L'.l (((block s1).length + 1) / 2) (fun e => by
            have := ldp.resolve_left (by simp [e]); omega) k k1 k2
        have dsave : ∀ q bs, At m2 L'.db q bs → L'.d ≤ q → q + bs.length ≤ L'.d + 2124 →
            At (killStack m.size m3) L'.db q bs := fun q bs ha h0 h1 =>
          (F23.at_ ha fun k k1 k2 w => by
            unfold SaveW Bytes at w
            omega).killStack _
        refine ⟨block s1, s1.origPtr, rel, h.hp, h.hL, nb, ?_, fun j hj => ?_, ?_⟩
        · have G23 := F23.growing
          have T := h.links
          refine
            { lo := fun z hz => (F23.at_ (T.lo z hz) fun k k1 k2 => ?_).killStack _
              int := fun i hi => ?_
              hi := fun z hz => ?_
              lt := T.lt }
          · simp only [BZ2_decompress.enc16_length] at k2
            exact tsave k (by omega) (by omega)
          · obtain ⟨v, hv, ok⟩ := T.int.frame G23 lsave i hi
            exact ⟨v, hv.killStack _, ok⟩
          · obtain ⟨y, hy, n⟩ := T.hi z hz
            refine ⟨y, (F23.at_ hy fun k k1 k2 => ?_).killStack _, n⟩
            rw [List.length_singleton] at k2
            exact lsave k (by omega) (by omega)
        · refine dsave _ _ (hmem.cftab j hj) (by omega) ?_
          rw [enc32_length]
          omega
        · refine dsave _ _ hmem.orig (by omega) ?_
          rw [enc32_length]
          omega
    have state : At m3 L'.db (L'.d + 8) (encode 32 (2 : BitVec 32)) := by
      cases hsm : s1.small with
      | false => exact ((fast hsm).toExitState.save F23).state
      | true => exact ((small hsm).toExitState.save F23).state
    exact
      { base := { base with
          blocks := base.blocks.like rfl }
        state := state.killStack _
        combined := hcrc.trans P0.combined
        inv := idle hi
        resume := ⟨x, resume_after hrep hi.toInvCommon saved ctx⟩
        block := writing }
  | dataError =>
    exact ⟨g, rfl, fun c => by simp at c, fun c => by simp at c, fun _ c => by simp at c,
      closed (Failed.left result)⟩
  | dataErrorMagic =>
    exact ⟨g, rfl, fun c => by simp at c, fun c => by simp at c, fun _ c => by simp at c,
      closed (Failed.left result)⟩
  | memError =>
    exact ⟨g, rfl, fun c => by simp at c, fun c => by simp at c, fun _ c => by simp at c,
      closed (Failed.left result)⟩

/-- **The relation after a parser call**: from the parsing stage, `BZ2_decompress`'s call on the
memory `Between` describes leaves the relation with the Oracle's state `parsed` gives, for the
layout with the arrays the call leaves. -/
theorem Handle.parsed {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {o : OState} {m m' : Mem} {r : Bits 32}
    {x0 : Locals} {inp : ByteArray} {pos inEnd : Nat} {a : Bzip2.Oracle.Stream.Alloc}
    {ib io st : Nat} {nx : List Byte} {t : BitVec 64}
    (hh : Handle L g o m) (stage : o.stage = .parsing)
    (inv : Inv o.parser.pc (renewState o.parser inp pos inEnd a))
    (pre : Between (renewLayout L m.size ib io st nx) { g with totalIn := t } o.parser.pc x0
      (renewState o.parser inp pos inEnd a) m)
    (call : CallPost E (renewLayout L m.size ib io st nx) { g with totalIn := t }
      (renewState o.parser inp pos inEnd a) m
      (Parser.run (renewState o.parser inp pos inEnd a)) r m') :
    r = Bits.ofBitVec (retCode (Parser.run (renewState o.parser inp pos inEnd a)).1) ∧
    ∃ (L' : Layout) (g' : Ghost), g'.verbosity = g.verbosity ∧
      L' = { renewLayout L m.size ib io st nx with
        tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      Handle L' g' (parsed o (Parser.run (renewState o.parser inp pos inEnd a))) m' := by
  obtain ⟨hr, L', x, m2, m3, hm, ⟨_, same⟩, late, early, hl, P, F23, saved, result, -, blocks, -⟩ :=
    call
  obtain ⟨g', hv, _, _, _, h⟩ :=
    hh.parsed_at stage inv pre L' x m2 m3 hm same late early hl P F23 saved result blocks
  exact ⟨hr, L', g', hv, hl, h⟩

end Bzip2.Bridge.Fn.BZ2_bzDecompress
