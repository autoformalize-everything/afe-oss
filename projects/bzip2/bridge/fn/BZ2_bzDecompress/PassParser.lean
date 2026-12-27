import fn.BZ2_bzDecompress.PassEnv
import fn.BZ2_bzDecompress.Count

/-!
# `BZ2_bzDecompress`: the parser's call

`parser_run`: from `bb92` (`bzlib.c:841`) in the parsing stage, the run calls `BZ2_decompress`
(`bzlib.c:842`, through its `Spec`) and then either returns the status `Decompress.loop` returns
(`bzlib.c:843-851`), or, on a block, is back at the loop's first block `bb15` in the output stage.
The Oracle's side is `pass` (`Count.lean`), one unfolding of `loop`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv At Reg Frame GrowingFrame
  Preserves Bytes Disj cap idx pcCode Between Rep Reader Cursor Input CallEnv CallPost Result
  Failed HeapApart AllocationCalls RandHead Own Reach WorkBytes SaveW Saved Workspaces Placed
  posObj kept kept_fields retCode bump enc32_length encodePtr_length run_load32 run_gep1)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- What a call of the parser from a label of the stream's header (`idx p.pc ≤ 3`) needs of the
allocator (`decompress.c:211-220`): `BZ2_decompress`'s `CallEnv.alloc` and `.apart` for the call
on `m`, whose `pos` is the next object, at the address `E.stackPlace m 6` that `alloca` gives it. A
call from a later label allocates nothing. -/
structure HeaderCall (E : Env) (L : Layout) (p : PState) (m : Mem) : Prop where
  alloc : ∀ p' m', Frame (Own { L with pb := m.size } p) (m.push (posObj (E.stackPlace m 6))) m' →
    kept p' = kept p → AllocationCalls E { L with pb := m.size } p' m'
  apart : HeapApart { L with pb := m.size } p

/-- The bytes a parser call may change: the `DState`, the stream's input fields (bytes 0 to 19,
`bzlib.h:59-62`), the block arrays and the allocator's bytes. -/
def ParserWrites (L : Layout) (p : PState) : Nat → Nat → Prop := fun b k =>
  Bytes L.db L.d 64144 b k ∨ Bytes L.sb L.s 20 b k ∨ Arrays L p b k ∨ L.heap b k

theorem ParserWrites.pass {L : Layout} {p : PState} {ob oo A b k : Nat}
    (h : ParserWrites L p b k) : PassWrites L p ob oo A b k := by
  rcases h with c | c | c | c
  · exact Or.inl c
  · exact Or.inr (Or.inl ⟨c.1, c.2.1, by have := c.2.2; omega⟩)
  · exact Or.inr (Or.inr (Or.inl c))
  · exact Or.inr (Or.inr (Or.inr (Or.inl c)))

theorem Outside.not_parser {L : Layout} {p : PState} {m : Mem} {b k : Nat}
    (h : Outside L p m b k) : ¬ ParserWrites L p b k := by
  rintro (c | c | c | c)
  · exact h.d c
  · exact h.s ⟨c.1, c.2.1, by have := c.2.2; omega⟩
  · exact h.arrays c
  · exact h.heap c

theorem sle_pcCode (pc : Pc) : (10 : BitVec 32).sle (pcCode pc) = true := by cases pc <;> decide

theorem pcCode_ne_one (pc : Pc) : pcCode pc ≠ 1 := by cases pc <;> decide

theorem pcCode_ne_two (pc : Pc) : pcCode pc ≠ 2 := by cases pc <;> decide

/-- The bytes of a table's entry, as `At`. -/
theorem at_of_readBytes {m : Mem} {b o n : Nat} {bs : List Byte} {x : Obj} (hb : m[b]? = some x)
    (size : o + n ≤ x.bytes.size) (h : readBytes x.bytes o n = bs) : At m b o bs := by
  subst h
  have len : (readBytes x.bytes o n).length = n := by
    simp only [readBytes, Array.length_toList, Array.size_extract]
    omega
  refine ⟨x, hb, by rw [len]; exact size, fun k hk => ?_⟩
  rw [len] at hk
  unfold readBytes
  rw [Array.getElem?_toList, Array.getElem?_extract, ite_eq_left (by omega)]

theorem stackSize_push_lt (m : Mem) (o : Obj) {b : Nat} (h : b < m.size) :
    Mem.stackSize (m.push o) b = Mem.stackSize m b := by
  unfold Mem.stackSize
  rw [Array.getElem?_push, ite_eq_right (by omega)]

/-- The return from `BZ2_decompress`: with `pos` dead again, the live stack objects are those
there were, and old objects are as `BZ2_decompress` left them. -/
theorem frame_killStack {W : Nat → Nat → Prop} {m m3 : Mem} {addr : Nat}
    (P : Preserves W m m3) (same : Mem.Same (m.push (posObj addr)) m3) :
    GrowingFrame W m (killStack m.size m3) := by
  have size : m.size ≤ m3.size := by
    have := same.1
    rw [Array.size_push] at this
    omega
  refine ⟨⟨by simpa [killStack] using size, fun b => ?_⟩, fun b x hb => ?_⟩
  · rw [Mem.stackSize_killStack]
    split
    · rename_i h
      rw [same.2 b, stackSize_push_lt m _ h]
    · rename_i h
      exact (Mem.stackSize_of_ge (by omega)).symm
  · have old : b < m.size := by
      rcases Nat.lt_or_ge b m.size with c | c
      · exact c
      · rw [Array.getElem?_eq_none c] at hb
        cases hb
    obtain ⟨y, hy, z⟩ := P b x hb
    refine ⟨y, ?_, z⟩
    simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hy, Option.map_some]
    simp [Nat.not_le.mpr old]

section
variable {E : Env} {L : Layout} {g : Ghost} {s : OState} {m : Mem}

/-- **The parser's call** (`bzlib.c:841-851`) from `bb92`, for an Oracle state `s` in the parsing
stage. `s'` is the state the Oracle's `loop` has after `Parser.run`, `L'`, `g'`, `m'` hold it:

* in every case `Handle L' g' s' m'` (after an error, what `BZ2_bzDecompressEnd` reads);
* the memory changes only in the parser's bytes (`ParserWrites`), the new objects are `Made`, and
  the output window and the tables are kept;
* without an error the input window is that of `s'`;
* a return (`pass` gives `.inl`): the status and the state of `pass`;
* a block (`.inr`): back at `bb15` with the state `loop` goes on with. -/
theorem parser_run (spec : BZ2_decompress.Spec E (E.call "BZ2_decompress"))
    (h : Handle L g s m) (stage : s.stage = .parsing) (quiet : g.verbosity.toInt < 2)
    (room : StackRoom E m 16)
    (header : idx s.parser.pc ≤ 3 → HeaderCall E L s.parser m)
    (blk : idx s.parser.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    {t : BitVec 64} {nextOut : Ptr} {ob oo A : Nat}
    (source : Source L s.parser t m) (sink : Sink L s.parser nextOut ob oo A m)
    (tables : Tables32 E.glob L s.parser ob A m) :
    ∃ (L' : Layout) (g' : Ghost) (s' : OState) (m' : Mem),
      g'.verbosity = g.verbosity ∧ g'.currBlockNo = tick g.currBlockNo s ∧
      Handle L' g' s' m' ∧ Moved L L' s.parser s'.parser m ∧
      GrowingFrame (ParserWrites L s.parser) m m' ∧ Made E L L' s.parser s'.parser m m' ∧
      Sink L' s'.parser nextOut ob oo A m' ∧ Tables32 E.glob L' s'.parser ob A m' ∧
      ((∀ status, s'.stage ≠ .halted status) → Source L' s'.parser t m') ∧
      ∀ produced : ByteArray,
        match pass s A produced with
        | .inl (status, s1, produced1) =>
            s1 = s' ∧ produced1 = produced ∧
            ∃ k ≤ 5, ∀ fuel, (Step.run (step E) (fuel + k) (.bb92 (.mem L.db (L.d : Int)))).run m =
              .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), m')
        | .inr (s1, avail1, produced1) =>
            s1 = s' ∧ avail1 = A ∧ produced1 = produced ∧ s'.stage = .output ∧
            ∀ fuel, (Step.run (step E) (fuel + 4) (.bb92 (.mem L.db (L.d : Int)))).run m =
              (Step.run (step E) fuel (.bb15 (.mem L'.db (L'.d : Int)))).run m' := by
  have P := h.parsing stage
  have base := P.base
  -- the memory `BZ2_decompress` needs
  have cursor : Cursor { L with pb := m.size } s.parser.pos s.parser.inEnd m :=
    ⟨source.cursor.start, source.cursor.len, source.cursor.slot, source.cursor.ready⟩
  have between := h.between stage L.ib L.io L.inputStart L.initialNext s.parser.inp s.parser.pos
    s.parser.inEnd s.parser.alloc source.pos_le source.end_le source.small source.availIn cursor
    (source.input (le_refl _))
  have eta : renewState s.parser s.parser.inp s.parser.pos s.parser.inEnd s.parser.alloc =
    s.parser := rfl
  obtain ⟨inv, x0, t', total, pre⟩ := between
  have et : t' = t := by
    have e := total _ _ source.totalLo source.totalHi
    have j : (t + BitVec.ofNat 64 s.parser.pos).extractLsb' 32 32 ++
        (t + BitVec.ofNat 64 s.parser.pos).extractLsb' 0 32 =
        t + BitVec.ofNat 64 s.parser.pos := by
      generalize t + BitVec.ofNat 64 s.parser.pos = v
      bv_decide
    rw [j] at e
    exact (BitVec.add_left_inj _).mp e
  subst t'
  have pre' := pre
  have inv' := inv
  rw [eta] at pre' inv'
  have env : CallEnv E { L with pb := m.size } { g with totalIn := t } s.parser m := by
    refine ⟨fun c => (header c).alloc, fun c => (header c).apart, fun c => ?_, ?_⟩
    · have c : 2 ≤ g.verbosity.toInt := c
      omega
    · obtain ⟨b, o, r⟩ := tables.rnums
      obtain ⟨x, hx, live, size, ent⟩ := r.obj
      refine ⟨b, o, x, r.at_ptr, r.align, hx, live, ?_, fun k k1 k2 c => ?_⟩
      · have e := ent 0 (by omega)
        have z : Bzip2.Oracle.Decompress.Block.Rand.rNums[0]! = 619 := by decide
        rw [z, Nat.mul_zero, Nat.add_zero] at e
        exact at_of_readBytes hx (by omega) e
      · have out := r.outside k k1 (by omega)
        rcases c with (c | c | c) | c
        · exact out.d c
        · have c2 : k < L.s + 20 := c.2.2
          exact out.s ⟨c.1, c.2.1, show k < L.s + 80 by omega⟩
        · rcases c with c | c
          · have e : b = m.size := c.1
            have := out.old
            omega
          · exact out.arrays c
        · exact out.heap c
  have reading : BZ2_decompress.Reads E [.ptr L.dp] m { L with pb := m.size }
      { g with totalIn := t } x0 s.parser := ⟨rfl, inv', pre', env, blk⟩
  obtain ⟨v, m', call, spost⟩ := spec [.ptr L.dp] m room ⟨_, _, _, _, reading⟩
  obtain ⟨rb, rfl, post⟩ := spost _ _ _ _ reading
  have post' := post
  obtain ⟨hr, L', x, m2, m3, hm, ⟨_, addr, same⟩, late, early, hl, Pr, F23, saved, result, shape,
    blocks, new⟩ := post
  -- the relation after the call
  obtain ⟨g', hv, hneed, hend, hblock, handle⟩ :=
    h.parsed_at stage inv pre L' x m2 m3 hm ⟨addr, same⟩ late early hl Pr F23 saved result blocks
  rw [eta] at hneed hend hblock handle
  have hpb : L'.pb = m.size := by rw [hl]
  have layout : L' = { L with pb := L'.pb, tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } :=
    hpb ▸ hl
  have moved : Moved L L' s.parser (Parser.run s.parser).2 m := by
    refine ⟨layout, fun b k old c => ?_, fun _ => shape⟩
    rcases Nat.lt_or_ge (idx s.parser.pc) 4 with e3 | e4
    · have W := early (show idx s.parser.pc ≤ 3 by omega)
      have placed : ∀ b' o n, Placed { L with pb := m.size } m b' o n → Bytes b' o n b k →
          L.heap b k := by
        rintro b' o n (c | c) ⟨e, h1, h2⟩
        · omega
        · subst e
          exact c k h1 h2
      rcases c with ⟨f, c⟩ | ⟨f, c⟩ | ⟨f, c⟩
      · exact Or.inr (placed _ _ _ (W.2.1 f) c)
      · exact Or.inr (placed _ _ _ (W.2.2.1 f) c)
      · exact Or.inr (placed _ _ _ (W.2.2.2 f) c)
    · obtain ⟨same', hk⟩ := late e4
      obtain ⟨_, ht, h16, h4, hb, _⟩ := kept_fields hk
      have hc : cap (Parser.run s.parser).2 = cap s.parser := by
        unfold cap
        exact congrArg (100000 * ·) hb
      refine Or.inl ?_
      unfold Arrays at c ⊢
      rw [same'] at c
      rw [hc] at c
      rcases c with ⟨f, c⟩ | ⟨f, c⟩ | ⟨f, c⟩
      · exact Or.inl ⟨ht.symm.trans f, c⟩
      · exact Or.inr (Or.inl ⟨h16.symm.trans f, c⟩)
      · exact Or.inr (Or.inr ⟨h4.symm.trans f, c⟩)
  -- what the call changes
  have raw := frame_killStack Pr same
  rw [← hm] at raw
  have b1 : Base { L with pb := m.size } g s.parser m :=
    { dreg := base.dreg, sreg := base.sreg, dalign := base.dalign, salign := base.salign,
      ds := base.ds, strm := base.strm, slot := base.slot, tt := base.tt, ll16 := base.ll16,
      ll4 := base.ll4,
      blocks := base.blocks.like rfl, talign := base.talign, verbosity := base.verbosity,
      small := base.small,
      totalIn := base.totalIn, totalOut := base.totalOut,
      ttArr := fun e => ⟨(base.ttArr e).reg, (base.ttArr e).d, (base.ttArr e).s⟩,
      llArr := fun e => ⟨(base.llArr e).reg, (base.llArr e).d, (base.llArr e).s⟩,
      ll4Arr := fun e => ⟨(base.ll4Arr e).reg, (base.ll4Arr e).d, (base.ll4Arr e).s⟩,
      llApart := base.llApart, heapD := base.heapD, heapS := base.heapS, context := base.context }
  have made : Made E L L' s.parser (Parser.run s.parser).2 m m' := by
    rw [hm]
    exact .of_call same new late fun c => has_array inv.toInvCommon c
  have keepsStream := call_keeps_stream b1 rfl hl late early
  have frame : GrowingFrame (ParserWrites L s.parser) m m' := by
    refine GrowingFrame.mono_old raw fun b k old c => ?_
    have db' : L'.db = L.db := moved.db
    have d' : L'.d = L.d := moved.d
    have sb' : L'.sb = L.sb := moved.sb
    have s' : L'.s = L.s := moved.s
    have work : ∀ (L1 : Layout) (p : PState), L1.pb = m.size → WorkBytes L1 p b k →
        Arrays L1 p b k := by
      intro L1 p e c
      rcases c with c | c
      · have e' : b = m.size := c.1.trans e
        omega
      · exact c
    rcases c with (c | heap) | c
    · rcases c with c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · have a := work _ _ rfl c
        exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr heap))
    · rcases c with c | c | c
      · rw [db', d'] at c
        exact Or.inl c
      · rw [sb', s'] at c
        exact Or.inr (Or.inl c)
      · rcases moved.arrays b k old (work _ _ hpb c) with a | a
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr a))
  have free : ∀ b k, Outside L s.parser m b k → ¬ ParserWrites L s.parser b k :=
    fun _ _ o => o.not_parser
  have tables' : Tables32 E.glob L' (Parser.run s.parser).2 ob A m' :=
    tables.carry moved frame (fun b k o _ => free b k o) id
  have sink' : Sink L' (Parser.run s.parser).2 nextOut ob oo A m' :=
    sink.carry moved raw fun k k1 k2 => keepsStream k (show L.s + 20 ≤ k by omega)
      (show k < L.s + 80 by omega)
  -- the input window, from the parser's reader
  have window : ∀ (g2 : Ghost) (pc : Pc) (p2 : PState), Rep L' g2 pc x p2 m3 → Inv pc p2 →
      g2.totalIn = t → p2.pos = (Parser.run s.parser).2.pos →
      p2.inEnd = (Parser.run s.parser).2.inEnd → p2.inp = (Parser.run s.parser).2.inp →
      Source L' (Parser.run s.parser).2 t m' := by
    intro g2 pc p2 rep hi ht hpos hend' hinp
    have took : s.parser.pos ≤ (Parser.run s.parser).2.pos ∧
        (Parser.run s.parser).2.inEnd = s.parser.inEnd := by
      obtain ⟨u, tk, _⟩ := parser_counts (m := s.parser) (ret := (Parser.run s.parser).1)
        (m' := (Parser.run s.parser).2) rfl
      exact ⟨tk.pos, tk.inEnd⟩
    have R := rep.reader
    have inside : ∀ k, (Parser.run s.parser).2.pos ≤ k → k < (Parser.run s.parser).2.inEnd →
        s.parser.pos ≤ k ∧ k < s.parser.inEnd := fun k k1 k2 => by omega
    have some : ∀ lt : (Parser.run s.parser).2.pos < (Parser.run s.parser).2.inEnd,
        Input L' p2 m3 := fun lt => R.input (by rw [hpos, hend']; exact lt)
    refine
      { pos_le := hpos ▸ hend' ▸ hi.pos_le
        end_le := hend' ▸ hinp ▸ hi.inEnd_le
        small := hpos ▸ hend' ▸ hi.avail
        availIn := hpos ▸ hend' ▸ hm ▸ R.availIn.killStack _
        totalLo := hpos ▸ ht ▸ hm ▸ R.totalLo.killStack _
        totalHi := hpos ▸ ht ▸ hm ▸ R.totalHi.killStack _
        cursor := hpos ▸ hend' ▸ R.cursor.keep fun _ _ ha _ _ => hm ▸ ha.killStack _
        obj := fun lt => ?_
        bytes := fun k k1 k2 => ?_
        outside := fun k k1 k2 => ?_ }
    · have c := inside _ (le_refl _) lt
      obtain ⟨o0, h0, _, _⟩ := source.obj (by omega)
      have old : L'.ib < m.size := by
        rw [moved.ib]
        rcases Nat.lt_or_ge L.ib m.size with c | c
        · exact c
        · rw [Array.getElem?_eq_none c] at h0
          cases h0
      obtain ⟨o1, h1, live, size⟩ := (some lt).obj
      refine ⟨o1, ?_, live, hend' ▸ size⟩
      rw [hm]
      simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, h1, Option.map_some]
      simp [Nat.not_le.mpr old]
    · have b := (some (by omega)).bytes k (by rw [hpos]; exact k1) (by rw [hend']; exact k2)
      rw [hinp] at b
      exact hm ▸ b.killStack _
    · have c := inside k k1 k2
      rw [moved.ib, moved.io]
      exact moved.outside frame.same.1 (source.outside k c.1 c.2)
  -- the blocks
  have dreg : Reg m L.db L.d 64144 := base.dreg
  have g8 : ∀ mm, Reg mm L.db L.d 64144 →
      (gep (.mem L.db (L.d : Int)) [8]).run mm = .ok (.mem L.db ((L.d : Int) + 8), mm) :=
    fun mm hm => run_gep1 hm 8 (by omega) (by omega) (by omega) (by omega)
  have load8 : ∀ mm (v : BitVec 32), Reg mm L.db L.d 64144 → At mm L.db (L.d + 8) (encode 32 v) →
      (load 32 (.mem L.db ((L.d : Int) + 8)) 8).run mm = .ok (Bits.ofBitVec v, mm) :=
    fun mm v hr hat => run_load32 hr (k := L.d + 8) (by push_cast; rfl) hat
      (by have := base.dalign; omega)
  have asInt : ∀ mm, (Val.asInt 32 (.int 32 rb)).run mm = .ok (rb, mm) := fun mm => by
    simp only [Val.asInt, ↓reduceDIte, run_pure]
  have first : ∀ fuel, (Step.run (step E) (fuel + 2) (.bb92 (.mem L.db (L.d : Int)))).run m =
      (Step.run (step E) fuel (if (rb == (4 : BitVec 32) : Bool) then
        .bb99 (.mem L.db (L.d : Int)) rb else .bb118 (.mem L.db (L.d : Int)) rb)).run m' := by
    intro fuel
    have e4 : (Bits.eq rb (Bits.ofBitVec (4 : BitVec 32))) =
        Bits.ofBool (rb == (4 : BitVec 32) : Bool) := by
      rw [hr, Bits.eq_ofBitVec]
      cases (Parser.run s.parser).1 <;> rfl
    have call' : (E.call "BZ2_decompress" [.ptr (.mem L.db (L.d : Int))]).run m =
        .ok (.int 32 rb, m') := call
    simp only [run_step_succ, step, bb92, bb96, run_bind, run_pure, bits_simp,
      g8 m dreg, load8 m _ dreg P.state, sle_pcCode, Bits.run_branch, ↓reduceIte, call', asInt, e4]
    rw [hr]
    cases (Parser.run s.parser).1 <;> rfl
  -- a return through `bb118`
  have ret : ∀ (code : BitVec 32) (state : BitVec 32), rb = Bits.ofBitVec code → code ≠ 4 →
      state ≠ 2 → Reg m' L.db L.d 64144 → At m' L.db (L.d + 8) (encode 32 state) →
      ∀ fuel, (Step.run (step E) (fuel + 4) (.bb92 (.mem L.db (L.d : Int)))).run m =
        .ok (Bits.ofBitVec code, m') := by
    intro code state e c4 c2 hr' hat fuel
    have f4 : (rb == (4 : BitVec 32) : Bool) = false := by
      rw [e]
      exact beq_eq_false_iff_ne.mpr fun c => c4 (Bits.ofBitVec_inj.mp c)
    have n2 : (state != (2 : BitVec 32)) = true := bne_iff_ne.mpr c2
    rw [first (fuel + 2), f4]
    simp only [Bool.false_eq_true, ↓reduceIte, run_step_succ, step, bb118, bb125, run_bind,
      run_pure, bits_simp, g8 m' hr', load8 m' _ hr' hat, n2, Bits.run_branch, e]
  have db' : L'.db = L.db := moved.db
  have d' : L'.d = L.d := moved.d
  have pos' : ∀ q : PState, q.pos = q.pos := fun _ => rfl
  rcases hrun : Parser.run s.parser with ⟨code, p2⟩
  rw [hrun] at hr result handle moved made tables' sink' window post' hneed hend hblock
  simp only at hr result handle moved made tables' sink' window hneed hend hblock
  have tk : tick g.currBlockNo s = g.currBlockNo + bump s.parser.pc p2.pc := by
    rw [tick_needInput _ stage, hrun]
  -- after an error
  have failed : ∀ status : Status, parsed s (code, p2) =
        State.halt { s with parser := p2 } status → Failed L' p2 m3 →
      BitVec.ofInt 32 status.code = retCode code → retCode code ≠ 4 →
      (∀ produced : ByteArray, pass s A produced =
        .inl (status, State.halt { s with parser := p2 } status, produced)) →
      ∃ (L' : Layout) (g' : Ghost) (s' : OState) (m'' : Mem),
        g'.verbosity = g.verbosity ∧ g'.currBlockNo = tick g.currBlockNo s ∧
        Handle L' g' s' m'' ∧ Moved L L' s.parser s'.parser m ∧
        GrowingFrame (ParserWrites L s.parser) m m'' ∧ Made E L L' s.parser s'.parser m m'' ∧
        Sink L' s'.parser nextOut ob oo A m'' ∧ Tables32 E.glob L' s'.parser ob A m'' ∧
        ((∀ status, s'.stage ≠ .halted status) → Source L' s'.parser t m'') ∧
        ∀ produced : ByteArray,
          match pass s A produced with
          | .inl (status, s1, produced1) =>
              s1 = s' ∧ produced1 = produced ∧
              ∃ k ≤ 5, ∀ fuel,
                (Step.run (step E) (fuel + k) (.bb92 (.mem L.db (L.d : Int)))).run m =
                  .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), m'')
          | .inr (s1, avail1, produced1) =>
              s1 = s' ∧ avail1 = A ∧ produced1 = produced ∧ s'.stage = .output ∧
              ∀ fuel, (Step.run (step E) (fuel + 4) (.bb92 (.mem L.db (L.d : Int)))).run m =
                (Step.run (step E) fuel (.bb15 (.mem L'.db (L'.d : Int)))).run m'' := by
    intro status es F ec c4 ep
    rw [es] at handle
    refine ⟨L', { g' with currBlockNo := tick g.currBlockNo s },
      State.halt { s with parser := p2 } status, m', hv, rfl, handle, moved, frame, made, sink',
      tables', fun c => absurd rfl (c status), fun produced => ?_⟩
    rw [ep produced]
    refine ⟨rfl, rfl, 4, by omega, ?_⟩
    have hr' : Reg m' L.db L.d 64144 := by
      have := handle.closeable.dreg
      rwa [db', d'] at this
    have st : At m' L.db (L.d + 8) (encode 32 (pcCode p2.pc)) := by
      rw [← db', ← d', hm]
      exact F.state.killStack _
    rw [ec]
    exact ret _ _ hr c4 (pcCode_ne_two _) hr' st
  cases code with
  | needInput =>
    have handle' := handle
    change Handle L' g' { s with parser := p2 } m' at handle
    obtain ⟨g2, _, _, ht, _, hi, rep, hstate⟩ := result
    have P' := handle.parsing stage
    refine ⟨L', g', { s with parser := p2 }, m', hv, by rw [tk]; exact hneed rfl, handle, moved,
      frame, made, sink', tables', fun _ => window _ _ _ rep hi ht rfl rfl rfl, fun produced => ?_⟩
    have ep : pass s A produced = .inl (.ok, { s with parser := p2 }, produced) := by
      simp only [pass, stage, hrun]
    rw [ep]
    refine ⟨rfl, rfl, 4, by omega, ?_⟩
    have hr' : Reg m' L.db L.d 64144 := by
      have := handle.closeable.dreg
      rwa [db', d'] at this
    have st : At m' L.db (L.d + 8) (encode 32 (pcCode p2.pc)) := by
      rw [← db', ← d', hm]
      exact hstate.killStack _
    exact ret _ _ hr (by decide) (pcCode_ne_two _) hr' st
  | streamEnd =>
    change Handle L' g' { s with stage := .idle, parser := p2 } m' at handle
    have crun := streamEnd_call_crc_run E (cc := s.combinedCrc) post'
      (show L.db < m.size from lt_of_reg dreg) P.combined
      (show g.verbosity.toInt < 3 by omega)
    obtain ⟨g2, _, _, ht, _, hi, rep, _⟩ := result
    have ecbn : g'.currBlockNo = tick g.currBlockNo s := by
      have z : bump s.parser.pc p2.pc = 0 := by
        rw [parser_streamEnd_pc hrun]
        unfold bump
        rw [ite_eq_right]
        intro c
        have : idx Pc.ccrc4 = 40 := rfl
        omega
      rw [tk, z, hend rfl]
      exact (BitVec.add_zero _).symm
    refine ⟨L', g', { s with stage := .idle, parser := p2 }, m', hv, ecbn, handle, moved, frame,
      made, sink', tables', fun _ => window _ _ _ rep hi ht rfl rfl rfl, fun produced => ?_⟩
    have ep : pass s A produced =
        .inl (if s.combinedCrc != p2.storedCombinedCRC then .dataError else .streamEnd,
          { s with stage := .idle, parser := p2 }, produced) := by
      simp only [pass, stage, hrun]
      split <;> rfl
    rw [ep]
    refine ⟨rfl, rfl, 5, by omega, fun fuel => ?_⟩
    have f4 : (rb == (4 : BitVec 32) : Bool) = true := by
      rw [hr]
      rfl
    have dp : ({ L with pb := m.size } : Layout).dp = .mem L.db (L.d : Int) := rfl
    rw [show fuel + 5 = (fuel + 3) + 2 by omega, first (fuel + 3), f4]
    simp only [↓reduceIte]
    rw [show rb = Bits.ofBitVec (4 : BitVec 32) from hr, ← dp, crun fuel]
    split <;> rfl
  | block out =>
    change Handle L' g' { s with stage := .output, parser := p2, out := out } m' at handle
    obtain ⟨s1, _, fin, _, _, _, _, g2, _, _, ht, _, hi, rep⟩ := result
    have E' := handle.output rfl
    have ecbn : g'.currBlockNo = tick g.currBlockNo s := by
      have late := parser_block_pc hrun
      have e : bump s.parser.pc p2.pc = bump s.parser.pc .mtf1 := by
        unfold bump
        have m1 : 10 ≤ idx Pc.mtf1 ∧ idx Pc.mtf1 ≤ 31 := by decide
        have m2 : 10 ≤ idx p2.pc ∧ idx p2.pc ≤ 31 := by omega
        simp only [m1, m2, and_self]
      rw [tk, e]
      exact hblock out rfl
    refine ⟨L', g', { s with stage := .output, parser := p2, out := out }, m', hv, ecbn, handle,
      moved, frame, made, sink', tables', fun _ => window _ _ _ rep hi ht rfl rfl rfl,
      fun produced => ?_⟩
    have ep : pass s A produced =
        .inr ({ s with stage := .output, parser := p2, out := out }, A, produced) := by
      simp only [pass, stage, hrun]
    rw [ep]
    refine ⟨rfl, rfl, rfl, rfl, fun fuel => ?_⟩
    have hr' : Reg m' L.db L.d 64144 := by
      have := handle.closeable.dreg
      rwa [db', d'] at this
    have st : At m' L.db (L.d + 8) (encode 32 (2 : BitVec 32)) := by
      have := E'.state
      rwa [db', d'] at this
    have f4 : (rb == (4 : BitVec 32) : Bool) = false := by
      rw [hr]
      rfl
    have n2 : ((2 : BitVec 32) != (2 : BitVec 32)) = false := by decide
    rw [db', d', show fuel + 4 = (fuel + 2) + 2 by omega, first (fuel + 2), f4]
    simp only [Bool.false_eq_true, ↓reduceIte, run_step_succ, step, bb118, bb124, run_bind,
      run_pure, bits_simp, g8 m' hr', load8 m' _ hr' st, n2, Bits.run_branch]
  | dataError =>
    exact failed .dataError rfl result rfl (show BitVec.ofInt 32 (-4) ≠ 4 by decide)
      fun produced => by simp only [pass, stage, hrun]
  | dataErrorMagic =>
    exact failed .dataErrorMagic rfl result rfl (show BitVec.ofInt 32 (-5) ≠ 4 by decide)
      fun produced => by simp only [pass, stage, hrun]
  | memError =>
    exact failed .memError rfl result rfl (show BitVec.ofInt 32 (-3) ≠ 4 by decide)
      fun produced => by simp only [pass, stage, hrun]

end

end Bzip2.Bridge.Fn.BZ2_bzDecompress
