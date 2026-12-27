import fn.BZ2_bzDecompress.PassOutput

/-!
# `BZ2_bzDecompress`: one pass of the loop

**`pass_run`**: one pass of the `while (True)` of `BZ2_bzDecompress` (`bzlib.c:817-853`) on the
lifted blocks, from the loop's first block `bb15`, where `Handle L g s m` (`Between.lean`) holds
for an Oracle state `s` that has not halted. The run either returns, or comes back to `bb15` with
`Handle` for the Oracle's next state.

The Oracle's side is `Passes` and `pass` (`Count.lean`), each one unfolding of `Decompress.loop`.
A pass of the C is one unfolding, or two: a block that is written out falls through to the
parser's call (`bzlib.c:836-842`) without coming back to the loop's head.

For the induction over the passes:
* `After`: the memory after the pass, returned or not: `Handle`, what changed (`PassWrites`), what
  the caller sees of the output (`Delivered`) and, unless halted, the input window (`Source`).
  After an error `Handle` is `Closeable`, what `BZ2_bzDecompressEnd`'s `ClosePre` needs
  (`Closeable.closePre`, `BetweenEnd.lean`);
* a pass that goes on gives `Caller` again, for the advanced output window;
* the `currBlockNo` bound `BZ2_decompress` asks for is a hypothesis, `Bounded`; `Count.lean`'s
  `Room` gives it (`Room.bounded`) and is kept by the passes (`room_passes`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Frame GrowingFrame Preserves
  Bytes Disj cap idx pcCode enc32_length encodePtr_length run_load32 run_gep1)

/-- The three callees' contracts. -/
structure Specs (E : Env) : Prop where
  decompress : BZ2_decompress.Spec E (E.call "BZ2_decompress")
  fast : unRLE_obuf_to_output_FAST.Spec E (E.call "unRLE_obuf_to_output_FAST")
  small : unRLE_obuf_to_output_SMALL.Spec E (E.call "unRLE_obuf_to_output_SMALL")

/-- What a call has from its caller at the head of the loop: the windows with room `A` left and
`t` for `total_in` (`Source`, `Sink`), the constant tables, an input window apart from the output
buffer, the allocator for a call from a header label, 16 bytes of stack, and `verbosity < 2`, so
that nothing is printed. -/
structure Caller (E : Env) (L : Layout) (g : Ghost) (s : OState) (t : BitVec 64)
    (nextOut : Ptr) (ob oo A : Nat) (m : Mem) : Prop where
  source : Source L s.parser t m
  sink : Sink L s.parser nextOut ob oo A m
  tables : Tables32 E.glob L s.parser ob A m
  apart : ∀ k, s.parser.pos ≤ k → k < s.parser.inEnd → ¬ Bytes ob oo A L.ib (L.io + k)
  header : s.stage = .parsing → idx s.parser.pc ≤ 3 → HeaderCall E L s.parser m
  room : StackRoom E m 16
  verbosity : g.verbosity.toInt < 2

/-- `currBlockNo` is below the maximum wherever this pass can call the parser from a label that
still passes `decompress.c:237`. -/
def Bounded (g : Ghost) (s : OState) : Prop :=
  (s.stage = .parsing ∧ idx s.parser.pc ≤ 9) ∨ s.stage = .output →
    g.currBlockNo ≠ BitVec.intMax 32

/-- `Room` (`Count.lean`) gives the bound. -/
theorem Room.bounded {g : Ghost} {s : OState} (h : Room g.currBlockNo s) : Bounded g s := by
  rintro (⟨c, c9⟩ | c)
  · exact room_spec h c c9
  · intro e
    simp only [Room, potential, owedStage, c, e] at h
    omega

/-- A memory is a frame of itself. -/
theorem growing_refl (W : Nat → Nat → Prop) (m : Mem) : GrowingFrame W m m :=
  ⟨Mem.Same.refl _, fun _ x hb => ⟨x, hb, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩

/-- The output `out` of a pass, as the caller sees it (`bzlib.h:64-67`): the bytes from
`next_out`, and `next_out`, `avail_out` and `total_out` advanced by them. -/
structure Delivered (L : Layout) (nextOut : Ptr) (ob oo A : Nat) (out : ByteArray)
    (m m' : Mem) : Prop where
  room : out.size ≤ A
  next : At m' L.sb (L.s + 24) (encodePtr (advance nextOut ob oo out.size))
  avail : At m' L.sb (L.s + 32) (encode 32 (BitVec.ofNat 32 (A - out.size)))
  total : ∀ lo hi : BitVec 32, At m L.sb (L.s + 36) (encode 32 lo) →
    At m L.sb (L.s + 40) (encode 32 hi) →
    At m' L.sb (L.s + 36) (encode 32 (lo + BitVec.ofNat 32 out.size)) ∧
    At m' L.sb (L.s + 40) (encode 32 (hi + BitVec.ofNat 32 ((lo.toNat + out.size) / 2 ^ 32)))
  bytes : out.size ≠ 0 → At m' ob oo (bytesOf out)

/-- The memory after a pass that started in `m` with the state `s`: `m'` holds `s'`. -/
structure After (E : Env) (L : Layout) (g : Ghost) (s : OState) (t : BitVec 64) (nextOut : Ptr)
    (ob oo A : Nat) (m : Mem) (L' : Layout) (g' : Ghost) (s' : OState) (out : ByteArray)
    (m' : Mem) : Prop where
  handle : Handle L' g' s' m'
  verbosity : g'.verbosity = g.verbosity
  moved : Moved L L' s.parser s'.parser m
  frame : GrowingFrame (PassWrites L s.parser ob oo A) m m'
  made : Made E L L' s.parser s'.parser m m'
  delivered : Delivered L nextOut ob oo A out m m'
  source : (∀ status, s'.stage ≠ .halted status) → Source L' s'.parser t m'

theorem Written.delivered {L nextOut ob oo A r m m'} (h : Written L nextOut ob oo A r m m') :
    Delivered L nextOut ob oo A r.bytes m m' := by
  have e : r.avail = A - r.bytes.size := by have := h.room; omega
  exact ⟨by have := h.room; omega, h.next, e ▸ h.avail, h.total, h.bytes⟩

/-- No output: `next_out`, `avail_out` and `total_out` are as they were. -/
theorem Delivered.none {L p nextOut ob oo A m m'} (sink : Sink L p nextOut ob oo A m')
    (total : ∀ o (v : BitVec 32), o = L.s + 36 ∨ o = L.s + 40 → At m L.sb o (encode 32 v) →
      At m' L.sb o (encode 32 v)) :
    Delivered L nextOut ob oo A ByteArray.empty m m' := by
  have z : ByteArray.empty.size = 0 := rfl
  refine ⟨by omega, ?_, by rw [z]; exact sink.avail, fun lo hi h1 h2 => ?_, fun c => absurd z c⟩
  · simpa only [z, advance, ↓reduceIte] using sink.next
  · have e1 : lo + BitVec.ofNat 32 0 = lo := BitVec.add_zero _
    have e2 : hi + BitVec.ofNat 32 ((lo.toNat + 0) / 2 ^ 32) = hi := by
      rw [Nat.add_zero, Nat.div_eq_of_lt lo.isLt]
      exact BitVec.add_zero _
    rw [z, e1, e2]
    exact ⟨total _ _ (Or.inl rfl) h1, total _ _ (Or.inr rfl) h2⟩

section
variable {E : Env} {L : Layout} {g : Ghost} {s : OState} {m : Mem}

/-- The caller's state after an output stage: what `parser_run` or the next pass needs. -/
theorem Caller.after_output {t : BitVec 64} {nextOut : Ptr} {ob oo A : Nat}
    (c : Caller E L g s t nextOut ob oo A m) (ds : Disj L.db L.d 64144 L.sb L.s 80)
    {g' : Ghost} {s' : OState} {m' : Mem} {out : ByteArray}
    (F : Frame (StageWrites L ob oo A) m m') (W : Delivered L nextOut ob oo A out m m')
    (moved : Moved L L s.parser s'.parser m) (same : Source L s.parser t m' →
      Source L s'.parser t m') (verbosity : g'.verbosity = g.verbosity)
    (window : s'.parser.pos = s.parser.pos ∧ s'.parser.inEnd = s.parser.inEnd)
    (header : s'.stage = .parsing → ¬ idx s'.parser.pc ≤ 3) :
    Caller E L g' s' t (advance nextOut ob oo out.size) ob (oo + out.size) (A - out.size) m' := by
  have growing : GrowingFrame (StageWrites L ob oo A) m m' := F.growing
  have le := W.room
  have end_ : oo + out.size + (A - out.size) = oo + A := by omega
  have stream : ∀ k, L.s ≤ k → k < L.s + 20 → ¬ StageWrites L ob oo A L.sb k := by
    rintro k k1 k2 (h | h | h)
    · unfold Bytes at h
      unfold Disj at ds
      omega
    · unfold Bytes at h
      omega
    · have d := c.sink.stream
      unfold Disj at d
      unfold Bytes at h
      omega
  have src : Source L s.parser t m' :=
    c.source.carry (Moved.refl L s.parser s.parser m rfl rfl rfl rfl) growing stream
      fun k k1 k2 h => by
        have out := c.source.outside k k1 k2
        rcases h with h | h | h
        · exact out.d h
        · exact out.s ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
        · exact c.apart k k1 k2 h
  have sink : Sink L s.parser (advance nextOut ob oo out.size) ob (oo + out.size) (A - out.size)
      m' := by
    refine
      { next := W.next
        avail := W.avail
        A32 := by have := c.sink.A32; omega
        buffer := fun hA => ?_
        outside := fun k k1 k2 => ?_
        stream := by
          have d := c.sink.stream
          unfold Disj at d ⊢
          omega }
    · obtain ⟨e, x, hx, live, wr, size⟩ := c.sink.buffer (by omega)
      obtain ⟨y, hy, l, w, sz⟩ := Preserves.object F.obj hx
      refine ⟨?_, y, hy, l.trans live, w.trans wr, by rw [sz]; omega⟩
      unfold advance
      split
      · rename_i z
        rw [z, Nat.add_zero]
        exact e
      · rfl
    · exact (Moved.refl L s.parser s.parser m rfl rfl rfl rfl).outside growing.same.1
        (c.sink.outside k (by omega) (by omega))
  refine
    { source := same src
      sink := ?_
      tables := ?_
      apart := fun k k1 k2 h => ?_
      header := fun p h => absurd h (header p)
      room := c.room.of_same growing.same
      verbosity := verbosity ▸ c.verbosity }
  · exact sink.carry ⟨moved.layout, fun b k old => moved.arrays b k (F.size ▸ old), moved.shape⟩
      (growing_refl (fun _ _ => False) m') fun _ _ _ f => f
  · refine c.tables.carry moved growing (fun b k o apart h => ?_) (by omega)
    rcases h with h | h | h
    · exact o.d h
    · exact o.s ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩
    · unfold Bytes at h
      exact apart (by omega) h.1
  · rw [window.1] at k1
    rw [window.2] at k2
    rw [moved.ib, moved.io] at h
    refine c.apart k k1 k2 ?_
    unfold Bytes at h ⊢
    omega

/-- A parser call, in the terms of `After` (with no output of its own). -/
theorem parser_after (specs : Specs E) (h : Handle L g s m) (stage : s.stage = .parsing)
    {t : BitVec 64} {nextOut : Ptr} {ob oo A : Nat}
    (c : Caller E L g s t nextOut ob oo A m)
    (bound : idx s.parser.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32) :
    ∃ (L' : Layout) (g' : Ghost) (s' : OState) (m' : Mem),
      g'.currBlockNo = tick g.currBlockNo s ∧
      After E L g s t nextOut ob oo A m L' g' s' ByteArray.empty m' ∧
      GrowingFrame (ParserWrites L s.parser) m m' ∧ Sink L' s'.parser nextOut ob oo A m' ∧
      Tables32 E.glob L' s'.parser ob A m' ∧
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
  obtain ⟨L', g', s', m', hv, hn, handle, moved, frame, made, sink, tables, source, run⟩ :=
    parser_run specs.decompress h stage c.verbosity c.room (c.header stage) bound c.source c.sink
      c.tables
  have ds := (h.parsing stage).base.ds
  refine ⟨L', g', s', m', hn, ?_, frame, sink, tables, run⟩
  refine
    { handle := handle
      verbosity := hv
      moved := moved
      frame := GrowingFrame.mono_old frame fun _ _ _ w => ParserWrites.pass w
      made := made
      delivered := ?_
      source := source }
  have z : ByteArray.empty.size = 0 := rfl
  refine Delivered.none (p := s.parser) ?_ fun o v ho ha => ?_
  · refine
      { next := ?_, avail := ?_, A32 := c.sink.A32, buffer := fun hA => ?_,
        outside := ?_, stream := c.sink.stream }
    · have := sink.next
      rwa [moved.sb, moved.s] at this
    · have := sink.avail
      rwa [moved.sb, moved.s] at this
    · obtain ⟨e, x, hx, live, wr, size⟩ := c.sink.buffer hA
      obtain ⟨y, hy, l, w, sz⟩ := Preserves.object frame.obj hx
      exact ⟨e, y, hy, l.trans live, w.trans wr, by rw [sz]; exact size⟩
    · exact fun k k1 k2 =>
        (Moved.refl L s.parser s.parser m rfl rfl rfl rfl).outside frame.same.1
          (c.sink.outside k k1 k2)
  · refine Preserves.at_ frame.obj ha fun k k1 k2 w => ?_
    rw [enc32_length] at k2
    rcases w with w | w | w | w
    · unfold Bytes at w
      unfold Disj at ds
      omega
    · unfold Bytes at w
      omega
    · have base := (h.parsing stage).base
      rcases w with ⟨f, w⟩ | ⟨f, w⟩ | ⟨f, w⟩
      · have d := (base.ttArr f).s
        unfold Disj at d
        unfold Bytes at w
        omega
      · have d := (base.llArr f).s
        unfold Disj at d
        unfold Bytes at w
        omega
      · have d := (base.ll4Arr f).s
        unfold Disj at d
        unfold Bytes at w
        omega
    · exact (h.parsing stage).base.heapS k w ⟨by omega, by omega⟩

/-- The parser reads on in the same window. -/
theorem parser_window (s : PState) :
    s.pos ≤ (Parser.run s).2.pos ∧ (Parser.run s).2.inEnd = s.inEnd := by
  obtain ⟨u, t, _⟩ := parser_counts (m := s) (ret := (Parser.run s).1) (m' := (Parser.run s).2) rfl
  exact ⟨t.pos, t.inEnd⟩

/-- **One pass of the loop** (`bzlib.c:817-853`) from its first block `bb15`, on a memory that
holds the Oracle state `s` (`Handle`), which has not halted, with `room A`, `produced` reported so
far, the caller's windows (`Caller`) and the bound on `currBlockNo` (`Bounded`).

There are a state `s'`, a memory `m'` holding it and the bytes `out` of this pass (`After`), and
the pass either

* **returns** within 16 blocks with `status`, in `m'`: the Oracle's passes reach a state on which
  `pass` gives `status`, `s'` and `produced ++ out`, so `loop` returns that with any fuel above
  `passBound s`;
* or **goes on**: within 16 blocks it is back at `bb15` in `m'`, the Oracle has taken `n ≥ 1`
  passes to `s'`, which `loop` goes on with, `passBound` has fallen, and `Caller` holds again. -/
theorem pass_run (specs : Specs E) (h : Handle L g s m) (live : ∀ status, s.stage ≠ .halted status)
    {t : BitVec 64} {nextOut : Ptr} {ob oo A : Nat}
    (c : Caller E L g s t nextOut ob oo A m) (bound : Bounded g s) (produced : ByteArray) :
    ∃ (L' : Layout) (g' : Ghost) (s' : OState) (out : ByteArray) (m' : Mem),
      After E L g s t nextOut ob oo A m L' g' s' out m' ∧
      ((∃ (status : Status) (k : Nat), k ≤ 16 ∧
          (∀ fuel, (Step.run (step E) (fuel + k) (.bb15 (.mem L.db (L.d : Int)))).run m =
            .ok (Bits.ofBitVec (BitVec.ofInt 32 status.code), m')) ∧
          (∃ n s1 a1 p1 n1, Passes s A produced g.currBlockNo n s1 a1 p1 n1 ∧
            pass s1 a1 p1 = .inl (status, s', produced ++ out) ∧ g'.currBlockNo = tick n1 s1) ∧
          ∀ fuel, passBound s < fuel → loop fuel s A produced = (status, s', produced ++ out)) ∨
        (∃ k n : Nat, k ≤ 16 ∧ 1 ≤ n ∧
          (∀ fuel, (Step.run (step E) (fuel + k) (.bb15 (.mem L.db (L.d : Int)))).run m =
            (Step.run (step E) fuel (.bb15 (.mem L'.db (L'.d : Int)))).run m') ∧
          Passes s A produced g.currBlockNo n s' (A - out.size) (produced ++ out)
            g'.currBlockNo ∧
          (∀ fuel, loop (fuel + n) s A produced =
            loop fuel s' (A - out.size) (produced ++ out)) ∧
          passBound s' < passBound s ∧
          (∀ status, s'.stage ≠ .halted status) ∧
          Caller E L' g' s' t (advance nextOut ob oo out.size) ob (oo + out.size) (A - out.size)
            m')) := by
  -- the `loop` equations, from the passes
  have ends : ∀ {n s1 a1 p1 n1 r}, Passes s A produced g.currBlockNo n s1 a1 p1 n1 →
      pass s1 a1 p1 = .inl r → ∀ fuel, passBound s < fuel → loop fuel s A produced = r := by
    intro n s1 a1 p1 n1 r P e fuel big
    have := passes_bound P
    have eq : fuel = (fuel - n - 1 + 1) + n := by omega
    rw [eq, loop_passes P, loop_succ, e]
  have goes : ∀ {n s1 a1 p1 n1}, 1 ≤ n → Passes s A produced g.currBlockNo n s1 a1 p1 n1 →
      (∀ fuel, loop (fuel + n) s A produced = loop fuel s1 a1 p1) ∧ passBound s1 < passBound s :=
    fun hn P => ⟨fun fuel => loop_passes P fuel, by have := passes_bound P; omega⟩
  have base : Closeable L s.parser m := h.closeable
  have gp : ∀ mm, Reg mm L.db L.d 64144 →
      (gep (.mem L.db (L.d : Int)) [8]).run mm = .ok (.mem L.db ((L.d : Int) + 8), mm) :=
    fun mm hm => run_gep1 hm 8 (by omega) (by omega) (by omega) (by omega)
  have load8 : ∀ (v : BitVec 32), At m L.db (L.d + 8) (encode 32 v) →
      (load 32 (.mem L.db ((L.d : Int) + 8)) 8).run m = .ok (Bits.ofBitVec v, m) :=
    fun v hat => run_load32 base.dreg (k := L.d + 8) (by push_cast; rfl) hat
      (by have := base.dalign; omega)
  cases stage : s.stage with
  | halted status => exact absurd stage (live status)
  | idle =>
    have I := h.idle stage
    have nil : produced ++ ByteArray.empty = produced := ByteArray.append_empty
    have e : pass s A produced = .inl (.sequenceError, s, produced ++ ByteArray.empty) := by
      rw [nil]
      simp only [pass, stage]
    refine ⟨L, g, s, ByteArray.empty, m,
      { handle := h
        verbosity := rfl
        moved := Moved.refl L s.parser s.parser m rfl rfl rfl rfl
        frame := growing_refl _ _
        made := .of_size rfl fun _ => id
        delivered := Delivered.none c.sink fun _ _ _ ha => ha
        source := fun _ => c.source },
      Or.inl ⟨.sequenceError, 2, by omega, fun fuel => ?_,
        ⟨0, s, A, produced, g.currBlockNo, .zero, e, ?_⟩, ends .zero e⟩⟩
    · have n1 : ((1 : BitVec 32) == (1 : BitVec 32)) = true := by decide
      simp only [run_step_succ, step, bb15, bb125, run_bind, run_pure, bits_simp,
        gp m base.dreg, load8 _ I.state, n1, Bits.run_branch, ↓reduceIte]
      rfl
    · simp only [tick, stage]
  | parsing =>
    have P := h.parsing stage
    obtain ⟨L', g', s', m', hn, after, _, sink, tables, run⟩ := parser_after specs h stage c
      fun c9 => bound (Or.inl ⟨stage, c9⟩)
    have nil : produced ++ ByteArray.empty = produced := ByteArray.append_empty
    have head : ∀ fuel, (Step.run (step E) (fuel + 2) (.bb15 (.mem L.db (L.d : Int)))).run m =
        (Step.run (step E) fuel (.bb92 (.mem L.db (L.d : Int)))).run m := by
      intro fuel
      have n1 : (pcCode s.parser.pc == (1 : BitVec 32)) = false :=
        beq_eq_false_iff_ne.mpr (pcCode_ne_one _)
      have n2 : (pcCode s.parser.pc == (2 : BitVec 32)) = false :=
        beq_eq_false_iff_ne.mpr (pcCode_ne_two _)
      simp only [run_step_succ, step, bb15, bb20, run_bind, run_pure, bits_simp, gp m base.dreg,
        load8 _ P.state, n1, n2, Bits.run_branch, Bool.false_eq_true, ↓reduceIte]
    have run := run produced
    refine ⟨L', g', s', ByteArray.empty, m', after, ?_⟩
    rcases hp : pass s A produced with ⟨status, s1, p1⟩ | ⟨s1, a1, p1⟩
    · rw [hp] at run
      obtain ⟨rfl, rfl, k, hk, run⟩ := run
      have e : pass s A p1 = .inl (status, s1, p1 ++ ByteArray.empty) := by rw [nil]; exact hp
      refine Or.inl ⟨status, k + 2, by omega, fun fuel => ?_,
        ⟨0, s, A, p1, g.currBlockNo, .zero, e, hn⟩, ends .zero e⟩
      rw [← Nat.add_assoc, head, run]
    · rw [hp] at run
      obtain ⟨rfl, rfl, rfl, output, run⟩ := run
      have z : a1 - ByteArray.empty.size = a1 := Nat.sub_zero _
      have one : Passes s a1 p1 g.currBlockNo 1 s1 (a1 - ByteArray.empty.size)
          (p1 ++ ByteArray.empty) g'.currBlockNo := by
        rw [z, nil, hn]
        exact .succ .zero hp
      refine Or.inr ⟨6, 1, by omega, le_refl _, fun fuel => ?_, one, (goes (le_refl _) one).1,
        (goes (le_refl _) one).2, fun status e => (by rw [output] at e; cases e), ?_⟩
      · rw [show fuel + 6 = (fuel + 4) + 2 by omega, head, run]
      · have zero : ByteArray.empty.size = 0 := rfl
        have adv : advance nextOut ob oo ByteArray.empty.size = nextOut := rfl
        rw [adv, z, zero, Nat.add_zero]
        -- the window: the parser's, with the same output window
        have w : s1.parser = (Parser.run s.parser).2 := by
          rcases pass_next hp with ⟨o, _⟩ | ⟨_, _, w, _⟩
          · rw [stage] at o
            cases o
          · exact w
        have win := parser_window s.parser
        rw [← w] at win
        refine
          { source := after.source fun status e => by rw [output] at e; cases e
            sink := sink
            tables := tables
            apart := fun k k1 k2 hit => ?_
            header := fun p => by rw [output] at p; cases p
            room := c.room.of_same after.frame.same
            verbosity := after.verbosity ▸ c.verbosity }
        rw [after.moved.ib, after.moved.io] at hit
        exact c.apart k (by omega) (by omega) hit
  | output =>
    have P := h.output stage
    have ds := P.base.ds
    obtain ⟨g1, s1, m1, hv, hn, h1, moved, F, W, run⟩ :=
      output_run specs.fast specs.small h stage c.verbosity
        (show StackRoom E m 0 by
          have := c.room
          unfold StackRoom at this ⊢
          omega) c.sink c.tables
    set r := Output.run s.parser.small s.out A with hr
    have delivered := W.delivered
    have run := run produced
    have frame : GrowingFrame (PassWrites L s.parser ob oo A) m m1 :=
      GrowingFrame.mono_old F.growing fun _ _ _ w => StageWrites.pass w
    -- what `output_run` leaves of the parser: its window, and the label after a block
    have key : s1.parser = s.parser ∨ s1.parser = { s.parser with pc := .blkhdr1 } := by
      rcases hp : pass s A produced with ⟨status, s2, p2⟩ | ⟨s2, a2, p2⟩
      · rw [hp] at run
        obtain ⟨rfl, _⟩ := run
        have := hp
        simp only [pass, stage] at this
        split at this
        · cases this
          exact Or.inl rfl
        split at this
        · split at this
          · cases this
            exact Or.inl rfl
          · cases this
        · cases this
          exact Or.inl rfl
      · rw [hp] at run
        obtain ⟨rfl, _⟩ := run
        rcases pass_next hp with ⟨_, _, w⟩ | ⟨o, _⟩
        · exact Or.inr w
        · rw [stage] at o
          cases o
    have same : (s1.parser.pos = s.parser.pos ∧ s1.parser.inEnd = s.parser.inEnd) ∧
        (Source L s.parser t m1 → Source L s1.parser t m1) := by
      rcases key with e | e <;> rw [e]
      · exact ⟨⟨rfl, rfl⟩, id⟩
      · exact ⟨⟨rfl, rfl⟩, fun x =>
          { x with outside := fun k k1 k2 => { x.outside k k1 k2 with } }⟩
    have made1 : Made E L L s.parser s1.parser m m1 := by
      refine .of_size F.size fun b h => ?_
      rcases key with e | e <;> rw [e] <;> exact h
    have header : s1.stage = .parsing → s1.parser.pc = .blkhdr1 → ¬ idx s1.parser.pc ≤ 3 :=
      fun _ e => by
        rw [e]
        decide
    have source1 : Source L s.parser t m1 := by
      have stream : ∀ k, L.s ≤ k → k < L.s + 20 → ¬ StageWrites L ob oo A L.sb k := by
        rintro k k1 k2 (w | w | w)
        · unfold Bytes at w
          unfold Disj at ds
          omega
        · unfold Bytes at w
          omega
        · have d := c.sink.stream
          unfold Disj at d
          unfold Bytes at w
          omega
      refine c.source.carry (Moved.refl L s.parser s.parser m rfl rfl rfl rfl) F.growing stream
        fun k k1 k2 w => ?_
      have o := c.source.outside k k1 k2
      rcases w with w | w | w
      · exact o.d w
      · exact o.s ⟨w.1, by have := w.2.1; omega, by have := w.2.2; omega⟩
      · exact c.apart k k1 k2 w
    have after1 : After E L g s t nextOut ob oo A m L g1 s1 r.bytes m1 :=
      { handle := h1
        verbosity := hv
        moved := moved
        frame := frame
        made := made1
        delivered := delivered
        source := fun _ => same.2 source1 }
    rcases hp : pass s A produced with ⟨status, s2, p2⟩ | ⟨s2, a2, p2⟩
    · -- the output call ends the pass
      rw [hp] at run
      obtain ⟨rfl, rfl, k, hk, run⟩ := run
      refine ⟨L, g1, s2, r.bytes, m1, after1, Or.inl ⟨status, k, by omega, run,
        ⟨0, s, A, produced, g.currBlockNo, .zero, hp, ?_⟩, ends .zero hp⟩⟩
      rw [hn]
      simp only [tick, stage]
    · -- the block is written out: on to the parser
      rw [hp] at run
      obtain ⟨rfl, ea, rfl, parsing, pc, run⟩ := run
      have eavail : a2 = A - r.bytes.size := by
        have := W.room
        omega
      have c1 : Caller E L g1 s2 t (advance nextOut ob oo r.bytes.size) ob (oo + r.bytes.size)
          (A - r.bytes.size) m1 :=
        c.after_output ds F delivered moved same.2 hv same.1 fun p => header p pc
      have one : Passes s A produced g.currBlockNo 1 s2 (A - r.bytes.size)
          (produced ++ r.bytes) g1.currBlockNo := by
        have e : tick g.currBlockNo s = g1.currBlockNo := by
          rw [hn]
          simp only [tick, stage]
        rw [← eavail, ← e]
        exact .succ .zero hp
      obtain ⟨L', g', s', m', hn', after2, F2, sink, tables, run2⟩ :=
        parser_after specs h1 parsing c1 fun _ => hn ▸ bound (Or.inr stage)
      -- the two halves together
      have size : m1.size = m.size := F.size
      have moved' : Moved L L' s.parser s'.parser m := by
        refine ⟨after2.moved.layout, fun b k old w => ?_,
          fun h => after2.moved.shape (moved.shape h)⟩
        rcases after2.moved.arrays b k (size ▸ old) w with w | w
        · exact moved.arrays b k old w
        · exact Or.inr w
      have frame2 : GrowingFrame (PassWrites L s.parser ob oo A) m1 m' := by
        refine GrowingFrame.mono_old F2 fun b k old w => ?_
        rcases w with w | w | w | w
        · exact Or.inl w
        · exact Or.inr (Or.inl ⟨w.1, w.2.1, by have := w.2.2; omega⟩)
        · rcases moved.arrays b k (size ▸ old) w with w | w
          · exact Or.inr (Or.inr (Or.inl w))
          · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      have D := after2.delivered
      -- the parser keeps what the output call delivered
      have keepStream : ∀ o bs, At m1 L.sb o bs → L.s + 20 ≤ o → o + bs.length ≤ L.s + 80 →
          At m' L.sb o bs := by
        intro o bs ha h0 h1'
        refine Preserves.at_ F2.obj ha fun k k1 k2 w => ?_
        have B := (h1.parsing parsing).base
        rcases w with w | w | w | w
        · unfold Bytes at w
          unfold Disj at ds
          omega
        · unfold Bytes at w
          omega
        · rcases w with ⟨f, w⟩ | ⟨f, w⟩ | ⟨f, w⟩
          · have d := (B.ttArr f).s
            unfold Disj at d
            unfold Bytes at w
            omega
          · have d := (B.llArr f).s
            unfold Disj at d
            unfold Bytes at w
            omega
          · have d := (B.ll4Arr f).s
            unfold Disj at d
            unfold Bytes at w
            omega
        · exact B.heapS k w ⟨by omega, by omega⟩
      have word : ∀ o (v : BitVec 32), At m1 L.sb (L.s + o) (encode 32 v) → 20 ≤ o → o + 4 ≤ 80 →
          At m' L.sb (L.s + o) (encode 32 v) := fun o v ha h0 h1' =>
        keepStream _ _ ha (by omega) (by rw [enc32_length]; omega)
      have delivered' : Delivered L nextOut ob oo A r.bytes m m' := by
        refine
          { room := delivered.room
            next := keepStream _ _ delivered.next (by omega) (by rw [encodePtr_length]; omega)
            avail := word 32 _ delivered.avail (by omega) (by omega)
            total := fun lo hi x y =>
              ⟨word 36 _ (delivered.total lo hi x y).1 (by omega) (by omega),
                word 40 _ (delivered.total lo hi x y).2 (by omega) (by omega)⟩
            bytes := fun nz => Preserves.at_ F2.obj (delivered.bytes nz) fun k k1 k2 => ?_ }
        rw [bytesOf_length] at k2
        have le := delivered.room
        have o : Outside L s2.parser m1 ob k :=
          moved.outside (Nat.le_of_eq size.symm) (c.sink.outside k k1 (by omega))
        exact o.not_parser
      have has : ∃ b, BZ2_decompress.ArrayObj L s2.parser b := by
        have inv := (h1.parsing parsing).inv.toInvCommon
        have hb := has_array (L := L) inv (by rw [pc]; decide)
        exact hb
      have A' : After E L g s t nextOut ob oo A m L' g' s' r.bytes m' :=
        { handle := after2.handle
          verbosity := after2.verbosity.trans hv
          moved := moved'
          frame := GrowingFrame.trans frame frame2
          made := made1.trans after2.made F2 (by rw [pc]; decide) has
          delivered := delivered'
          source := after2.source }
      have run2 := run2 (produced ++ r.bytes)
      refine ⟨L', g', s', r.bytes, m', A', ?_⟩
      rcases hp2 : pass s2 (A - r.bytes.size) (produced ++ r.bytes) with
        ⟨status, s3, p3⟩ | ⟨s3, a3, p3⟩
      · rw [hp2] at run2
        obtain ⟨rfl, rfl, k, hk, run2⟩ := run2
        refine Or.inl ⟨status, k + 11, by omega, fun fuel => ?_,
          ⟨1, s2, _, _, _, one, hp2, hn'⟩, ends one hp2⟩
        rw [← Nat.add_assoc, run, run2]
      · rw [hp2] at run2
        obtain ⟨rfl, rfl, rfl, output, run2⟩ := run2
        have two : Passes s A produced g.currBlockNo 2 s3 (A - r.bytes.size)
            (produced ++ r.bytes) g'.currBlockNo := by
          rw [hn']
          exact .succ one hp2
        refine Or.inr ⟨15, 2, by omega, by omega, fun fuel => ?_, two, (goes (by omega) two).1,
          (goes (by omega) two).2, fun status e => (by rw [output] at e; cases e), ?_⟩
        · rw [show fuel + 15 = (fuel + 4) + 11 by omega, run, run2]
        have w : s3.parser = (Parser.run s2.parser).2 := by
          rcases pass_next hp2 with ⟨o, _⟩ | ⟨_, _, w, _⟩
          · rw [parsing] at o
            cases o
          · exact w
        have win := parser_window s2.parser
        rw [← w] at win
        have le := delivered.room
        refine
          { source := A'.source fun status e => by rw [output] at e; cases e
            sink := sink
            tables := tables
            apart := fun k k1 k2 hit => ?_
            header := fun p => by rw [output] at p; cases p
            room := c1.room.of_same after2.frame.same
            verbosity := A'.verbosity ▸ c.verbosity }
        rw [A'.moved.ib, A'.moved.io] at hit
        refine c.apart k (by have := same.1.1; omega) (by have := same.1.2; omega) ?_
        unfold Bytes at hit ⊢
        omega

end

end Bzip2.Bridge.Fn.BZ2_bzDecompress
