import fn.BZ2_bzDecompress.CallOracle
import fn.BZ2_bzDecompress.CallPasses
import fn.BZ2_bzDecompress.Proof

/-!
# `BZ2_bzDecompress`: one call

`call_run`: from the function's entry, on a memory that holds the Oracle's state between two calls
(`CallPre`), the lifted code returns what `Decompress.stepAt` answers and leaves the memory
`CallPost` describes. The three parameter checks pass (`bzlib.c:812-815`), and the loop is
`passes_run` (`CallPasses.lean`).

`Call` are the parameters of one call that the Oracle and the caller choose: the input window,
the room and the allocator (the arguments of `stepAt`), `total_in`, and where the output goes.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost PState At Reg Frame GrowingFrame Preserves
  Bytes Disj cap idx enc32_length encodePtr_length run_gep1 run_gep0 run_loadPtr')

/-- One call of `BZ2_bzDecompress`: the arguments of `stepAt`, and what the caller has in the
stream beside them. -/
structure Call where
  /-- The caller's input buffer, of which the call gets `avail` bytes from byte `start`. -/
  buf : ByteArray
  start : Nat
  avail : Nat
  /-- `avail_out`. -/
  room : Nat
  /-- The Oracle's allocator before the call. -/
  alloc : Alloc
  /-- `total_in` less `start`. -/
  totalIn : BitVec 64
  /-- `next_out`; with room, it is byte `oo` of object `ob`. -/
  nextOut : Ptr
  ob : Nat
  oo : Nat

/-- The end of the call's input in `buf`, as `stepAt` computes it. -/
def Call.inEnd (c : Call) : Nat := min (c.start + c.avail) c.buf.size

/-- The Oracle's state with the call's input and allocator. -/
def Call.begin (c : Call) (s : OState) : OState := startCall s c.buf c.start c.avail c.alloc

/-- **What a call assumes of the memory**, for the Oracle's state `s`:

* `handle`: the memory holds `s`, as `BZ2_bzDecompressInit` and every call that ends without an
  error leave it;
* `live`: no call has ended with `BZ_DATA_ERROR` (other than by the combined CRC),
  `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR`;
* `caller`: the caller's windows, the constant tables, the allocator while the header is being
  read, 16 bytes of stack and `verbosity < 2` (`Caller`, `Pass.lean`);
* `blocks`: `s->currBlockNo` is small enough for the input. `credit` starts at 32
  (`credit_init`) and goes up by at most 8 for each byte consumed, so a stream reaches the bound
  only past 21 GB of input. -/
structure CallPre (E : Env) (L : Layout) (g : Ghost) (s : OState) (c : Call) (m : Mem) :
    Prop where
  handle : Handle L g s m
  live : ∀ status, s.stage ≠ .halted status
  caller : Caller E L g (c.begin s) c.totalIn c.nextOut c.ob c.oo c.room m
  blocks : credit g.currBlockNo s + 8 * (c.inEnd - c.start) ≤ 80 * (BitVec.intMax 32).toNat

/-- **What a call leaves**, for the Oracle's answer `r` (`stepAt`): the return value `rb` and the
memory `m'`, with the layout `L'` and the ghost `g'` for the next call. -/
structure CallPost (E : Env) (L : Layout) (g : Ghost) (s : OState) (c : Call) (m : Mem)
    (r : Bzip2.Oracle.Stream.Step × OState × Alloc) (rb : Bits 32) (L' : Layout) (g' : Ghost)
    (m' : Mem) : Prop where
  status : rb = Bits.ofBitVec (BitVec.ofInt 32 r.1.status.code)
  /-- The memory holds the Oracle's next state. After an error (`r.2.1` halted) this is only
  `Closeable`: the `DState`'s other fields need not match the Oracle. -/
  handle : Handle L' g' r.2.1 m'
  /-- In every case, errors included, what `BZ2_bzDecompressEnd` reads, and that the block arrays
  can be freed (`Blocks`). -/
  close : Closeable L' r.2.1.parser m'
  verbosity : g'.verbosity = g.verbosity
  blocks : credit g'.currBlockNo r.2.1 ≤ credit g.currBlockNo s + 8 * r.1.consumed
  /-- The layout changes only in the block arrays and in the place of the parser's local `pos`. -/
  moved : Moved L L' s.parser r.2.1.parser m
  /-- The input consumed is inside the window. -/
  consumed : r.1.consumed ≤ c.inEnd - c.start
  /-- Unless the call ended with an error: `next_in`, `avail_in` and `total_in` have moved over the
  input consumed, and the rest of the window is as it was. -/
  input : (∀ status, r.2.1.stage ≠ .halted status) →
    Source L' (renewState r.2.1.parser c.buf (c.start + r.1.consumed) c.inEnd r.2.2) c.totalIn m'
  /-- The bytes reported are in the buffer, and `next_out`, `avail_out` and `total_out` have moved
  over them. -/
  output : Delivered L c.nextOut c.ob c.oo c.room r.1.produced m m'
  /-- Nothing else changes. The whole buffer of `avail_out` bytes is among the bytes that may
  change: on corrupt data the fast mode writes bytes that it does not report. -/
  frame : GrowingFrame (PassWrites L s.parser c.ob c.oo c.room) m m'
  /-- No object is lost: a new object that is live is a block array of the next state, which
  `BZ2_bzDecompressEnd` frees, or something that the allocator made beside its blocks. After an
  error too. -/
  made : Made E L L' s.parser r.2.1.parser m m'
  /-- `opaque`, `bzalloc`, `bzfree` and `state` in the stream are as they were. -/
  slots : ∀ o bs, At m L.sb o bs → L.s + 44 ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs
  /-- The Oracle's allocator: the live allocations have gone up by the block arrays that the call
  made, which are those of the workspace pointers that are no longer null (`Closeable`). -/
  allocs : r.2.2.live + allocated s.parser = c.alloc.live + allocated r.2.1.parser

section
variable {E : Env} {L : Layout} {g : Ghost} {s : OState} {m : Mem}

/-- The relation does not read the parser's input: the other direction of `Handle.idle_parser`. -/
theorem Handle.start (h : Handle L g s m) (buf : ByteArray) (start avail : Nat) (a : Alloc) :
    Handle L g (startCall s buf start avail a) m := by
  unfold Handle at h ⊢
  rcases s with ⟨stage, parser, out, cc⟩
  cases stage with
  | parsing =>
    obtain ⟨x, r⟩ := h.resume
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.input buf start _ a⟩ }
  | output =>
    obtain ⟨x, r⟩ := h.resume
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state
        combined := h.combined
        inv := h.inv
        resume := ⟨x, r.input buf start _ a⟩
        block := h.block }
  | idle =>
    exact
      { base := { h.base with
          blocks := h.base.blocks.like rfl }
        state := h.state }
  | halted status => exact { h with
      blocks := h.blocks.like rfl }

/-- What every stage but `halted` keeps. -/
theorem Handle.base (h : Handle L g s m) (live : ∀ status, s.stage ≠ .halted status) :
    Base L g s.parser m := by
  cases stage : s.stage with
  | parsing => exact (h.parsing stage).base
  | output => exact (h.output stage).base
  | idle => exact (h.idle stage).base
  | halted status => exact absurd stage (live status)

/-- Under the relation the fuel of `stepAt` is enough. -/
theorem Handle.fuel (h : Handle L g s m) (live : ∀ status, s.stage ≠ .halted status)
    (buf : ByteArray) (start avail : Nat) (a : Alloc) :
    passBound (startCall s buf start avail a) < stepFuel buf start avail := by
  cases stage : s.stage with
  | parsing =>
    have : s.parser.bsLive < 32 := (h.parsing stage).inv.bsLive
    exact passBound_start (by omega) buf start avail a
  | output =>
    have : s.parser.bsLive < 32 := (h.output stage).inv.bsLive
    exact passBound_start (by omega) buf start avail a
  | idle =>
    have : (startCall s buf start avail a).stage = .idle := stage
    unfold passBound stepFuel
    rw [this]
    dsimp only
    omega
  | halted status => exact absurd stage (live status)

/-- The relation says that a parser in the header has no block arrays. -/
theorem Handle.fresh (h : Handle L g s m) : Fresh s := fun stage => (h.parsing stage).inv.noArrays

/-- The parameter checks pass (`bzlib.c:812-815`): in three blocks the run is at the loop. -/
theorem checks_run (h : Closeable L s.parser m) (fuel : Nat) :
    (lifted E (fuel + 3) L.sp).run m =
      (Step.run (step E) fuel (.bb15 (.mem L.db (L.d : Int)))).run m := by
  have us : Usable m (.mem L.sb (L.s : Int)) := by
    obtain ⟨o, ho, hl, _⟩ := h.sreg
    exact usable_mem ho hl
  have ud : Usable m (.mem L.db (L.d : Int)) := by
    obtain ⟨o, ho, hl, _⟩ := h.dreg
    exact usable_mem ho hl
  have sal := h.salign
  have dal := h.dalign
  have slot := run_loadPtr' h.sreg (z := (L.s : Int) + 48) (k := L.s + 48) (by push_cast; rfl)
    h.slot (by omega)
  have back := run_loadPtr' h.dreg (z := (L.d : Int)) (k := L.d) rfl h.strm (by omega)
  have gs := run_gep1 h.sreg (z := (L.s : Int)) 48 (by omega) (by omega) (by omega) (by omega)
  have gd := run_gep0 h.dreg (z := (L.d : Int)) (by omega) (by omega)
  have n1 : ((Ptr.mem L.sb (L.s : Int)) == Ptr.null) = false := by simp
  have n2 : ((Ptr.mem L.db (L.d : Int)) == Ptr.null) = false := by simp
  have n3 : ((Ptr.mem L.sb (L.s : Int)) != (Ptr.mem L.sb (L.s : Int))) = false := by simp
  unfold Layout.sp Layout.dp at *
  simp only [lifted, run_step_succ, step, bb, bb3, bb9, run_bind, run_pure, bits_simp,
    run_ptrEq us (usable_null m), run_ptrEq ud (usable_null m), run_ptrNe us us, n1, n2, n3,
    gs, gd, slot, back, Bits.run_branch, Bool.false_eq_true,
    ↓reduceIte]

/-- **One call of `BZ2_bzDecompress`** (`bzlib.c:808-858`) on a memory that meets `CallPre`. -/
theorem call_run (specs : Specs E) (c : Call) (h : CallPre E L g s c m) :
    ∃ k ≤ 32 * (c.inEnd - c.start) + 67, ∃ (rb : Bits 32) (L' : Layout) (g' : Ghost) (m' : Mem),
      (∀ fuel, (lifted E (fuel + k) L.sp).run m = .ok (rb, m')) ∧
      CallPost E L g s c m (stepAt s c.buf c.start c.avail c.room c.alloc) rb L' g' m' := by
  have base := h.handle.base h.live
  have handle : Handle L g (c.begin s) m := h.handle.start _ _ _ _
  have live : ∀ status, (c.begin s).stage ≠ .halted status := h.live
  have enough : passBound (c.begin s) < stepFuel c.buf c.start c.avail :=
    h.handle.fuel h.live _ _ _ _
  obtain ⟨L', g', s', out, m', status, k, after, hk, run, j, s1, a1, p1, n1, passes, ends, count⟩ :=
    passes_run specs c.totalIn c.ob _ L g (c.begin s) m c.nextOut c.oo c.room ByteArray.empty
      (le_refl _) handle live h.caller (room_of_credit h.blocks)
  rw [ByteArray.empty_append] at ends
  have few := passes_bound passes
  obtain ⟨loop_eq, tick_eq⟩ := loop_last passes ends (show j < stepFuel c.buf c.start c.avail by
    omega)
  have step_eq := stepAt_eq h.live c.buf c.start c.avail c.room c.alloc
  have cred := stepAt_credit g.currBlockNo s c.buf c.start c.avail c.room c.alloc
  have tick' : stepTick g.currBlockNo s c.buf c.start c.avail c.room c.alloc = g'.currBlockNo := by
    rw [count, ← tick_eq]
    unfold stepTick
    split
    · rename_i status e
      exact absurd e (h.live status)
    · rfl
  have later := loop_later (stepFuel c.buf c.start c.avail) (c.begin s) c.room ByteArray.empty
    handle.fresh
  obtain ⟨u, took⟩ := loop_took (stepFuel c.buf c.start c.avail) (c.begin s) c.room ByteArray.empty
  rw [loop_eq] at later took
  dsimp only at later took
  have pos0 : (c.begin s).parser.pos = c.start := rfl
  have end0 : (c.begin s).parser.inEnd = c.inEnd := rfl
  have pos1 : c.start ≤ s'.parser.pos := took.pos
  have end1 : s'.parser.inEnd = c.inEnd := took.inEnd
  have inp1 : s'.parser.inp = c.buf := later.inp
  have win := took.window
  rw [pos0, end0, end1] at win
  have start_le : c.start ≤ c.inEnd := h.caller.source.pos_le
  rw [tick'] at cred
  rw [show loop (stepFuel c.buf c.start c.avail) (startCall s c.buf c.start c.avail c.alloc) c.room
    ByteArray.empty = (status, s', out) from loop_eq] at step_eq
  rw [step_eq] at cred ⊢
  refine ⟨k + 3, ?_, Bits.ofBitVec (BitVec.ofInt 32 status.code), L', g', m', fun fuel => ?_, ?_⟩
  · have : stepFuel c.buf c.start c.avail = 2 * (c.inEnd - c.start) + 4 := rfl
    omega
  · rw [← Nat.add_assoc, checks_run base.toCloseable, run]
  · refine
      { status := rfl
        handle := after.handle.idle_parser
        close := { after.handle.closeable with
          blocks := after.handle.closeable.blocks.like rfl }
        verbosity := after.verbosity
        blocks := cred
        moved := ⟨after.moved.layout, after.moved.arrays,
          fun h =>
            have h' := after.moved.shape ⟨h.level, h.one⟩
            ⟨h'.level, h'.one⟩⟩
        consumed := ?_
        input := fun nh => ?_
        output := after.delivered
        frame := after.frame
        made := ⟨after.made.made, after.made.late, after.made.header⟩
        slots := fun o bs ha h0 h1 => ?_
        allocs := later.allocs }
    · show s'.parser.pos - c.start ≤ c.inEnd - c.start
      omega
    · have src := after.source nh
      have e : renewState (idleParser s'.parser) c.buf (c.start + (s'.parser.pos - c.start))
          c.inEnd s'.parser.alloc = s'.parser := by
        rw [show c.start + (s'.parser.pos - c.start) = s'.parser.pos by omega, ← end1, ← inp1]
        rfl
      exact e.symm ▸ src
    · refine Preserves.at_ after.frame.obj ha fun i i1 i2 w => ?_
      have ds := base.ds
      unfold Disj at ds
      rcases w with w | w | w | w | w
      · unfold Bytes at w
        omega
      · unfold Bytes at w
        omega
      · rcases w with ⟨f, w⟩ | ⟨f, w⟩ | ⟨f, w⟩
        · have d := (base.ttArr f).s
          unfold Disj at d
          have w' : L.sb = L.tb ∧ L.t ≤ i ∧ i < L.t + 4 * cap s.parser := w
          omega
        · have d := (base.llArr f).s
          unfold Disj at d
          have w' : L.sb = L.tb ∧ L.t ≤ i ∧ i < L.t + 2 * cap s.parser := w
          omega
        · have d := (base.ll4Arr f).s
          unfold Disj at d
          have w' : L.sb = L.lb ∧ L.l ≤ i ∧ i < L.l + (1 + cap s.parser) / 2 := w
          omega
      · exact base.heapS i w ⟨by omega, by omega⟩
      · have d := h.caller.sink.stream
        unfold Disj at d
        unfold Bytes at w
        omega

end

end Bzip2.Bridge.Fn.BZ2_bzDecompress
