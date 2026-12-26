import fn.BZ2_bzDecompress.Call
import fn.BZ2_decompress.OwnedBlocks

/-!
# What a caller may assume of `BZ2_bzDecompress`

`BZ2_bzDecompress (strm)` (`bzlib.c:808-858`) is one call of the streaming decompressor, the
Oracle's `Decompress.stepAt` (`Decompress.step` when the input is a whole buffer). `Spec E call`
says what `E.call "BZ2_bzDecompress"` must do, with 16 bytes of stack room:

* **a parameter error** (`BadParameter`, as `BZ2_bzDecompressEnd` has it): it returns
  `BZ_PARAM_ERROR` (-2) and changes nothing (`bzlib.c:812-815`);
* **a call on a decompressor** (`Reads`): the memory holds the Oracle's state `s` (`Handle`), in
  which no call has ended with an error, and the caller has set the windows of the call `c`
  (`CallPre`, `Call.lean`). It returns, with what `CallPost` says of `stepAt`:
  * the status;
  * the input consumed: `next_in`, `avail_in` and `total_in` moved over it;
  * the bytes reported, in the output buffer: `next_out`, `avail_out` and `total_out` moved over
    them;
  * the Oracle's allocator: the live allocations went up by the block arrays that the call made;
  * the memory for the next call (`Handle`), and in every case, errors included, what
    `BZ2_bzDecompressEnd` reads (`Closeable`; `CallPost.closePre` gives its `ClosePre`);
  * that nothing else changed, the stream's `bzalloc`, `bzfree` and `opaque` among it.

**After an error** (`BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC`, `BZ_MEM_ERROR`, when the Oracle's next
state is `halted`), the two regions, the links between them and the three workspace pointers are
what `Closeable` says, and the output window is as above. The other fields of the `DState`, and
the stream's `next_in`, `avail_in` and `total_in`, need not match the Oracle, and `Spec` says
nothing of them: the caller may only clean up. The combined CRC's `BZ_DATA_ERROR`
(`bzlib.c:847-848`) is not such a case: the stream has ended, the Oracle's next state is `idle`,
and the next call returns `BZ_SEQUENCE_ERROR` (`bzlib.c:818`).

On corrupt data `unRLE_obuf_to_output_FAST` may have written more bytes than it reports. They are
inside the buffer of `avail_out` bytes, which `CallPost.frame` lets change.

`entry_spec`: the lifted `entry` meets `Spec` with `fuelBound` (`2 ^ 38`) blocks of fuel or more,
given the three callees' contracts (`Specs`: each is the callee's own `Spec`).

`SpecPost` holds for every reading of the arguments that meets `Reads`: the run is one run, so two
readings give the same result and leave the same memory.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost At)
open Bzip2.Bridge.Fn.BZ2_bzDecompressEnd (BadParameter ClosePre Allocator AllocatorState
  WorkspaceMatches)

/-- One reading of a call's arguments and memory. -/
def Reads (E : Env) (args : List Val) (m : Mem) (L : Layout) (g : Ghost) (s : OState)
    (c : Call) : Prop :=
  args = [.ptr L.sp] ∧ CallPre E L g s c m

/-- The calls on a decompressor that `Spec` speaks of: those with a reading. -/
def Pre (E : Env) (args : List Val) (m : Mem) : Prop := ∃ L g s c, Reads E args m L g s c

/-- What such a call does, for every reading: `CallPost` of the Oracle's call. -/
def SpecPost (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ L g s c, Reads E args m L g s c → ∃ rb L' g', r = .int 32 rb ∧
    CallPost L g s c m (stepAt s c.buf c.start c.avail c.room c.alloc) rb L' g' m'

/-- What a caller may assume of `E.call "BZ2_bzDecompress"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  (∀ m arg, StackRoom E m 16 → BadParameter m arg →
    (call [.ptr arg]).run m = .ok (.int 32 (BitVec.ofInt 32 (-2)), m)) ∧
  (∀ args m, StackRoom E m 16 → Pre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ SpecPost E args m r m')

/-- Enough fuel for any call: `2 ^ 38`. -/
def fuelBound : Nat := 274877906944

/-- `call_run`'s bound is below `fuelBound`: `avail_in` is below `2 ^ 32`. -/
theorem call_bound {E : Env} {L : Layout} {g : Ghost} {s : OState} {c : Call} {m : Mem}
    (h : CallPre E L g s c m) : 32 * (c.inEnd - c.start) + 67 ≤ fuelBound := by
  have small : c.inEnd - c.start < 2 ^ 32 := h.caller.source.small
  unfold fuelBound
  omega

/-- `entry`, as `Env.call` runs it, with the arguments of a reading and at least `fuelBound` fuel:
`call_run`'s result. -/
theorem entry_run_call (E : Env) (specs : Specs E) {args : List Val} {m : Mem} {L : Layout}
    {g : Ghost} {s : OState} {c : Call} (h : Reads E args m L g s c) (fuel : Nat)
    (hfuel : fuelBound ≤ fuel) :
    ∃ rb L' g' m', (entry E fuel args).run m = .ok (.int 32 rb, m') ∧
      CallPost L g s c m (stepAt s c.buf c.start c.avail c.room c.alloc) rb L' g' m' := by
  obtain ⟨rfl, pre⟩ := h
  obtain ⟨k, hk, rb, L', g', m', run, post⟩ := call_run specs c pre
  have := call_bound pre
  have e := run (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  refine ⟨rb, L', g', m', ?_, post⟩
  simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "BZ2_bzDecompress"`), given the
callees' contracts and at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (specs : Specs E) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  refine ⟨fun m arg room bad => ?_, ?_⟩
  · have e := BZ2_bzDecompress_param_error E room bad (fuel - 4)
    have : 4 ≤ fuel := Nat.le_trans (by decide) hfuel
    rw [show fuel - 4 + 4 = fuel by omega] at e
    simp only [entry, Val.asPtr, pure_bind, run_bind, e, run_pure]
  · rintro args m - ⟨L, g, s, c, h⟩
    obtain ⟨rb, -, -, m', e, -⟩ := entry_run_call E specs h fuel hfuel
    refine ⟨_, _, e, fun L1 g1 s1 c1 h1 => ?_⟩
    obtain ⟨rb', L', g', m'', e', post⟩ := entry_run_call E specs h1 fuel hfuel
    rw [e] at e'
    simp only [Except.ok.injEq, Prod.mk.injEq, Val.int.injEq, true_and] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨rb, L', g', rfl, post⟩

/-- **`BZ2_bzDecompress` refines the Oracle's call** `stepAt`: on a memory that holds the Oracle's
state `s` between two calls, with the caller's windows, the lifted function returns within
`32 * avail_in + 67` of its own blocks, for every fuel above that, with what `CallPost` says of
the Oracle's answer. -/
theorem BZ2_bzDecompress_refines (E : Env) (specs : Specs E) (L : Layout) (g : Ghost) (s : OState)
    (c : Call) (m : Mem) (_hstack : StackRoom E m 16) (h : CallPre E L g s c m) :
    ∃ k ≤ 32 * (c.inEnd - c.start) + 67, ∃ (rb : Bits 32) (L' : Layout) (g' : Ghost) (m' : Mem),
      (∀ fuel, (lifted E (fuel + k) L.sp).run m = .ok (rb, m')) ∧
      CallPost L g s c m (stepAt s c.buf c.start c.avail c.room c.alloc) rb L' g' m' :=
  call_run specs c h

/-- One lifted streaming call retains the live region and allocator metadata of each
workspace already present on entry, including when the call returns an error. -/
theorem BZ2_bzDecompress_preserves_owned (E : Env) (specs : Specs E) (L : Layout) (g : Ghost)
    (s : OState) (c : Call) (m : Mem) (hstack : StackRoom E m 16)
    (h : CallPre E L g s c m)
    (owns : Nat → Nat → Kind → Nat → Option Nat → Prop)
    (htt : s.parser.hasTt = true →
      BZ2_decompress.OwnedRegion owns m L.tb L.t (4 * BZ2_decompress.cap s.parser))
    (hll16 : s.parser.hasLl16 = true →
      BZ2_decompress.OwnedRegion owns m L.tb L.t (2 * BZ2_decompress.cap s.parser))
    (hll4 : s.parser.hasLl4 = true →
      BZ2_decompress.OwnedRegion owns m L.lb L.l ((1 + BZ2_decompress.cap s.parser) / 2)) :
    ∃ k ≤ 32 * (c.inEnd - c.start) + 67, ∃ (rb : Bits 32) (L' : Layout)
      (g' : Ghost) (m' : Mem),
      (∀ fuel, (lifted E (fuel + k) L.sp).run m = .ok (rb, m')) ∧
      (s.parser.hasTt = true →
        BZ2_decompress.OwnedRegion owns m' L.tb L.t (4 * BZ2_decompress.cap s.parser)) ∧
      (s.parser.hasLl16 = true →
        BZ2_decompress.OwnedRegion owns m' L.tb L.t (2 * BZ2_decompress.cap s.parser)) ∧
      (s.parser.hasLl4 = true →
        BZ2_decompress.OwnedRegion owns m' L.lb L.l
          ((1 + BZ2_decompress.cap s.parser) / 2)) := by
  obtain ⟨k, hk, rb, L', g', m', run, post⟩ :=
    BZ2_bzDecompress_refines E specs L g s c m hstack h
  exact ⟨k, hk, rb, L', g', m', run,
    fun e => (htt e).preserves post.frame.obj,
    fun e => (hll16 e).preserves post.frame.obj,
    fun e => (hll4 e).preserves post.frame.obj⟩

/-- **The same for `step`**, the Oracle's call with the whole of `inp` as the `avail_in` bytes at
`next_in`. -/
theorem BZ2_bzDecompress_refines_step (E : Env) (specs : Specs E) (L : Layout) (g : Ghost)
    (s : OState) (inp : ByteArray) (availOut : Nat) (a : Alloc) (totalIn : BitVec 64)
    (nextOut : Ptr) (ob oo : Nat) (m : Mem) (hstack : StackRoom E m 16)
    (h : CallPre E L g s ⟨inp, 0, inp.size, availOut, a, totalIn, nextOut, ob, oo⟩ m) :
    ∃ k ≤ 32 * inp.size + 67, ∃ (rb : Bits 32) (L' : Layout) (g' : Ghost) (m' : Mem),
      (∀ fuel, (lifted E (fuel + k) L.sp).run m = .ok (rb, m')) ∧
      CallPost L g s ⟨inp, 0, inp.size, availOut, a, totalIn, nextOut, ob, oo⟩ m
        (Bzip2.Oracle.Stream.Decompress.step s inp availOut a) rb L' g' m' := by
  obtain ⟨k, hk, rest⟩ := BZ2_bzDecompress_refines E specs L g s _ m hstack h
  refine ⟨k, Nat.le_trans hk ?_, rest⟩
  have : (Call.mk inp 0 inp.size availOut a totalIn nextOut ob oo).inEnd ≤ inp.size :=
    Nat.min_le_right _ _
  dsimp only
  omega

/-! ## What the callers use -/

/-- **`BZ2_bzDecompressEnd` can be called after every call**, errors included: its `ClosePre`,
for a caller's allocator whose frees leave the `DState` and the stream alone (`FreesSpare`). -/
theorem CallPost.closePre {L : Layout} {g : Ghost} {s : OState} {c : Call} {m : Mem}
    {r : Bzip2.Oracle.Stream.Step × OState × Alloc} {rb : Bits 32} {L' : Layout} {g' : Ghost}
    {a : Allocator} {st : AllocatorState} (h : CallPost L g s c m r rb L' g' st.memory)
    (spare : FreesSpare L' r.2.1.parser a st) :
    ClosePre (endLayout L' r.2.1.parser) a st ∧
      WorkspaceMatches (endLayout L' r.2.1.parser) r.2.1 :=
  ⟨h.close.closePre spare, endLayout_matches L' r.2.1⟩

/-- **The next call**: the relation that a call leaves is about no input window, so the caller may
take the layout with the window of its next call (`next_in` at `inp[start]` is byte
`io + start` of object `ib`; `st` and `nx` are where the window starts and the bytes of the
`next_in` slot, `Cursor`). `Handle.frame` (`BetweenState.lean`) carries the relation over the
caller's own writes. -/
theorem Handle.window {L : Layout} {g : Ghost} {s : OState} {m : Mem} (h : Handle L g s m)
    (pb ib io st : Nat) (nx : List Byte) : Handle (renewLayout L pb ib io st nx) g s m := by
  unfold Handle at h ⊢
  rcases s with ⟨stage, parser, out, cc⟩
  have base : ∀ {p : BZ2_decompress.PState}, Base L g p m →
      Base (renewLayout L pb ib io st nx) g p m := fun b =>
    { dreg := b.dreg, sreg := b.sreg, dalign := b.dalign, salign := b.salign, ds := b.ds,
      strm := b.strm, slot := b.slot, tt := b.tt, ll16 := b.ll16, ll4 := b.ll4,
      talign := b.talign, verbosity := b.verbosity, small := b.small, totalIn := b.totalIn,
      totalOut := b.totalOut,
      ttArr := fun e => ⟨(b.ttArr e).reg, (b.ttArr e).d, (b.ttArr e).s⟩,
      llArr := fun e => ⟨(b.llArr e).reg, (b.llArr e).d, (b.llArr e).s⟩,
      ll4Arr := fun e => ⟨(b.ll4Arr e).reg, (b.ll4Arr e).d, (b.ll4Arr e).s⟩,
      llApart := b.llApart, heapD := b.heapD, heapS := b.heapS, context := b.context }
  have resume : ∀ {pc : Machine.Pc} {p : BZ2_decompress.PState} {x : BZ2_decompress.Locals},
      Resume L g pc p x m → Resume (renewLayout L pb ib io st nx) g pc p x m := fun r =>
    ⟨r.currBlockNo, r.combinedCRC, r.buff, r.live, r.ll4Bits,
      Body.renew r.body pb ib io st nx g.totalIn _ _ _ _, fun c => { r.saved c with }⟩
  cases stage with
  | parsing =>
    obtain ⟨x, r⟩ := h.resume
    exact ⟨base h.base, h.state, h.combined, h.inv, x, resume r⟩
  | output =>
    obtain ⟨x, r⟩ := h.resume
    obtain ⟨mo, tab, walk⟩ := h.block
    refine ⟨base h.base, h.state, h.combined, h.inv, ⟨x, resume r⟩, mo, ?_,
      { walk with first := { walk.first with } }⟩
    unfold Tables at tab ⊢
    by_cases small : parser.small = true
    · rw [ite_eq_left small] at tab ⊢
      obtain ⟨blk, p, rel, h1, h2, h3, llt, rest⟩ := tab
      exact ⟨blk, p, rel, h1, h2, h3, { llt with }, rest⟩
    · rw [ite_eq_right small] at tab ⊢
      exact tab
  | idle => exact ⟨base h.base, h.state⟩
  | halted status => exact { h with }

/-- `CallPre.blocks` for the first call after `BZ2_bzDecompressInit`, which sets
`s->currBlockNo` to 0 (`bzlib.c:524`), with any `avail_in`. -/
theorem blocks_first (small : Bool) (c : Call) (avail : c.avail < 2 ^ 32) :
    credit 0 (Bzip2.Bridge.Fn.BZ2_bzDecompressInit.initialState small) +
      8 * (c.inEnd - c.start) ≤ 80 * (BitVec.intMax 32).toNat := by
  have e : credit 0 (Bzip2.Bridge.Fn.BZ2_bzDecompressInit.initialState small) = 32 := rfl
  have i : (BitVec.intMax 32).toNat = 2147483647 := by decide
  have : c.inEnd ≤ c.start + c.avail := Nat.min_le_left _ _
  rw [e, i]
  omega

end Bzip2.Bridge.Fn.BZ2_bzDecompress
