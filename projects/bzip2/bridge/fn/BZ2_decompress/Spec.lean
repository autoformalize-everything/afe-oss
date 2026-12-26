import fn.BZ2_decompress.RunCall
import fn.BZ2_decompress.OwnedBlocks

/-!
# What a caller may assume of `BZ2_decompress`

`BZ2_decompress (s)` (`decompress.c:106-647`) is called by `BZ2_bzDecompress` (`bzlib.c:842`)
with its `DState` pointer, for a first call (state `BZ_X_MAGIC_1`, after `BZ2_bzDecompressInit`),
for every call after one that returned `BZ_OK` for want of input, and for the call after a block
(`bzlib.c:836` sets `BZ_X_BLKHDR_1` once the block is written out; the Oracle resumes
`Parser.run` at `blkhdr1` on the state the block left, `Decompress.lean:113-116`). For the last,
`Result`'s block case gives `Rep` and `Inv` at `blkhdr1` of that state, beside what the output
stage reads (`FastExit`, `SmallExit`). `Spec E call` says what
`E.call "BZ2_decompress"` must do: called with `callArgs L` on a memory that meets `Reads` for
some layout `L`, ghost `g`, saved locals `x` and Oracle state `s` (the memory between calls,
`Between`, at the label `s.pc` where `s` resumes; `Inv` there; `CallEnv`, the environment; and
`currBlockNo` below the maximum if the call can still pass `decompress.c:237`), with 16 bytes of
stack room, it returns, with what `CallPost` says of `Parser.run s`, the Oracle's call: the return
code, and the memory as `Result` gives it for each way the call ends (see `RunCall.lean`). When
the call ends for want of input, at the end of the stream or with a block, the ghost it returns
has the `verbosity`, `totalIn` and `combinedCRC` it started with: `s->calculatedCombinedCRC`
(`DState` byte 3188), which belongs to `BZ2_bzDecompress` (`bzlib.c:832-835`, `847`), is what it
was (`CallPost.combinedCRC`).

After an error (`BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC`, `BZ_MEM_ERROR`), `Result` is `Failed`: the
`DState` and stream regions, the back pointer, the three workspace pointers (null or the array of
the last layout) and a label's code in `s->state` (never `BZ_X_OUTPUT`), which is what
`BZ2_bzDecompressEnd` and `BZ2_bzDecompress` read (`bzlib.c:851`, `bzlib.c:862-877`); with the
frame (`Preserves`), which says that nothing else changed. It does not relate the other fields to
the Oracle's state: after an error the caller may only clean up, not decompress further.

`entry_spec`: the lifted `entry` meets `Spec` with `fuelBound` (`2 ^ 64`) blocks of fuel or more,
given the callees' contracts (`Callees`). `fuelBound` is above `call_run`'s bound for every state
that meets `Inv` (`call_bound`).

`SpecPost` holds for every reading of the arguments that meets `Reads`: the run is one run, so two
readings give the same result and leave the same memory.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)

/-- The arguments of a call: the `DState` pointer. -/
def callArgs (L : Layout) : List Val := [.ptr L.dp]

/-- One reading of a call's arguments and memory. -/
def Reads (E : Env) (args : List Val) (m : Mem) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) : Prop :=
  args = callArgs L ∧ Inv s.pc s ∧ Between L g s.pc x s m ∧ CallEnv E L g s m ∧
    (idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)

/-- The calls `Spec` speaks of: those with a reading. -/
def Pre (E : Env) (args : List Val) (m : Mem) : Prop :=
  ∃ L g x s, Reads E args m L g x s

/-- What such a call does, for every reading: `CallPost` of the Oracle's call. -/
def SpecPost (E : Env) (args : List Val) (m : Mem) (r : Val) (m' : Mem) : Prop :=
  ∀ L g x s, Reads E args m L g x s → ∃ rb, r = .int 32 rb ∧ CallPost L g s m (Parser.run s) rb m'

/-- What a caller may assume of `E.call "BZ2_decompress"`. -/
def Spec (E : Env) (call : List Val → M Val) : Prop :=
  ∀ args m, StackRoom E m 16 → Pre E args m →
    ∃ r m', (call args).run m = .ok (r, m') ∧ SpecPost E args m r m'

/-- Enough fuel for any call: `2 ^ 64`. -/
def fuelBound : Nat := 18446744073709551616

/-- `call_run`'s bound is below `fuelBound`: under `Inv`, fewer than 32 bits are live and fewer
than `2 ^ 32` bytes are left. -/
theorem call_bound {s : PState} (hinv : Inv s.pc s) :
    (bits s + 2) * armMax + outMax + 5 ≤ fuelBound := by
  have h1 : bits s + 2 ≤ 68719476736 := by
    unfold bits
    have := hinv.bsLive
    have := hinv.avail
    omega
  have h2 := Nat.mul_le_mul_right armMax h1
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h2 _) _) (by decide)

/-- `entry`, as `Env.call` runs it, with the arguments of a reading and at least `fuelBound` fuel:
`call_run`'s result. -/
theorem entry_run_call (E : Env) (hc : Callees E) {args : List Val} {m : Mem} {L : Layout}
    {g : Ghost} {x : Locals} {s : PState} (h : Reads E args m L g x s) (hroom : StackRoom E m 16)
    (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    ∃ rb m', (entry E fuel args).run m = .ok (.int 32 rb, m') ∧
      CallPost L g s m (Parser.run s) rb m' := by
  obtain ⟨rfl, hinv, hb, henv, hblk⟩ := h
  obtain ⟨k, hk, rb, m', hrun, post⟩ := call_run E hc L g x s m hroom hinv hb henv hblk
  have hb' := call_bound hinv
  have e := hrun (fuel - k)
  rw [show fuel - k + k = fuel by omega] at e
  refine ⟨rb, m', ?_, post⟩
  simp only [entry, callArgs, Val.asPtr, pure_bind, run_bind, e, run_pure]

/-- **`entry` meets `Spec`** (what a caller may assume of `E.call "BZ2_decompress"`), given the
callees' contracts and at least `fuelBound` fuel. -/
theorem entry_spec (E : Env) (hc : Callees E) (fuel : Nat) (hfuel : fuelBound ≤ fuel) :
    Spec E (entry E fuel) := by
  rintro args m hroom ⟨L, g, x, s, h⟩
  obtain ⟨rb, m', e, -⟩ := entry_run_call E hc h hroom fuel hfuel
  refine ⟨_, _, e, fun L' g' x' s' h' => ?_⟩
  obtain ⟨rb', m'', e', post⟩ := entry_run_call E hc h' hroom fuel hfuel
  rw [e] at e'
  simp only [Except.ok.injEq, Prod.mk.injEq, Val.int.injEq, true_and] at e'
  obtain ⟨rfl, rfl⟩ := e'
  exact ⟨rb, rfl, post⟩

/-- **`BZ2_decompress` refines the Oracle's call** (`Parser.run`): the top theorem, as
`call_run`, from the memory between calls, for `entry` with at least `fuelBound` fuel. -/
theorem BZ2_decompress_refines (E : Env) (hc : Callees E) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hstack : StackRoom E m 16) (hinv : Inv s.pc s)
    (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m',
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      CallPost L g s m (Parser.run s) r m' :=
  call_run E hc L g x s m hstack hinv hb henv hblk

/-- Arrays present before the lifted parser call retain a live writable region and
their allocator's object metadata on every return, including errors. -/
theorem BZ2_decompress_preserves_owned (E : Env) (hc : Callees E) (L : Layout) (g : Ghost)
    (x : Locals) (s : PState) (m : Mem) (hstack : StackRoom E m 16)
    (hinv : Inv s.pc s) (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    (owns : Nat → Nat → Kind → Nat → Option Nat → Prop)
    (htt : s.hasTt = true → OwnedRegion owns m L.tb L.t (4 * cap s))
    (hll16 : s.hasLl16 = true → OwnedRegion owns m L.tb L.t (2 * cap s))
    (hll4 : s.hasLl4 = true → OwnedRegion owns m L.lb L.l ((1 + cap s) / 2)) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m',
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      (s.hasTt = true → OwnedRegion owns m' L.tb L.t (4 * cap s)) ∧
      (s.hasLl16 = true → OwnedRegion owns m' L.tb L.t (2 * cap s)) ∧
      (s.hasLl4 = true → OwnedRegion owns m' L.lb L.l ((1 + cap s) / 2)) := by
  obtain ⟨k, hk, r, m', run, post⟩ :=
    BZ2_decompress_refines E hc L g x s m hstack hinv hb henv hblk
  exact ⟨k, hk, r, m', run, fun e => post.owned_old (htt e),
    fun e => post.owned_old (hll16 e), fun e => post.owned_old (hll4 e)⟩

/-- With an empty allocator arena, a workspace present after an early lifted
parser call has a fresh object index, including on an error return. -/
theorem BZ2_decompress_fresh_workspaces (E : Env) (hc : Callees E) (L : Layout)
    (g : Ghost) (x : Locals) (s : PState) (m : Mem)
    (hstack : StackRoom E m 16) (hinv : Inv s.pc s)
    (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    (early : idx s.pc ≤ 3) (empty : ∀ b k, ¬ L.heap b k)
    (positive : 0 < cap (Parser.run s).2) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m', ∃ L' : Layout,
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      ((Parser.run s).2.hasTt = true → m.size ≤ L'.tb) ∧
      ((Parser.run s).2.hasLl16 = true → m.size ≤ L'.tb) ∧
      ((Parser.run s).2.hasLl4 = true → m.size ≤ L'.lb) := by
  obtain ⟨k, hk, r, m', run, post⟩ :=
    BZ2_decompress_refines E hc L g x s m hstack hinv hb henv hblk
  obtain ⟨L', tt, ll16, ll4⟩ := post.fresh_workspaces early empty positive
  exact ⟨k, hk, r, m', L', run, tt, ll16, ll4⟩

/-- An early lifted parser call with a non-arena allocator leaves each present
workspace in an object distinct from the pre-existing state and stream objects,
including when an allocation fails or parsing returns an error. -/
theorem BZ2_decompress_fresh_workspaces_apart_state (E : Env) (hc : Callees E) (L : Layout)
    (g : Ghost) (x : Locals) (s : PState) (m : Mem)
    (hstack : StackRoom E m 16) (hinv : Inv s.pc s)
    (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    (early : idx s.pc ≤ 3) (empty : ∀ b k, ¬ L.heap b k)
    (positive : 0 < cap (Parser.run s).2) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m',
      ∃ (L' : Layout) (x' : Locals) (m2 m3 : Mem),
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      m' = killStack m.size m3 ∧ Workspaces L L' m (Parser.run s).2 ∧
      Result L' g s.pc x' (Parser.run s).1 (Parser.run s).2 m2 m3 ∧
      ((Parser.run s).2.hasTt = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      ((Parser.run s).2.hasLl16 = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      ((Parser.run s).2.hasLl4 = true → L'.lb ≠ L.db ∧ L'.lb ≠ L.sb) := by
  obtain ⟨k, hk, r, m', run, post⟩ :=
    BZ2_decompress_refines E hc L g x s m hstack hinv hb henv hblk
  obtain ⟨L', x', m2, m3, hm', work, result, tt, ll16, ll4⟩ :=
    post.fresh_workspaces_apart_state
    early empty positive hb.state.lt hb.stream_old
  exact ⟨k, hk, r, m', L', x', m2, m3, run, hm', work, result, tt, ll16, ll4⟩

/-- On a normal return from an early parser call, the returned parser invariant
supplies positive capacity whenever an array is present. Thus no separate capacity
assumption is needed to prove that its object is fresh. -/
theorem BZ2_decompress_fresh_workspaces_normal (E : Env) (hc : Callees E) (L : Layout)
    (g : Ghost) (x : Locals) (s : PState) (m : Mem)
    (hstack : StackRoom E m 16) (hinv : Inv s.pc s)
    (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    (early : idx s.pc ≤ 3) (empty : ∀ b k, ¬ L.heap b k)
    (normal : (Parser.run s).1 = .needInput ∨ (Parser.run s).1 = .streamEnd ∨
      ∃ o, (Parser.run s).1 = .block o) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m',
      ∃ (L' : Layout) (x' : Locals) (m2 m3 : Mem),
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      m' = killStack m.size m3 ∧ Workspaces L L' m (Parser.run s).2 ∧
      Result L' g s.pc x' (Parser.run s).1 (Parser.run s).2 m2 m3 ∧
      ((Parser.run s).2.hasTt = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      ((Parser.run s).2.hasLl16 = true → L'.tb ≠ L.db ∧ L'.tb ≠ L.sb) ∧
      ((Parser.run s).2.hasLl4 = true → L'.lb ≠ L.db ∧ L'.lb ≠ L.sb) := by
  obtain ⟨k, hk, r, m', run, post⟩ :=
    BZ2_decompress_refines E hc L g x s m hstack hinv hb henv hblk
  obtain ⟨_, L', x', m2, m3, hm', _, _, hw, _, _, _, _, result⟩ := post
  have work := hw early
  refine ⟨k, hk, r, m', L', x', m2, m3, run, hm', work, result, ?_, ?_, ?_⟩
  · intro has
    have positive := result.positive_capacity_of_present normal (Or.inl has)
    have fresh := (work.2.1 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by have := hb.state.lt; omega, by have := hb.stream_old; omega⟩
  · intro has
    have positive := result.positive_capacity_of_present normal (Or.inr (Or.inl has))
    have fresh := (work.2.2.1 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by have := hb.state.lt; omega, by have := hb.stream_old; omega⟩
  · intro has
    have positive := result.positive_capacity_of_present normal (Or.inr (Or.inr has))
    have fresh := (work.2.2.2 has).fresh_of_empty_heap (by omega) empty
    exact ⟨by have := hb.state.lt; omega, by have := hb.stream_old; omega⟩

end Bzip2.Bridge.Fn.BZ2_decompress
