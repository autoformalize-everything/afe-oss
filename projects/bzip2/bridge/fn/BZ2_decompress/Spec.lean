import fn.BZ2_decompress.RunCall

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

**The block arrays** (`Blocks`, in `CallPost`), on every return, an error and a failed second
allocation included: each array present is a region of a live, writable object of the memory left,
that object meets what the caller's allocator says of its objects (`L.owns`, which
`Allocates.owned` gives for each allocation), and `ll16` and `ll4` share no byte. For arrays there
were before the call this is given that `Blocks` held before it, which the call that allocated them
gives; before the level byte there are none (`blocks_early`). `BZ2_decompress_blocks` puts the two
together. An allocator with an arena may take `owns := fun _ _ _ _ _ => True`: then
`Allocates.owned` asks nothing (`trivial`), and `Blocks` before a call follows from `Between`
(`Between.blocks`).

**No block is lost** (`NewObjects`, in `CallPost`), on every return: beside `pos`, the call makes
only what the allocator's calls at the level byte make (`decompress.c:211-220`), and the blocks
these return are the arrays that the Oracle's state then has. A call from a later label makes nothing.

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
  ∀ L g x s, Reads E args m L g x s → ∃ rb, r = .int 32 rb ∧ CallPost E L g s m (Parser.run s) rb m'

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
      CallPost E L g s m (Parser.run s) rb m' := by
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
      CallPost E L g s m (Parser.run s) r m' :=
  call_run E hc L g x s m hstack hinv hb henv hblk

/-- For an allocator that says nothing of its objects, the memory between calls has all that
`Blocks` says: `CallPost`'s clause on the arrays then asks nothing of the caller. -/
theorem Between.blocks {L g pc x s m} (h : Between L g pc x s m) (hi : InvCommon pc s)
    (all : ∀ b o k z a, L.owns b o k z a) : Blocks L s m := by
  have core := (h.rep 0).core
  have shape := hi.shape
  have cap_ : s.hasTt = true ∨ s.hasLl16 = true ∨ s.hasLl4 = true → 100000 ≤ cap s := fun e => by
    have := shape.level e
    unfold cap
    omega
  -- a region of more than six bytes is not in `pos`
  have old : ∀ b o n, Reg (m.push (posObj 0)) b o n → 6 < n → Reg m b o n := by
    intro b o n ⟨obj, hb, hl, hw, hs⟩ big
    rw [Array.getElem?_push] at hb
    split at hb
    · cases hb
      simp only [posObj, Array.size_replicate] at hs
      omega
    · exact ⟨obj, hb, hl, hw, hs⟩
  refine ⟨fun e => .of_reg (old _ _ _ (core.ttReg e).1 ?_) all,
    fun e => .of_reg (old _ _ _ (core.llReg e).1 ?_) all,
    fun e => .of_reg (old _ _ _ (core.ll4Reg e).1 ?_) all, fun _ e => (core.ll4Reg e).2.2.2.2⟩
  · have := cap_ (Or.inl e)
    omega
  · have := cap_ (Or.inr (Or.inl e))
    omega
  · have := cap_ (Or.inr (Or.inr e))
    omega

/-- **After every call the block arrays can be freed**: from the memory between calls, on every
return, errors and a failed allocation included, the three array pointers of the `DState` are those
of `L'`, each array present is a region of a live, writable object that meets `L.owns`, and `ll16`
and `ll4` share no byte (`Blocks`). The call may have allocated them (`Workspaces`: they are in new
objects or the allocator's bytes), or they were there before it, with `Blocks`. -/
theorem BZ2_decompress_blocks (E : Env) (hc : Callees E) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hstack : StackRoom E m 16) (hinv : Inv s.pc s)
    (hb : Between L g s.pc x s m) (henv : CallEnv E L g s m)
    (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32)
    (before : 4 ≤ idx s.pc → Blocks L s m) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ m' L',
      (∀ fuel, (lifted E (fuel + k) L.dp).run m =
        .ok (Bits.ofBitVec (retCode (Parser.run s).1), m')) ∧
      L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      (idx s.pc ≤ 3 → Workspaces L L' m (Parser.run s).2) ∧
      ArrayPointers L' (Parser.run s).2 m' ∧ Shape (Parser.run s).2 ∧
      Blocks L' (Parser.run s).2 m' := by
  obtain ⟨k, hk, r, m', run, post⟩ := call_run E hc L g x s m hstack hinv hb henv hblk
  have b : Blocks L s m := by
    rcases Nat.lt_or_ge (idx s.pc) 4 with c | c
    · exact blocks_early hinv.toInvCommon (by omega)
    · exact before c
  obtain ⟨L', h1, h2, h3, h4, h5⟩ := post.blocks b
  exact ⟨k, hk, m', L', post.1 ▸ run, h1, h2, h3, h4, h5⟩

end Bzip2.Bridge.Fn.BZ2_decompress
