import fn.BZ2_decompress.Run

/-!
# `BZ2_decompress`: one call, against `Parser.run`

`call_run`: the lifted function, from its first block, on the memory between two calls
(`Between`, for the label `s.pc` where the Oracle's state `s` resumes), returns within
`(bits s + 2) * armMax + outMax + 5` blocks, where `bits s` is what the state can still read
(`bsLive` plus 8 per byte of input left). It returns `retCode` of `Parser.run s`, the Oracle's call,
and leaves what `CallPost` says. The pieces: `entry_run` (the entry and the `switch`), `go_run` with
`Parser.run`'s own fuel (`bits s + 2`), and `lifted_run` (the common exit and the death of `pos`).

`CallEnv` is `GoEnv` on the memory between calls: the allocations are given for the memories the
call can leave before `magic4`, with `pos` where `alloca` puts it (`E.stackPlace m 6`).

What `CallPost` gives, by the Oracle's result:
* `needInput`: `Rep` and `Inv` at the label where the input ran out, the locals in `save_*`,
  `s->state` that label's code, and `currBlockNo` as `bump` says;
* `streamEnd`: the same at `ccrc4`, with `s->state = BZ_X_IDLE`;
* `block`: what the output stage reads (`FastExit`, `SmallExit`, from `output_run`), before the
  exit's save (`Frame (SaveW _)`) and the locals in `save_*`, as `FastExit.hyps` and
  `SmallExit.hyps` take them; and, for the call after the block (`bzlib.c:836` sets
  `BZ_X_BLKHDR_1`; the Oracle resumes at `blkhdr1` on the state the block left,
  `Decompress.lean:113-116`), `Rep` and `Inv` at `blkhdr1` of that state (`rep_nextBlock`), with
  `currBlockNo` as `bump` says: the stream's input fields, `bsBuff`, `bsLive`, the level, the
  mode, `currBlockNo`, `verbosity` and the arrays are what the Oracle's state says;
* an error: `Failed`, what `BZ2_bzDecompressEnd` reads, with `Blocks` below. The other fields are
  not related to the Oracle's state after an error: the caller may only clean up.
In the first three cases the ghost's `verbosity`, `totalIn` and `combinedCRC` are the ones the call
started with, so `s->calculatedCombinedCRC`, which only `BZ2_bzDecompress` writes
(`bzlib.c:832-835`), is unchanged (`CallPost.combinedCRC`).
In every case the memory differs from the one before the call only in the function's bytes (the
`DState`, the stream's first 20 bytes, `pos`, the block arrays of the first and the last layout)
and the allocator's, and in the objects the call created; `pos` is dead (`killStack`). None of
the objects the call created is a live stack object (`Mem.Same` from the memory with `pos`
pushed, from the frames' and the allocator's `Mem.Same`), so a block array the call allocated
is still live after `pos` dies.

**The block arrays, in every case**, an error and a failed second allocation
(`decompress.c:213-215`) included: each array that the Oracle's state has is a region of a live,
writable object of the memory the call leaves, that object meets what the allocator says of its
objects (`L.owns`), and `ll16` and `ll4` share no byte (`Blocks`). For arrays there were before the
call this is given that it held then; a call that starts before the level byte has none (`CallPost.blocks`, `blocks_early`).
`Shape`: the arrays are not empty, and `tt` exists only without the other two.

**No other object** (`NewObjects`): after `pos`, the call makes only what the allocator's calls at
the level byte make (`decompress.c:211-220`), and the blocks they return are the arrays that the
Oracle's state has, after an error too. So what `BZ2_bzDecompressEnd` frees is all of them.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Proofs.StreamInvariance.Resume.Read (bits)

/-! ## The new object -/

theorem get_push {m : Mem} {b : Nat} {o : Obj} (hb : m[b]? = some o) (obj : Obj) :
    (m.push obj)[b]? = some o := by
  rw [Array.getElem?_push, ite_eq_right, hb]
  intro c
  rw [c, Array.getElem?_eq_none (le_refl _)] at hb
  cases hb

theorem usable_push {m : Mem} {p : Ptr} (h : Usable m p) (obj : Obj) : Usable (m.push obj) p := by
  cases p with
  | mem b o =>
    obtain ⟨o', hb, hl⟩ := h
    exact ⟨o', get_push hb obj, hl⟩
  | null | fn => trivial
  | noprov | invalid => exact h

theorem preserves_push (W : Nat → Nat → Prop) (m : Mem) (obj : Obj) :
    Preserves W m (m.push obj) := fun b o hb =>
  ⟨o, get_push hb obj, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem PrintGlobals.push {E W m} (h : PrintGlobals E W m) (obj : Obj) :
    PrintGlobals E W (m.push obj) := by
  obtain ⟨b, o, p, ob, hg, ha, hb, hl, hp, hu, hd⟩ := h.stderr
  exact ⟨⟨b, o, p, ob, hg, ha, get_push hb obj, hl, hp.push obj, usable_push hu obj, hd⟩,
    usable_push h.header obj, usable_push h.output obj⟩

theorem RandHead.push {E W m} (h : RandHead E W m) (obj : Obj) : RandHead E W (m.push obj) := by
  obtain ⟨b, o, ob, hg, ha, hb, hl, hat, hd⟩ := h.table
  exact ⟨b, o, ob, hg, ha, get_push hb obj, hl, hat.push obj, hd⟩

theorem saveW_own (L : Layout) (s : PState) : ∀ b k, SaveW L b k → Own L s b k := by
  rintro b k ⟨e, h1, h2⟩
  exact Or.inl ⟨e, by omega, by omega⟩

/-- The death of `pos` leaves an owned region of more than six bytes live: `pos` has six bytes, and
no newer object is a live stack object (`Mem.Same`). -/
theorem OwnedRegion.killStack {owns} {m m3 : Mem} {b o n addr : Nat}
    (h : OwnedRegion owns m3 b o n) (same : Mem.Same (m.push (posObj addr)) m3) (big : 6 < n) :
    OwnedRegion owns (Bzip2.Bridge.killStack m.size m3) b o n := by
  obtain ⟨obj, hb, hl, hw, hs, ho⟩ := h
  refine ⟨obj, ?_, hl, hw, hs, ho⟩
  simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  by_cases hk : m.size ≤ b ∧ obj.kind = .stack
  · exfalso
    have e := same.2 b
    simp only [Mem.stackSize, hb, hl, hk.2, and_self, ite_true] at e
    rcases Nat.lt_or_ge m.size b with c | c
    · rw [Array.getElem?_eq_none (by simp only [Array.size_push]; omega)] at e
      cases e
    · have hbm : b = m.size := by omega
      subst hbm
      simp only [Array.getElem?_push_size, posObj] at e
      split at e
      · simp only [Option.some.injEq, Array.size_replicate] at e
        omega
      · cases e
  · simp [hk]

/-- The arrays outlive `pos`. -/
theorem Blocks.killStack {L s} {m m3 : Mem} {addr : Nat} (h : Blocks L s m3) (shape : Shape s)
    (same : Mem.Same (m.push (posObj addr)) m3) :
    Blocks L s (Bzip2.Bridge.killStack m.size m3) := by
  have big : s.hasTt = true ∨ s.hasLl16 = true ∨ s.hasLl4 = true → 100000 ≤ cap s := fun e => by
    have := shape.level e
    unfold cap
    omega
  refine ⟨fun e => (h.tt e).killStack same ?_, fun e => (h.ll16 e).killStack same ?_,
    fun e => (h.ll4 e).killStack same ?_, h.apart⟩
  · have := big (Or.inl e)
    omega
  · have := big (Or.inr (Or.inl e))
    omega
  · have := big (Or.inr (Or.inr e))
    omega

/-! ## What a call needs -/

/-- What the environment must give a call from the memory `m` between calls: `GoEnv`, with the
allocations at `magic4` given for every memory that differs, in the function's bytes only, from
`m` with `pos` (`decompress.c:310`) at the address `alloca` gives it, `E.stackPlace m 6`. -/
structure CallEnv (E : Env) (L : Layout) (g : Ghost) (s : PState) (m : Mem) : Prop where
  alloc : idx s.pc ≤ 3 → ∀ s' m', Frame (Own L s) (m.push (posObj (E.stackPlace m 6))) m' →
    kept s' = kept s → AllocationCalls E L s' m'
  apart : idx s.pc ≤ 3 → HeapApart L s
  printing : 2 ≤ g.verbosity.toInt → PrintGlobals E (Reach L s) m
  rand : RandHead E (Reach L s) m

theorem CallEnv.goEnv {E L g s m m'} (h : CallEnv E L g s m)
    (F : Frame (SaveW L) (m.push (posObj (E.stackPlace m 6))) m') : GoEnv E s.pc L g s m' where
  alloc hpc s' m'' F' hk := h.alloc hpc s' m'' ((F.mono (saveW_own L s)).trans F') hk
  apart := h.apart
  printing hv := ((h.printing hv).push _).frame (F.mono fun b k c => Or.inl (saveW_own L s b k c))
  rand := (h.rand.push _).frame F fun b k c => Or.inl (saveW_own L s b k c)

/-! ## What a call leaves -/

/-- How a call ended, in the memory `m2` at the common exit and `m3` after it. -/
def Result (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (r : Ret) (s' : PState) (m2 m3 : Mem) :
    Prop :=
  match r with
  | .needInput => ∃ g', g'.currBlockNo = g.currBlockNo + bump pc s'.pc ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      Inv s'.pc s' ∧ Rep L g' s'.pc x s' m3 ∧ At m3 L.db (L.d + 8) (encode 32 (pcCode s'.pc))
  | .streamEnd => ∃ g', g'.currBlockNo = g.currBlockNo ∧
      g'.verbosity = g.verbosity ∧ g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
      Inv .ccrc4 s' ∧ Rep L g' .ccrc4 x s' m3 ∧ At m3 L.db (L.d + 8) (encode 32 (1 : BitVec 32))
  | .block o => ∃ s1, s' = { s1 with tt := #[] } ∧
      Parser.finishBlock.run.run s1 = (.error (.block o), s') ∧
      x.nblock = Bits.ofBitVec (BitVec.ofNat 32 o.nblock) ∧
      (s1.small = false → FastExit L o m2) ∧
      (s1.small = true → SmallExit L (block s1) s1.origPtr
        (smallState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC) m2) ∧
      o = fastState (block s1) s1.origPtr s1.blockRandomised s1.storedBlockCRC ∧
      ∃ g', g'.currBlockNo = g.currBlockNo + bump pc .mtf1 ∧ g'.verbosity = g.verbosity ∧
        g'.totalIn = g.totalIn ∧ g'.combinedCRC = g.combinedCRC ∧
        Inv .blkhdr1 { s' with pc := .blkhdr1 } ∧
        Rep L g' .blkhdr1 x { s' with pc := .blkhdr1 } m3
  | _ => Failed L s' m3

/-- What a call from the state `s`, on the memory `m`, leaves when the Oracle's call gives `p`:
it returns `retCode p.1`, and the memory is `killStack m.size m3` (`pos` dead), where `m3` is the
memory after the common exit's save (`m2` before it). The live stack objects of `m3` are those of
`m` with `pos` pushed (`Mem.Same`): every object the call created after `pos`, a block array
included, is not a stack object, so `killStack` leaves it live. The last line is of every result,
errors included: see "The block arrays" in the module doc. After it, `NewObjects`, from `m` with
`pos` at the address `alloca` gave it (`E.stackPlace m 6`): no other object is made. -/
def CallPost (E : Env) (L : Layout) (g : Ghost) (s : PState) (m : Mem) (p : Ret × PState)
    (r : Bits 32) (m' : Mem) : Prop :=
  r = Bits.ofBitVec (retCode p.1) ∧ ∃ L' x m2 m3, m' = killStack m.size m3 ∧
    (m.size ≤ m3.size ∧ ∃ addr, Mem.Same (m.push (posObj addr)) m3) ∧
    (4 ≤ idx s.pc → L' = L ∧ kept p.2 = kept s) ∧
    (idx s.pc ≤ 3 → Workspaces L L' m p.2) ∧
    L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
    Preserves (fun b k => Reach L s b k ∨ Own L' p.2 b k) m m3 ∧
    Frame (SaveW L') m2 m3 ∧ Saved L' x m3 ∧ Result L' g s.pc x p.1 p.2 m2 m3 ∧
    Shape p.2 ∧ (Blocks L s m → Blocks L' p.2 m') ∧
    NewObjects E s.pc L L' (m.push (posObj (E.stackPlace m 6))) p.2 m3

/-- `Parser.run` is `Parser.go` with `bits s + 2` arms. -/
theorem parser_run_eq (s : PState) : Parser.run s =
    match (Parser.go (bits s + 2) s.pc).run.run s with
    | (.error ret, m) => (ret, m)
    | (.ok _, m) => (.needInput, m) := by
  simp only [Parser.run]
  have e : bits s + 2 = s.bsLive + 8 * (s.inEnd - s.pos) + 2 := rfl
  rw [e]
  rcases (Parser.go (s.bsLive + 8 * (s.inEnd - s.pos) + 2) s.pc).run.run s with ⟨_ | _, _⟩ <;> rfl

/-- The exit label of each way to end. -/
theorem Ends.exit {L g pc e s' l m'} (h : Ends L g pc (.error e) s' l m') :
    ∃ x, l = exitBlock L x (retCode e) := by
  cases e with
  | needInput =>
    obtain ⟨_, x, _, _, _, _, h, _⟩ := h
    exact ⟨x, h⟩
  | streamEnd =>
    obtain ⟨_, x, _, _, _, _, h, _⟩ := h
    exact ⟨x, h⟩
  | block o =>
    obtain ⟨_, x, _, _, h, _⟩ := h
    exact ⟨x, h⟩
  | dataError => obtain ⟨x, h, _⟩ := h; exact ⟨x, h⟩
  | dataErrorMagic => obtain ⟨x, h, _⟩ := h; exact ⟨x, h⟩
  | memError => obtain ⟨x, h, _⟩ := h; exact ⟨x, h⟩

theorem saveW_state {L : Layout} {m m' : Mem} {bs : List Byte} (F : Frame (SaveW L) m m')
    (h : At m L.db (L.d + 8) bs) (hl : bs.length = 4) : At m' L.db (L.d + 8) bs :=
  F.at_ h fun k k1 k2 c => by
    obtain ⟨_, c2, _⟩ := c
    omega

theorem Ends.result {L g pc e s' x m2 m3} (h : Ends L g pc (.error e) s' (exitBlock L x (retCode e)) m2)
    (F : Frame (SaveW L) m2 m3) : Result L g pc x e s' m2 m3 := by
  cases e with
  | needInput =>
    obtain ⟨g', x', h1, h2, h3, h3', h4, h5, h6, h7, -⟩ := h
    have hx : x' = x := by
      have := h4.symm
      simp only [exitBlock, Label.g2.injEq, Label2.bb4782.injEq] at this
      cases x; cases x'; simp_all
    subst hx
    exact ⟨g', h1, h2, h3, h3', h5, h6.save h5 F, saveW_state F h7 (enc32_length _)⟩
  | streamEnd =>
    obtain ⟨g', x', h1, h2, h3, h3', h4, h5, h6, h7, -⟩ := h
    have hx : x' = x := by
      have := h4.symm
      simp only [exitBlock, Label.g2.injEq, Label2.bb4782.injEq] at this
      cases x; cases x'; simp_all
    subst hx
    exact ⟨g', h1, h2, h3, h3', h5, h6.save h5 F, saveW_state F h7 (enc32_length _)⟩
  | block o =>
    obtain ⟨s1, x', h1, h2, h3, h4, h5, h6, h6', g', c1, c2, c3, c3', c4, c5, -⟩ := h
    have hx : x' = x := by
      have := h3.symm
      simp only [exitBlock, Label.g2.injEq, Label2.bb4782.injEq] at this
      cases x; cases x'; simp_all
    subst hx
    exact ⟨s1, h1, h2, h4, h5, h6, h6', g', c1, c2, c3, c3', c4, c5.save c4 F⟩
  | dataError => obtain ⟨_, _, hf⟩ := h; exact hf.save F
  | dataErrorMagic => obtain ⟨_, _, hf⟩ := h; exact hf.save F
  | memError => obtain ⟨_, _, hf⟩ := h; exact hf.save F

/-- **One call of the lifted function** (`decompress.c:106-647`) against `Parser.run`, the
Oracle's call, from the memory between calls: within `(bits s + 2) * armMax + outMax + 5` blocks,
`lifted` returns `retCode` of the Oracle's result and leaves what `CallPost` says. -/
theorem call_run (E : Env) (hc : Callees E) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hstack : StackRoom E m 16) (hinv : Inv s.pc s) (hb : Between L g s.pc x s m)
    (henv : CallEnv E L g s m) (hblk : idx s.pc ≤ 9 → g.currBlockNo ≠ BitVec.intMax 32) :
    ∃ k ≤ (bits s + 2) * armMax + outMax + 5, ∃ r m',
      (∀ fuel, (lifted E (fuel + k) L.dp).run m = .ok (r, m')) ∧
      CallPost E L g s m (Parser.run s) r m' := by
  obtain ⟨k0, hk0, x0, ml, rep, room, hsz0, Fsave, _, run0⟩ :=
    entry_run E L g s.pc x s m hstack hinv hb
  obtain ⟨k1, hk1, l, m2, run1, L', h4, h3, GF, ends, shape, blocks, new⟩ :=
    go_run E hc (bits s + 2) s.pc L g x0 s ml
    room hinv rep (henv.goEnv Fsave) hblk (by omega)
  rcases hg : (Parser.go (bits s + 2) s.pc).run.run s with ⟨r0, s'⟩
  rw [hg] at h4 h3 GF ends shape blocks new
  rcases r0 with e | u
  · have hpr : Parser.run s = (e, s') := by simp only [parser_run_eq, hg]
    rw [hpr]
    have hLe : L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } := by
      by_cases hpc : idx s.pc ≤ 3
      · exact (h3 hpc).1
      · rw [(h4 (by omega)).1]
    have hdb : L'.db = L.db := (congrArg Layout.db hLe).trans rfl
    have hd : L'.d = L.d := (congrArg Layout.d hLe).trans rfl
    have hdp : L'.dp = L.dp := by unfold Layout.dp; rw [hdb, hd]
    obtain ⟨x', rfl⟩ := ends.exit
    have hD : Reg m2 L'.db L'.d 64144 := by
      rw [hdb, hd]
      exact GF.reg rep.core.dreg
    have hal : L'.d % 8 = 0 := by rw [hd]; exact rep.core.dalign
    have h1 : ∀ fuel, (Step.run (step E) (fuel + (k1 + k0)) (.g0 (.bb L'.dp))).run m =
        (Step.run (step E) fuel (exitBlock L' x' (retCode e))).run m2 := fun fuel => by
      rw [hdp, show fuel + (k1 + k0) = fuel + k1 + k0 by omega, run0, run1]
    obtain ⟨m3, F3, saved, hrun⟩ := lifted_run E L' x' (retCode e) m m2 m2 (k1 + k0) 0 _ h1
      (fun _ => rfl) hD hal
    rw [hdp] at hrun
    have hsz : m.size ≤ m3.size := by
      have a := GF.same.1
      have b := F3.size
      have c := Fsave.size
      simp only [Array.size_push] at c
      omega
    have hsame : Mem.Same (m.push (posObj (E.stackPlace m 6))) m3 :=
      Mem.Same.trans Fsave.same (Mem.Same.trans GF.same F3.same)
    refine ⟨2 + 0 + (k1 + k0), by omega, _, _, hrun, rfl, L', x', m2, m3, rfl,
      ⟨hsz, _, hsame⟩, h4,
      fun c => (h3 c).mono (by omega), hLe,
      ?_, F3, saved, ends.result F3, shape, fun b => ?_,
      new.stores Fsave F3⟩
    swap
    · exact ((blocks ((b.preserves (preserves_push (fun _ _ => False) m _)).preserves
        Fsave.obj)).preserves F3.obj).killStack shape hsame
    refine ((preserves_push _ m _).trans (Fsave.mono fun b k c =>
      Or.inl (Or.inl (saveW_own L s b k c))).obj).trans (GF.obj.trans (F3.mono fun b k c => ?_).obj)
    exact Or.inr (saveW_own L' s' b k c)
  · exact ends.elim

/-! ## The combined CRC after a call -/

/-- `killStack` changes only `live`: the bytes `At` reads stay. -/
theorem At.killStack {m b o bs} (h : At m b o bs) (n : Nat) : At (killStack n m) b o bs := by
  obtain ⟨x, hb, hs, he⟩ := h
  refine ⟨if n ≤ b ∧ x.kind = .stack then { x with live := false } else x, ?_, ?_, ?_⟩
  · simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  · split <;> exact hs
  · split <;> exact he

/-- **`BZ2_decompress` keeps `s->calculatedCombinedCRC`** (`DState` byte 3188, which only
`BZ2_bzDecompress` writes, `bzlib.c:832-835`): after a call that ends for want of input, at the
end of the stream or with a block, the memory the call leaves holds the value the ghost had at
its start. -/
theorem CallPost.combinedCRC {E L g s m p r m'} (h : CallPost E L g s m p r m')
    (hr : p.1 = .needInput ∨ p.1 = .streamEnd ∨ ∃ o, p.1 = .block o) :
    At m' L.db (L.d + 3188) (encode 32 g.combinedCRC) := by
  obtain ⟨_, L', x, m2, m3, rfl, -, -, -, hLe, -, -, -, hres, -⟩ := h
  have hdb : L'.db = L.db := (congrArg Layout.db hLe).trans rfl
  have hd : L'.d = L.d := (congrArg Layout.d hLe).trans rfl
  refine At.killStack ?_ m.size
  rw [← hdb, ← hd]
  obtain ⟨r0, s'⟩ := p
  rcases hr with hr | hr | ⟨o, hr⟩ <;> simp only at hr <;> subst hr
  · obtain ⟨g', -, -, -, hcc, -, hrep, -⟩ := hres
    rw [← hcc]
    exact hrep.core.combinedCRC
  · obtain ⟨g', -, -, -, hcc, -, hrep, -⟩ := hres
    rw [← hcc]
    exact hrep.core.combinedCRC
  · obtain ⟨s1, -, -, -, -, -, -, g', -, -, -, hcc, -, hrep⟩ := hres
    rw [← hcc]
    exact hrep.core.combinedCRC

/-! ## The block arrays after a call -/

/-- The three array pointers of the `DState` (`s->tt`, `s->ll16`, `s->ll4`) are those of `L` for
the arrays that `p` has, and null for the others. -/
structure ArrayPointers (L : Layout) (p : PState) (m : Mem) : Prop where
  tt : At m L.db (L.d + 3152) (encodePtr (if p.hasTt then .mem L.tb L.t else .null))
  ll16 : At m L.db (L.d + 3160) (encodePtr (if p.hasLl16 then .mem L.tb L.t else .null))
  ll4 : At m L.db (L.d + 3168) (encodePtr (if p.hasLl4 then .mem L.lb L.l else .null))

theorem Core.arrayPointers {L g s m} (h : Core L g s m) : ArrayPointers L s m :=
  ⟨h.tt, h.ll16, h.ll4⟩

theorem Result.arrayPointers {L g pc x r s' m2 m3} (h : Result L g pc x r s' m2 m3) :
    ArrayPointers L s' m3 := by
  cases r with
  | needInput =>
    obtain ⟨_, _, _, _, _, _, hr, _⟩ := h
    exact hr.core.arrayPointers
  | streamEnd =>
    obtain ⟨_, _, _, _, _, _, hr, _⟩ := h
    exact hr.core.arrayPointers
  | block o =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr⟩ := h
    exact ⟨hr.core.tt, hr.core.ll16, hr.core.ll4⟩
  | dataError => exact ⟨h.tt, h.ll16, h.ll4⟩
  | dataErrorMagic => exact ⟨h.tt, h.ll16, h.ll4⟩
  | memError => exact ⟨h.tt, h.ll16, h.ll4⟩

/-- A call that starts before the level byte (`decompress.c:206`) starts with no array. -/
theorem blocks_early {pc L s m} (h : InvCommon pc s) (early : idx pc ≤ 3) : Blocks L s m :=
  Blocks.none (h.noArrays early)

/-- **The block arrays after a call**, however it ended: the `DState` points to them, and they can
be freed. -/
theorem CallPost.blocks {E L g s m p r m'} (h : CallPost E L g s m p r m') (b : Blocks L s m) :
    ∃ L', L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      (idx s.pc ≤ 3 → Workspaces L L' m p.2) ∧ ArrayPointers L' p.2 m' ∧ Shape p.2 ∧
      Blocks L' p.2 m' := by
  obtain ⟨_, L', x, m2, m3, rfl, -, -, early, hLe, -, -, -, hres, shape, blocks, -⟩ := h
  have a := hres.arrayPointers
  exact ⟨L', hLe, early, ⟨a.tt.killStack _, a.ll16.killStack _, a.ll4.killStack _⟩, shape,
    blocks b⟩

end Bzip2.Bridge.Fn.BZ2_decompress
