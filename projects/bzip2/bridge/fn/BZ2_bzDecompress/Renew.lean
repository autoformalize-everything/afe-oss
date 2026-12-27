import fn.BZ2_bzDecompress.Suspended

/-!
# The parser's memory under a new window and a new `pos`

Between two calls of `BZ2_decompress` three things change that `Rep` mentions:
* the local `pos` of the last call is dead (`killStack`), and the next call pushes a new one
  (`decompress.c:310`), so the clauses of `Core` that name `pos` (`preg`, `pd`, `ps`, the
  arrays' separation from it, and `Input.work`) are shown again for the new object;
* the caller of `BZ2_bzDecompress` sets a new input and output window (`next_in`, `avail_in`,
  `next_out`, `avail_out`, `bzlib.h:59-65`), and may write any memory that is not the
  decompressor's;
* the Oracle's state takes the new input (`stepAt`, `Decompress.lean:143-146`): `inp`, `pos`,
  `inEnd` and the allocator.

`Held L s` is what stays the decompressor's: the `DState`, the stream's `bzalloc`, `bzfree` and
`opaque` slots (`bzlib.h:71-73`), and the block arrays that exist. `Keeps L s m m'` says that
every byte of it is the same in `m'`; it holds through `killStack` (`Keeps.killStack`), a push
(`Keeps.push`) and a frame that writes none of it (`Keeps.growing`).

`Rep.renew` rebuilds `Rep` for the new layout `renewLayout` (new `pos` at the end of the memory,
new input object and cursor) and the new state `renewState`, from the old `Rep`, `Keeps`, the
regions, and the new window's reader fields. `Between.renew` adds the saved locals and
`s->state`: it is the memory between calls at the label where the last call stopped.
`CallPost.needInput_between` applies it to the `needInput` result of `BZ2_decompress`'s `Spec`,
for a call past the stream header (`4 ≤ idx s.pc`), where the layout and the arrays are the ones
the call started with. `CallPost.needInput_renew` does the same for a call from any label, a
header call whose `needInput` result has allocated the arrays included: `CallPost` says that the
call's new objects are not live stack objects (`Mem.Same` from the memory with `pos` pushed), so
the arrays survive `killStack` (`Reg.killStack_same`), and the layout is the one the call left.

Not covered here: the block case, where the output stage writes `DState` bytes that `Held`
counts as the decompressor's (the output state, `calculatedBlockCRC`). `Between.lean` covers it
(`Handle`).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv InvCommon Rep Core Reader
  Body Saved At Reg Frame GrowingFrame Bytes Disj Between posObj cap idx IntBytes
  AllocatorFields Cursor Input WorkBytes CallPost Symbols TableMem MtfMem enc32_length
  encodePtr_length get_push pcCode bytes_length32 bump)

/-! ## What the decompressor keeps -/

/-- The bytes that belong to the decompressor between two calls: the `DState`, the stream's
`bzalloc`, `bzfree` and `opaque` slots, and the block arrays that exist. -/
def Held (L : Layout) (s : PState) : Nat → Nat → Prop := fun b k =>
  Bytes L.db L.d 64144 b k ∨ Bytes L.sb (L.s + 56) 24 b k ∨
    (s.hasTt = true ∧ Bytes L.tb L.t (4 * cap s) b k) ∨
    (s.hasLl16 = true ∧ Bytes L.tb L.t (2 * cap s) b k) ∨
    (s.hasLl4 = true ∧ Bytes L.lb L.l ((1 + cap s) / 2) b k)

/-- The objects that the decompressor's bytes are in: the stream's, the `DState`'s, and those of the
block arrays that exist. -/
def Object (L : Layout) (s : PState) (b : Nat) : Prop :=
  b = L.sb ∨ b = L.db ∨ ((s.hasTt = true ∨ s.hasLl16 = true) ∧ b = L.tb) ∨
    (s.hasLl4 = true ∧ b = L.lb)

/-- Every byte of `Held L s` in `m` is the same in `m'`. -/
def Keeps (L : Layout) (s : PState) (m m' : Mem) : Prop :=
  ∀ b o bs, Object L s b → At m b o bs →
    (∀ k, o ≤ k → k < o + bs.length → Held L s b k) → At m' b o bs

theorem Keeps.refl (L : Layout) (s : PState) (m : Mem) : Keeps L s m m := fun _ _ _ _ h _ => h

theorem Keeps.trans {L s m₁ m₂ m₃} (h : Keeps L s m₁ m₂) (h' : Keeps L s m₂ m₃) :
    Keeps L s m₁ m₃ := fun b o bs ho ha hk => h' b o bs ho (h b o bs ho ha hk) hk

/-- The death of the stack objects from `n` on changes no byte. -/
theorem Keeps.killStack (L : Layout) (s : PState) (m : Mem) (n : Nat) :
    Keeps L s m (killStack n m) := fun _ _ _ _ h _ => h.killStack n

/-- A new object changes no old byte. -/
theorem Keeps.push (L : Layout) (s : PState) (m : Mem) (obj : Obj) :
    Keeps L s m (m.push obj) := fun _ _ _ _ h _ => h.push obj

/-- A frame (with allocations) that writes none of the decompressor's bytes. -/
theorem Keeps.growing {L s m m' W} (F : GrowingFrame W m m')
    (hW : ∀ b k, W b k → ¬ Held L s b k) : Keeps L s m m' :=
  fun _ _ _ _ ha hk => F.at_ ha fun k k1 k2 hw => hW _ _ hw (hk k k1 k2)

theorem held_d {L : Layout} {s : PState} {k : Nat} (h1 : L.d ≤ k) (h2 : k < L.d + 64144) :
    Held L s L.db k := by
  unfold Held Bytes
  exact Or.inl ⟨rfl, h1, h2⟩

theorem held_alloc {L : Layout} {s : PState} {k : Nat} (h1 : L.s + 56 ≤ k) (h2 : k < L.s + 80) :
    Held L s L.sb k := by
  unfold Held Bytes
  exact Or.inr (Or.inl ⟨rfl, h1, by omega⟩)

theorem held_tt {L : Layout} {s : PState} {k : Nat} (e : s.hasTt = true) (h1 : L.t ≤ k)
    (h2 : k < L.t + 4 * cap s) : Held L s L.tb k := by
  unfold Held Bytes
  exact Or.inr (Or.inr (Or.inl ⟨e, rfl, h1, h2⟩))

theorem held_ll16 {L : Layout} {s : PState} {k : Nat} (e : s.hasLl16 = true) (h1 : L.t ≤ k)
    (h2 : k < L.t + 2 * cap s) : Held L s L.tb k := by
  unfold Held Bytes
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, rfl, h1, h2⟩)))

theorem held_ll4 {L : Layout} {s : PState} {k : Nat} (e : s.hasLl4 = true) (h1 : L.l ≤ k)
    (h2 : k < L.l + (1 + cap s) / 2) : Held L s L.lb k := by
  unfold Held Bytes
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl, h1, h2⟩)))

/-- A `DState` field is kept. -/
theorem Keeps.d {L s m m'} (K : Keeps L s m m') {o : Nat} {bs : List Byte} (ha : At m L.db o bs)
    (h0 : L.d ≤ o) (h1 : o + bs.length ≤ L.d + 64144) : At m' L.db o bs :=
  K _ _ _ (Or.inr (Or.inl rfl)) ha fun _ k1 k2 => held_d (by omega) (by omega)

/-! ## Regions -/

theorem Reg.lt {m : Mem} {b o n : Nat} (h : Reg m b o n) : b < m.size := by
  obtain ⟨obj, hb, _⟩ := h
  rcases Nat.lt_or_ge b m.size with c | c
  · exact c
  · rw [Array.getElem?_eq_none c] at hb
    cases hb

theorem Reg.push {m : Mem} {b o n : Nat} (h : Reg m b o n) (obj : Obj) : Reg (m.push obj) b o n := by
  obtain ⟨x, hb, hl, hw, hs⟩ := h
  exact ⟨x, get_push hb obj, hl, hw, hs⟩

/-- The new `pos` object: six live, writable bytes at the end of the memory. -/
theorem reg_posObj (m : Mem) (addr : Nat) : Reg (m.push (posObj addr)) m.size 0 6 :=
  ⟨posObj addr, by simp, rfl, rfl, by simp [posObj]⟩

/-- A live object that is not one of the stack objects that `killStack n` ends. -/
theorem Reg.killStack {m : Mem} {b o n : Nat} (h : Reg m b o n) (cut : Nat) (old : b < cut) :
    Reg (killStack cut m) b o n := by
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  refine ⟨obj, ?_, hl, hw, hs⟩
  simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  simp [Nat.not_le.mpr old]

/-! ## The new layout and the new state -/

/-- The layout of the next call: its `pos` at object `pb`, its input at byte `io` of `ib`, and the
cursor's start `st` with the raw `next_in` slot `nx`. -/
def renewLayout (L : Layout) (pb ib io st : Nat) (nx : List Byte) : Layout :=
  { L with pb := pb, ib := ib, io := io, inputStart := st, initialNext := nx }

/-- The Oracle's parser state with the input of the next call (`stepAt`,
`Decompress.lean:143-146`). -/
def renewState (s : PState) (inp : ByteArray) (pos inEnd : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) : PState :=
  { s with inp := inp, pos := pos, inEnd := inEnd, alloc := a }

theorem InvCommon.renew {pc s} (h : InvCommon pc s) (inp : ByteArray) (pos inEnd : Nat) (a)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32) :
    InvCommon pc (renewState s inp pos inEnd a) :=
  ⟨h1, h2, h3, h.bsLive, h.inUse16_size,
    h.level, h.noArrays, h.arrays,
    h.origPtrRead, h.origPtr, h.map1, h.map2, h.used, h.nGroups, h.nSelectorsRead, h.nSelectors,
    h.selectorMtf, h.selector, h.coding, h.row,
    fun a b =>
      let y := h.symbols a b
      ⟨y.tables_size, y.tables_ok, y.groupsUsed_pos, y.groupsUsed_le, y.groupPos_lt, y.gSel,
        y.nblockMAX, y.nblock_le, y.tt_lt, y.unzftab_size, y.unzftab_le, y.histogram,
        y.mtf_size, y.mtf_onto, y.mtf_used⟩,
    h.run⟩

/-- `Inv` reads nothing of the input but its bounds. -/
theorem Inv.renew {pc s} (h : Inv pc s) (inp : ByteArray) (pos inEnd : Nat) (a)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32) :
    Inv pc (renewState s inp pos inEnd a) :=
  ⟨InvCommon.renew h.toInvCommon inp pos inEnd a h1 h2 h3, h.first, h.further, h.finish⟩

/-! ## `Core` -/

/-- `Core` for the new `pos`, the new layout and the new state, from the old one. -/
theorem Core.renew {L : Layout} {g : Ghost} {s : PState} {m m' : Mem} (h : Core L g s m)
    (K : Keeps L s m m') (dreg : Reg m' L.db L.d 64144) (sreg : Reg m' L.sb L.s 80)
    (ttReg : s.hasTt = true → Reg m' L.tb L.t (4 * cap s))
    (llReg : s.hasLl16 = true → Reg m' L.tb L.t (2 * cap s))
    (ll4Reg : s.hasLl4 = true → Reg m' L.lb L.l ((1 + cap s) / 2))
    (ib io st : Nat) (nx : List Byte) (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat) (a)
    (addr : Nat) :
    Core (renewLayout L m'.size ib io st nx) { g with totalIn := t } (renewState s inp pos inEnd a)
      (m'.push (posObj addr)) := by
  have hdb := Reg.lt dreg
  have hsb := Reg.lt sreg
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o → o + bs.length ≤ L.d + 64144 →
      At (m'.push (posObj addr)) L.db o bs := fun o bs ha h0 h1 => (K.d ha h0 h1).push _
  have dj : ∀ b o n, b < m'.size → Disj m'.size 0 6 b o n := fun b o n hb => Or.inl (by omega)
  exact
    { dreg := Reg.push dreg _, sreg := Reg.push sreg _, preg := reg_posObj m' addr,
      dalign := h.dalign, salign := h.salign, talign := h.talign, ds := h.ds,
      pd := dj L.db L.d 64144 hdb,
      ps := dj L.sb L.s 80 hsb,
      ttReg := fun e => by
        have r := ttReg e
        exact ⟨Reg.push r _, (h.ttReg e).2.1, (h.ttReg e).2.2.1,
          (Or.inl (Nat.ne_of_lt (Reg.lt r)) : Disj L.tb L.t (4 * cap s) m'.size 0 6)⟩,
      llReg := fun e => by
        have r := llReg e
        exact ⟨Reg.push r _, (h.llReg e).2.1, (h.llReg e).2.2.1,
          (Or.inl (Nat.ne_of_lt (Reg.lt r)) : Disj L.tb L.t (2 * cap s) m'.size 0 6)⟩,
      ll4Reg := fun e => by
        have r := ll4Reg e
        obtain ⟨_, d1, d2, _, d4⟩ := h.ll4Reg e
        exact ⟨Reg.push r _, d1, d2,
          (Or.inl (Nat.ne_of_lt (Reg.lt r)) : Disj L.lb L.l ((1 + cap s) / 2) m'.size 0 6), d4⟩,
      ll4Bits := fun e i hi => by
        have e' : s.hasLl4 = true := e
        have hi' : i < (1 + cap s) / 2 := hi
        obtain ⟨v, hv, hs⟩ := h.ll4Bits e' i hi'
        refine ⟨v, (K _ _ _ (Or.inr (Or.inr (Or.inr ⟨e', rfl⟩))) hv
          fun k k1 k2 => held_ll4 e' (by omega) ?_).push _, hs⟩
        simp only [List.length_singleton] at k2
        omega,
      strm := keep L.d _ h.strm (by omega) (by simp only [encodePtr_length]; omega),
      currBlockNo := keep (L.d + 48) _ h.currBlockNo (by omega)
        (by simp only [enc32_length]; omega),
      verbosity := keep (L.d + 52) _ h.verbosity (by omega) (by simp only [enc32_length]; omega),
      combinedCRC := keep (L.d + 3188) _ h.combinedCRC (by omega)
        (by simp only [enc32_length]; omega),
      small := keep (L.d + 44) _ h.small (by omega) (by simp only [List.length_singleton]; omega),
      tt := keep (L.d + 3152) _ h.tt (by omega) (by simp only [encodePtr_length]; omega),
      ll16 := keep (L.d + 3160) _ h.ll16 (by omega) (by simp only [encodePtr_length]; omega),
      ll4 := keep (L.d + 3168) _ h.ll4 (by omega) (by simp only [encodePtr_length]; omega) }

/-! ## `Body` -/

/-- `Body` reads only bytes of `Held`, and `opaque` (`Usable`) where it allocates. -/
theorem Body.keeps {L g pc x s m m'} (h : Body L g pc x s m)
    (hi : InvCommon pc s) (K : Keeps L s m m') (hu : idx pc ≤ 3 → Usable m' L.context) :
    Body L g pc x s m' := by
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + bs.length ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + bs.length ≤ L.d + 64036 → At m' L.db o bs := fun o bs ha h0 _ h2 =>
    K.d ha h0 (by omega)
  have keep4 : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d ≤ o →
      (o + 4 ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + 4 ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + 4 ≤ L.d + 64036 → At m' L.db o (encode 32 v) := fun o v ha h0 h1 h2 =>
    keep o _ ha h0 (by rw [enc32_length]; exact h1) (by rw [enc32_length]; exact h2)
  have keep1 : ∀ o (b : Byte), At m L.db o [b] → L.d ≤ o →
      (o + 1 ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + 1 ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + 1 ≤ L.d + 64036 → At m' L.db o [b] := fun o b ha h0 h1 h2 =>
    keep o _ ha h0 h1 h2
  have allocator : idx pc ≤ 3 → AllocatorFields L m' := by
    intro a
    have f := h.allocator a
    refine ⟨K _ _ _ (Or.inl rfl) f.alloc fun k k1 k2 => held_alloc (by omega) ?_,
      K _ _ _ (Or.inl rfl) f.context fun k k1 k2 => held_alloc (by omega) ?_, hu a⟩
    · rw [encodePtr_length] at k2; omega
    · rw [encodePtr_length] at k2; omega
  refine
    { allocator, level := fun a => keep4 _ _ (h.level a) (by omega) (by omega) (by omega),
      blockCrc := fun a b => keep4 _ _ (h.blockCrc a b) (by omega) (by omega) (by omega),
      randomised := fun a b => keep1 _ _ (h.randomised a b) (by omega) (by omega) (by omega),
      origPtr := fun a b => keep4 _ _ (h.origPtr a b) (by omega) (by omega) (by omega),
      combinedCrc := fun a => keep4 _ _ (h.combinedCrc a) (by omega) (by omega) (by omega),
      map1 := fun a => ⟨(h.map1 a).1, fun k hk => ?_⟩,
      map2 := fun a => ⟨(h.map2 a).1, (h.map2 a).2.1, fun k hk => ?_, fun k hk => ?_⟩,
      seqToUnseq := fun a b k hk => ?_,
      nInUse := fun a b => ⟨keep4 _ _ (h.nInUse a b).1 (by omega) (by omega) (by omega),
        (h.nInUse a b).2⟩,
      nGroups := h.nGroups, nSelectors := h.nSelectors,
      selectorMtf := fun a => ⟨(h.selectorMtf a).1, (h.selectorMtf a).2.1, fun k hk => ?_⟩,
      selector := fun a b k hk => ?_,
      coding := fun a b => ?_,
      row := fun a b => ⟨(h.row a b).1, (h.row a b).2.1, fun k hk => ?_⟩,
      symbols := fun a b => ?_,
      run := h.run, zvec := h.zvec }
  · have := (hi.map1 a).1
    exact keep1 _ _ ((h.map1 a).2 k hk) (by omega) (by omega) (by omega)
  · exact keep1 _ _ ((h.map2 a).2.2.1 k hk) (by omega) (by omega) (by omega)
  · exact keep1 _ _ ((h.map2 a).2.2.2 k hk) (by omega) (by omega) (by omega)
  · have := (hi.used a b).2.1
    exact keep1 _ _ (h.seqToUnseq a b k hk) (by omega) (by omega) (by omega)
  · have := (hi.selectorMtf a).2.2.1
    exact keep1 _ _ ((h.selectorMtf a).2.2 k hk) (by omega) (by omega) (by omega)
  · have := (hi.selector a b).1
    have := (hi.nSelectors a b).2
    exact keep1 _ _ (h.selector a b k hk) (by omega) (by omega) (by omega)
  · obtain ⟨ht, rows, hr⟩ := h.coding a b
    refine ⟨ht, rows, hr.size, hr.range, hr.table, fun t t1 k k1 => ?_⟩
    have := (hi.coding a b).1
    have := (hi.nGroups (by omega) (by omega)).2
    have := (hi.used (by omega) (by omega)).2.1
    exact keep1 _ _ (hr.bytes t t1 k k1) (by omega) (by omega) (by omega)
  · have := (hi.coding (by omega) b).1
    have := (hi.nGroups (by omega) (by omega)).2
    have := (hi.used (by omega) (by omega)).2.1
    have := (hi.row a b).1
    exact keep1 _ _ ((h.row a b).2.2 k hk) (by omega) (by omega) (by omega)
  · have y := h.symbols a b
    have hg := (hi.nGroups (by omega) (by omega)).2
    have hu := (hi.used (by omega) (by omega)).2.1
    have hsym := hi.symbols a b
    have hlvl := hi.level (by omega)
    have harr := hi.arrays (by omega)
    have hnb : s.tt.size ≤ cap s := by
      unfold cap
      have := hsym.nblock_le
      rw [hsym.nblockMAX] at this
      exact this
    refine
      { eob := y.eob, nblockMAX := y.nblockMAX, nblock := y.nblock, groupNo := y.groupNo,
        groupPos := y.groupPos, gSel := y.gSel, gMinlen := y.gMinlen, gLimit := y.gLimit,
        gBase := y.gBase, gPerm := y.gPerm, zn := y.zn,
        tables := fun t t1 => ?_,
        unzftab := fun k hk => keep4 _ _ (y.unzftab k hk) (by omega) (by omega) (by omega),
        mtf := ?_,
        tt := fun e k hk => ?_,
        ll16 := fun e k hk => ?_ }
    · have tm := y.tables t t1
      exact
        { limit := fun z hz => keep4 _ _ (tm.limit z hz) (by omega) (by omega) (by omega),
          base := fun z hz => keep4 _ _ (tm.base z hz) (by omega) (by omega) (by omega),
          perm := fun k hk => keep4 _ _ (tm.perm k hk) (by omega) (by omega) (by omega),
          minLen := keep4 _ _ tm.minLen (by omega) (by omega) (by omega) }
    · obtain ⟨base, mm⟩ := y.mtf
      have mono : ∀ i j, i ≤ j → j ≤ 15 → base i + 16 * (j - i) ≤ base j := by
        intro i j hij
        induction j, hij using Nat.le_induction with
        | base => intro _; simp
        | succ n hn ih =>
          intro h15
          have := ih (by omega)
          have := mm.apart n (by omega)
          omega
      refine ⟨base,
        { base_at := fun i hi' => keep4 _ _ (mm.base_at i hi') (by omega) (by omega) (by omega),
          pos := mm.pos, apart := mm.apart, le := mm.le,
          entries := fun k hk => ?_ }⟩
      have := mono (k / 16) 15 (by omega) (le_refl _)
      have := mm.le
      exact keep1 _ _ (mm.entries k hk) (by omega) (by omega) (by omega)
    · have htt : s.hasTt = true := by rw [harr.1, e]; rfl
      refine K _ _ _ (Or.inr (Or.inr (Or.inl ⟨Or.inl htt, rfl⟩))) (y.tt e k hk)
        fun j j1 j2 => held_tt htt (by omega) ?_
      rw [enc32_length] at j2
      omega
    · have hll : s.hasLl16 = true := by rw [harr.2.1, e]
      have len : (encode 16 (s.tt[k]!.toBitVec.setWidth 16)).length = 2 := by simp [encode]
      refine K _ _ _ (Or.inr (Or.inr (Or.inl ⟨Or.inr hll, rfl⟩))) (y.ll16 e k hk)
        fun j j1 j2 => held_ll16 hll (by omega) ?_
      rw [len] at j2
      omega

/-- `Body` under the new layout and state: it reads neither `pos` nor the input. -/
theorem Body.renew {L g pc x s m} (h : Body L g pc x s m) (pb ib io st : Nat) (nx : List Byte)
    (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat) (a) :
    Body (renewLayout L pb ib io st nx) { g with totalIn := t } pc x (renewState s inp pos inEnd a) m :=
  ⟨fun c =>
      let f := h.allocator c
      ⟨f.alloc, f.context, f.usable⟩,
    h.level, h.blockCrc, h.randomised, h.origPtr, h.combinedCrc, h.map1, h.map2,
    h.seqToUnseq, h.nInUse, h.nGroups, h.nSelectors, h.selectorMtf, h.selector,
    fun a b =>
      let ⟨ht, rows, r⟩ := h.coding a b
      ⟨ht, rows, r.size, r.range, r.table, r.bytes⟩,
    h.row,
    fun a b =>
      let y := h.symbols a b
      ⟨y.eob, y.nblockMAX, y.nblock, y.groupNo, y.groupPos, y.gSel, y.gMinlen, y.gLimit, y.gBase,
        y.gPerm, y.zn,
        fun t t1 =>
          let tm := y.tables t t1
          ⟨tm.limit, tm.base, tm.perm, tm.minLen⟩,
        y.unzftab,
        let ⟨base, mm⟩ := y.mtf
        ⟨base, mm.base_at, mm.pos, mm.apart, mm.le, mm.entries⟩,
        y.tt, y.ll16⟩,
    h.run, h.zvec⟩

/-! ## The reader of the new window -/

theorem Input.push {L s m} (h : Input L s m) (obj : Obj) : Input L s (m.push obj) := by
  obtain ⟨o, ho, hl, hs⟩ := h.obj
  exact ⟨⟨o, get_push ho obj, hl, hs⟩, fun k k1 k2 => (h.bytes k k1 k2).push obj, h.d, h.s_,
    h.work⟩

theorem Cursor.push {L pos inEnd m} (h : Cursor L pos inEnd m) (obj : Obj) :
    Cursor L pos inEnd (m.push obj) :=
  h.keep fun _ _ ha _ _ => ha.push obj

/-- **`Rep` for the next call**: from `Rep` of the memory `m` the last call left (before its
`pos` died), a memory `m'` that keeps the decompressor's bytes (`Keeps`) and its regions, and the
new window's reader fields (`avail_in`, `total_in`, the `next_in` cursor and the input), `Rep`
holds for the new layout, the new state and any address of the next call's `pos`. `total_in`
is kept in the ghost as `t`, with `t + pos` the count the stream holds. -/
theorem Rep.renew {L : Layout} {g : Ghost} {pc : Bzip2.Oracle.Stream.Decompress.Machine.Pc}
    {x : Locals} {s : PState} {m m' : Mem} (h : Rep L g pc x s m) (hi : InvCommon pc s)
    (K : Keeps L s m m') (dreg : Reg m' L.db L.d 64144) (sreg : Reg m' L.sb L.s 80)
    (ttReg : s.hasTt = true → Reg m' L.tb L.t (4 * cap s))
    (llReg : s.hasLl16 = true → Reg m' L.tb L.t (2 * cap s))
    (ll4Reg : s.hasLl4 = true → Reg m' L.lb L.l ((1 + cap s) / 2))
    (hu : idx pc ≤ 3 → Usable m' L.context)
    (ib io st : Nat) (nx : List Byte) (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat) (a)
    (availIn : At m' L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (totalLo : At m' L.sb (L.s + 12) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 0 32)))
    (totalHi : At m' L.sb (L.s + 16) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 32 32)))
    (cursor : Cursor (renewLayout L m'.size ib io st nx) pos inEnd m')
    (input : pos < inEnd →
      Input (renewLayout L m'.size ib io st nx) (renewState s inp pos inEnd a) m')
    (addr : Nat) :
    Rep (renewLayout L m'.size ib io st nx) { g with totalIn := t } pc x
      (renewState s inp pos inEnd a) (m'.push (posObj addr)) := by
  refine ⟨Core.renew h.core K dreg sreg ttReg llReg ll4Reg ib io st nx t inp pos inEnd a addr,
    ?_, ?_⟩
  · exact
      { buff := (K.d h.reader.buff (by omega) (by simp only [enc32_length]; omega)).push _,
        live := (K.d h.reader.live (by omega) (by simp only [enc32_length]; omega)).push _,
        availIn := availIn.push _, totalLo := totalLo.push _, totalHi := totalHi.push _,
        cursor := Cursor.push cursor _,
        input := fun lt => Input.push (input lt) _ }
  · exact Body.renew (Body.keeps h.body hi (K.trans (Keeps.push L s m' _))
      fun c => Bzip2.Bridge.Fn.BZ2_decompress.usable_push (hu c) _) _ _ _ _ _ t inp pos inEnd a

/-! ## The saved locals and `s->state` -/

theorem Saved.keeps {L x s m m'} (h : Saved L x m) (K : Keeps L s m m') : Saved L x m' where
  i := K.d h.i (by omega) (by simp [bytes_length32])
  j := K.d h.j (by omega) (by simp [bytes_length32])
  t := K.d h.t (by omega) (by simp [bytes_length32])
  alphaSize := K.d h.alphaSize (by omega) (by simp [bytes_length32])
  nGroups := K.d h.nGroups (by omega) (by simp [bytes_length32])
  nSelectors := K.d h.nSelectors (by omega) (by simp [bytes_length32])
  EOB := K.d h.EOB (by omega) (by simp [bytes_length32])
  groupNo := K.d h.groupNo (by omega) (by simp [bytes_length32])
  groupPos := K.d h.groupPos (by omega) (by simp [bytes_length32])
  nextSym := K.d h.nextSym (by omega) (by simp [bytes_length32])
  nblockMAX := K.d h.nblockMAX (by omega) (by simp [bytes_length32])
  nblock := K.d h.nblock (by omega) (by simp [bytes_length32])
  es := K.d h.es (by omega) (by simp [bytes_length32])
  N := K.d h.N (by omega) (by simp [bytes_length32])
  curr := K.d h.curr (by omega) (by simp [bytes_length32])
  zt := K.d h.zt (by omega) (by simp [bytes_length32])
  zn := K.d h.zn (by omega) (by simp [bytes_length32])
  zvec := K.d h.zvec (by omega) (by simp [bytes_length32])
  zj := K.d h.zj (by omega) (by simp [bytes_length32])
  gSel := K.d h.gSel (by omega) (by simp [bytes_length32])
  gMinlen := K.d h.gMinlen (by omega) (by simp [bytes_length32])
  gLimit := K.d h.gLimit (by omega) (by simp)
  gBase := K.d h.gBase (by omega) (by simp)
  gPerm := K.d h.gPerm (by omega) (by simp)

/-- The saved locals do not depend on `pos` or the input. -/
theorem Saved.renew {L x m} (h : Saved L x m) (pb ib io st : Nat) (nx : List Byte) :
    Saved (renewLayout L pb ib io st nx) x m :=
  ⟨h.i, h.j, h.t, h.alphaSize, h.nGroups, h.nSelectors, h.EOB, h.groupNo, h.groupPos, h.nextSym,
    h.nblockMAX, h.nblock, h.es, h.N, h.curr, h.zt, h.zn, h.zvec, h.zj, h.gSel, h.gMinlen,
    h.gLimit, h.gBase, h.gPerm⟩

/-- **The memory between two calls of `BZ2_decompress`, again** (`Between`): from what the last
call left at the label `pc` before its `pos` died (`Rep`, the saved locals, `s->state`), a
memory `m'` that keeps the decompressor's bytes and regions, and the new window's reader fields,
`Between` holds for the new layout (the next `pos` at the end of `m'`) and the Oracle's state with
the new input. -/
theorem Between.renew {L : Layout} {g : Ghost} {pc : Bzip2.Oracle.Stream.Decompress.Machine.Pc}
    {x : Locals} {s : PState} {m m' : Mem} (h : Rep L g pc x s m) (hi : InvCommon pc s)
    (saved : pc ≠ .magic1 → Saved L x m) (state : At m L.db (L.d + 8) (encode 32 (pcCode pc)))
    (K : Keeps L s m m') (dreg : Reg m' L.db L.d 64144) (sreg : Reg m' L.sb L.s 80)
    (ttReg : s.hasTt = true → Reg m' L.tb L.t (4 * cap s))
    (llReg : s.hasLl16 = true → Reg m' L.tb L.t (2 * cap s))
    (ll4Reg : s.hasLl4 = true → Reg m' L.lb L.l ((1 + cap s) / 2))
    (hu : idx pc ≤ 3 → Usable m' L.context)
    (ib io st : Nat) (nx : List Byte) (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat) (a)
    (availIn : At m' L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (totalLo : At m' L.sb (L.s + 12) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 0 32)))
    (totalHi : At m' L.sb (L.s + 16) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 32 32)))
    (cursor : Cursor (renewLayout L m'.size ib io st nx) pos inEnd m')
    (input : pos < inEnd →
      Input (renewLayout L m'.size ib io st nx) (renewState s inp pos inEnd a) m') :
    Between (renewLayout L m'.size ib io st nx) { g with totalIn := t } pc x
      (renewState s inp pos inEnd a) m' where
  pb := rfl
  rep := Rep.renew h hi K dreg sreg ttReg llReg ll4Reg hu ib io st nx t inp pos inEnd a availIn
    totalLo totalHi cursor input
  saved := fun e => Saved.renew (Saved.keeps (saved e) K) _ _ _ _ _
  state := (K.d state (by omega) (by simp only [enc32_length]; omega) :)

/-! ## After `needInput` -/

/-- A region of more than six bytes in the memory with a new `pos` pushed is in an older
object. -/
theorem Reg.old_of_push {m : Mem} {b o n addr : Nat} (h : Reg (m.push (posObj addr)) b o n)
    (big : 6 < n) : b < m.size := by
  have hl := Reg.lt h
  simp only [Array.size_push] at hl
  rcases Nat.lt_or_ge b m.size with c | c
  · exact c
  · exfalso
    have e : b = m.size := by omega
    subst e
    obtain ⟨obj, hb, _, _, hs⟩ := h
    rw [Array.getElem?_push_size] at hb
    cases hb
    simp [posObj] at hs
    omega

/-- Past the header (`4 ≤ idx pc`), the block arrays of `Between` are older than the memory:
none is the new `pos`. -/
theorem Between.arrays_old {L g pc x s m} (h : Between L g pc x s m) (hi : Inv pc s)
    (late : 4 ≤ idx pc) :
    (s.hasTt = true → L.tb < m.size) ∧ (s.hasLl16 = true → L.tb < m.size) ∧
      (s.hasLl4 = true → L.lb < m.size) := by
  have hc := (h.rep 0).core
  have hl := (hi.level late).1
  have hcap : 100000 ≤ cap s := by unfold cap; omega
  refine ⟨fun e => Reg.old_of_push (hc.ttReg e).1 (by omega),
    fun e => Reg.old_of_push (hc.llReg e).1 (by omega),
    fun e => Reg.old_of_push (hc.ll4Reg e).1 (by omega)⟩

/-- **The next call after `needInput`**, for a call past the header (`4 ≤ idx s.pc`, where the
layout and the arrays stay): after the last call's `pos` dies, the caller changes memory outside
the decompressor's bytes (`GrowingFrame W`, `W` apart from `Held`) and installs the new window,
`Between` holds at the label where the input ran out, for the new layout and the Oracle's state
with the new input, and `Inv` holds there. The ghost keeps `verbosity` and the combined CRC, and
`currBlockNo` is as `bump` says. -/
theorem CallPost.needInput_between {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {x0 : Locals} {s s1 : PState}
    {m m' mw : Mem} {r : Bits 32} {W : Nat → Nat → Prop}
    (h : CallPost E L g s m (.needInput, s1) r m') (pre : Between L g s.pc x0 s m)
    (hinv : Inv s.pc s) (late : 4 ≤ idx s.pc)
    (F : GrowingFrame W m' mw) (hW : ∀ b k, W b k → ¬ Held L s1 b k)
    (hu : idx s1.pc ≤ 3 → Usable mw L.context)
    (ib io st : Nat) (nx : List Byte) (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat) (a)
    (h1 : pos ≤ inEnd) (h2 : inEnd ≤ inp.size) (h3 : inEnd - pos < 2 ^ 32)
    (availIn : At mw L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))))
    (totalLo : At mw L.sb (L.s + 12) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 0 32)))
    (totalHi : At mw L.sb (L.s + 16) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 32 32)))
    (cursor : Cursor (renewLayout L mw.size ib io st nx) pos inEnd mw)
    (input : pos < inEnd →
      Input (renewLayout L mw.size ib io st nx) (renewState s1 inp pos inEnd a) mw) :
    ∃ (g' : Ghost) (x : Locals), g'.currBlockNo = g.currBlockNo + bump s.pc s1.pc ∧
      g'.verbosity = g.verbosity ∧ g'.combinedCRC = g.combinedCRC ∧
      Inv s1.pc (renewState s1 inp pos inEnd a) ∧
      Between (renewLayout L mw.size ib io st nx) { g' with totalIn := t } s1.pc x
        (renewState s1 inp pos inEnd a) mw := by
  rcases h with ⟨_, Lo, x, _, m3, hm, _, hlate, _, _, _, _, saved, result, -⟩
  obtain ⟨hLo, hk⟩ := hlate late
  subst Lo
  obtain ⟨g', hcb, hv, _, hcrc, hi, hr, hstate⟩ := result
  subst hm
  obtain ⟨_, ht, hl16, hl4, _⟩ := Bzip2.Bridge.Fn.BZ2_decompress.kept_fields hk
  have old := Between.arrays_old pre hinv late
  have hd : L.db < m.size := Reg.old_of_push (pre.rep 0).core.dreg (by omega)
  have hs : L.sb < m.size := Reg.old_of_push (pre.rep 0).core.sreg (by omega)
  have K : Keeps L s1 m3 mw :=
    (Keeps.killStack L s1 m3 m.size).trans (Keeps.growing F hW)
  refine ⟨g', x, hcb, hv, hcrc, Inv.renew hi inp pos inEnd a h1 h2 h3, ?_⟩
  exact Between.renew hr hi.toInvCommon (fun _ => saved) hstate K
    (F.reg (Reg.killStack hr.core.dreg m.size hd)) (F.reg (Reg.killStack hr.core.sreg m.size hs))
    (fun e => F.reg (Reg.killStack (hr.core.ttReg e).1 m.size (old.1 (ht ▸ e))))
    (fun e => F.reg (Reg.killStack (hr.core.llReg e).1 m.size (old.2.1 (hl16 ▸ e))))
    (fun e => F.reg (Reg.killStack (hr.core.ll4Reg e).1 m.size (old.2.2 (hl4 ▸ e))))
    hu ib io st nx t inp pos inEnd a availIn totalLo totalHi cursor input

/-! ## After `needInput`, from any label -/

/-- A region of more than six bytes survives the death of `pos` (`killStack m.size`) when the
live stack objects are those of `m` with `pos` pushed (`Mem.Same`, which `CallPost` gives): it is
not in `pos`, which has six bytes, and no newer object is a live stack object. -/
theorem Reg.killStack_same {m m3 : Mem} {b o n addr : Nat} (h : Reg m3 b o n)
    (same : Mem.Same (m.push (posObj addr)) m3) (big : 6 < n) :
    Reg (Bzip2.Bridge.killStack m.size m3) b o n := by
  rcases Nat.lt_or_ge b m.size with c | c
  · exact Reg.killStack h m.size c
  obtain ⟨obj, hb, hl, hw, hs⟩ := h
  have e := same.2 b
  refine ⟨obj, ?_, hl, hw, hs⟩
  simp only [Bzip2.Bridge.killStack, Array.getElem?_mapIdx, hb, Option.map_some]
  by_cases hk : obj.kind = .stack
  · exfalso
    simp only [Mem.stackSize, hb, hl, hk, and_self, ite_true] at e
    rcases Nat.lt_or_ge m.size b with c' | c'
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

/-- A state with a block array is past the header, where the level is at least 1: the array has
at least 100000 entries. -/
theorem Inv.cap_of_arrays {pc s} (hi : Inv pc s)
    (e : s.hasTt = true ∨ s.hasLl16 = true ∨ s.hasLl4 = true) : 100000 ≤ cap s := by
  have late : 4 ≤ idx pc := by
    rcases Nat.lt_or_ge (idx pc) 4 with c | c
    · obtain ⟨a1, a2, a3⟩ := hi.noArrays (by omega)
      rcases e with e | e | e
      · rw [a1] at e; cases e
      · rw [a2] at e; cases e
      · rw [a3] at e; cases e
    · exact c
  have := (hi.level late).1
  unfold cap
  omega

/-- **The next call after `needInput`, from any label** (the header calls included, whose
`needInput` result may have allocated the block arrays at `magic4`): `L'` is the layout the
call left (the one it started with past the header, `4 ≤ idx s.pc`; otherwise with the arrays
the call allocated, `Workspaces`). After the last call's `pos` dies, the caller changes memory
outside the decompressor's bytes of `L'` (`GrowingFrame W`, `W` apart from `Held L' s1`) and
installs the new window; then `Between` holds at the label where the input ran out, for the new
layout and the Oracle's state with the new input, and `Inv` holds there. The ghost keeps
`verbosity` and the combined CRC, and `currBlockNo` is as `bump` says. The arrays stay live
through `killStack` by `CallPost`'s `Mem.Same` (`Reg.killStack_same`). -/
theorem CallPost.needInput_renew {E : Bzip2.Bridge.Env}
    {L : Layout} {g : Ghost} {s s1 : PState} {m m' : Mem}
    {r : Bits 32} (h : CallPost E L g s m (.needInput, s1) r m') :
    ∃ L' : Layout, L' = { L with tb := L'.tb, t := L'.t, lb := L'.lb, l := L'.l } ∧
      (4 ≤ idx s.pc → L' = L) ∧
      ∀ (mw : Mem) (W : Nat → Nat → Prop), GrowingFrame W m' mw →
        (∀ b k, W b k → ¬ Held L' s1 b k) →
        (idx s1.pc ≤ 3 → Usable mw L'.context) →
        ∀ (ib io st : Nat) (nx : List Byte) (t : BitVec 64) (inp : ByteArray) (pos inEnd : Nat)
          (a : Bzip2.Oracle.Stream.Alloc),
        pos ≤ inEnd → inEnd ≤ inp.size → inEnd - pos < 2 ^ 32 →
        At mw L'.sb (L'.s + 8) (encode 32 (BitVec.ofNat 32 (inEnd - pos))) →
        At mw L'.sb (L'.s + 12) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 0 32)) →
        At mw L'.sb (L'.s + 16) (encode 32 ((t + BitVec.ofNat 64 pos).extractLsb' 32 32)) →
        Cursor (renewLayout L' mw.size ib io st nx) pos inEnd mw →
        (pos < inEnd →
          Input (renewLayout L' mw.size ib io st nx) (renewState s1 inp pos inEnd a) mw) →
        ∃ (g' : Ghost) (x : Locals), g'.currBlockNo = g.currBlockNo + bump s.pc s1.pc ∧
          g'.verbosity = g.verbosity ∧ g'.combinedCRC = g.combinedCRC ∧
          Inv s1.pc (renewState s1 inp pos inEnd a) ∧
          Between (renewLayout L' mw.size ib io st nx) { g' with totalIn := t } s1.pc x
            (renewState s1 inp pos inEnd a) mw := by
  rcases h with ⟨_, L', x, _, m3, hm, ⟨_, addr, same⟩, hlate, _, hL, _, _, saved, result, -⟩
  refine ⟨L', hL, fun c => (hlate c).1, ?_⟩
  intro mw W F hW hu ib io st nx t inp pos inEnd a h1 h2 h3 availIn totalLo totalHi cursor input
  obtain ⟨g', hcb, hv, _, hcrc, hi, hr, hstate⟩ := result
  subst hm
  have K : Keeps L' s1 m3 mw :=
    (Keeps.killStack L' s1 m3 m.size).trans (Keeps.growing F hW)
  refine ⟨g', x, hcb, hv, hcrc, Inv.renew hi inp pos inEnd a h1 h2 h3, ?_⟩
  exact Between.renew hr hi.toInvCommon (fun _ => saved) hstate K
    (F.reg (Reg.killStack_same hr.core.dreg same (by omega)))
    (F.reg (Reg.killStack_same hr.core.sreg same (by omega)))
    (fun e => F.reg (Reg.killStack_same (hr.core.ttReg e).1 same
      (by have := Inv.cap_of_arrays hi (Or.inl e); omega)))
    (fun e => F.reg (Reg.killStack_same (hr.core.llReg e).1 same
      (by have := Inv.cap_of_arrays hi (Or.inr (Or.inl e)); omega)))
    (fun e => F.reg (Reg.killStack_same (hr.core.ll4Reg e).1 same
      (by have := Inv.cap_of_arrays hi (Or.inr (Or.inr e)); omega)))
    hu ib io st nx t inp pos inEnd a availIn totalLo totalHi cursor input

end Bzip2.Bridge.Fn.BZ2_bzDecompress
