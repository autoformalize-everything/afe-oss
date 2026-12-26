import fn.BZ2_decompress.Output

/-!
# `BZ2_decompress`, part `output`: the parse state the next block starts from

After a call that ends in a block, `BZ2_bzDecompress` writes the block out and calls
`BZ2_decompress` again with `s->state = BZ_X_BLKHDR_1` (`bzlib.c:836`). The Oracle does the same:
`Decompress.loop` resumes `Parser.run` on the parser state the block left, at `blkhdr1`
(`oracle/Bzip2/Oracle/Stream/Decompress.lean:113-116`).

`output_run` writes only `OutW`: the output stage's fields of the `DState` and the block's part of
its mode's array. Everything that `Rep` reads at `blkhdr1` lies outside: the regions, the
separations, `strm`, `currBlockNo`, `verbosity`, `smallDecompress`, the array pointers (`Core`),
`bsBuff`, `bsLive`, the stream's input fields and the unread input (`Reader`), and
`blockSize100k` (`Body` at `blkhdr1`). The packed array `ll4` of small mode is written by the
output stage only in its first `(nblock + 1) / 2` bytes, which `SmallExit` gives as integer bytes.

* `inv_nextBlock`: `Inv` at `blkhdr1` of the Oracle's state for the next block.
* `rep_nextBlock`: `Rep` at `blkhdr1` of that state, for any locals, after `output_run`'s frame.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine

/-- `Inv` at `blkhdr1` of the state the Oracle resumes at after a block: `finishBlock` empties
`tt`, and the loop sets `pc` (`Decompress.lean:113-116`). -/
theorem inv_nextBlock {s : PState} (hi : InvCommon .mtf1 s) :
    Inv .blkhdr1 { { s with tt := #[] } with pc := .blkhdr1 } where
  pos_le := hi.pos_le
  inEnd_le := hi.inEnd_le
  avail := hi.avail
  bsLive := hi.bsLive
  inUse16_size := hi.inUse16_size
  level _ := hi.level (by decide)
  noArrays h := absurd h (by decide)
  arrays _ := hi.arrays (by decide)
  origPtrRead h := absurd h (by decide)
  origPtr h := absurd h (by decide)
  map1 h := absurd h (by decide)
  map2 h := absurd h (by decide)
  used h := absurd h (by decide)
  nGroups h := absurd h (by decide)
  nSelectorsRead h := absurd h (by decide)
  nSelectors h := absurd h (by decide)
  selectorMtf h := absurd h (by decide)
  selector h := absurd h (by decide)
  coding h := absurd h (by decide)
  row h := absurd h (by decide)
  symbols h := absurd h (by decide)
  run h := absurd h (by decide)
  first h := absurd h (by decide)
  further h := absurd h (by decide)
  finish h := by cases h

/-- A byte of `OutW` inside the `DState` is one of the output stage's fields. -/
theorem OutW.dstate {L : Layout} {g : Ghost} {s : PState} {m : Mem} (c : Core L g s m)
    (hsz : s.tt.size ≤ cap s) {b k : Nat} (w : OutW L s b k) (e : b = L.db) (lo : L.d ≤ k)
    (hi : k < L.d + 64144) :
    L.d + 8 ≤ k ∧ k < L.d + 13 ∨ L.d + 16 ≤ k ∧ k < L.d + 20 ∨
      L.d + 24 ≤ k ∧ k < L.d + 32 ∨ L.d + 60 ≤ k ∧ k < L.d + 68 ∨
      L.d + 1092 ≤ k ∧ k < L.d + 3152 ∨ L.d + 3184 ≤ k ∧ k < L.d + 3188 := by
  rcases w with ⟨_, d⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩
  · exact d
  · have := (c.ttReg has).2.1
    unfold Disj at this
    omega
  · have := (c.llReg has).2.1
    unfold Disj at this
    omega
  · have := (c.ll4Reg has).2.1
    unfold Disj at this
    omega

/-- No byte of `OutW` is in the stream. -/
theorem OutW.stream {L : Layout} {g : Ghost} {s : PState} {m : Mem} (c : Core L g s m)
    (hsz : s.tt.size ≤ cap s) {b k : Nat} (w : OutW L s b k) (e : b = L.sb) (lo : L.s ≤ k)
    (hi : k < L.s + 80) : False := by
  have ds := c.ds
  unfold Disj at ds
  rcases w with ⟨e', d⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩
  · omega
  · have := (c.ttReg has).2.2.1
    unfold Disj at this
    omega
  · have := (c.llReg has).2.2.1
    unfold Disj at this
    omega
  · have := (c.ll4Reg has).2.2.1
    unfold Disj at this
    omega

/-- **The parse state after a block.** `Rep` at `mtf1`, before `output_run`, gives `Rep` at
`blkhdr1` of the state the Oracle resumes at, for any locals (`Rep` reads none there), on the
memory after `output_run`'s frame, given that the bytes of `ll4` that the output stage wrote are
integer bytes (`SmallExit`'s `links`). -/
theorem rep_nextBlock {L : Layout} {g : Ghost} {x : Locals} {s : PState} {m m' : Mem}
    (y : Locals) (h : Rep L g .mtf1 x s m) (hi : InvCommon .mtf1 s) (F : Frame (OutW L s) m m')
    (hll4 : s.hasLl4 = true → IntBytes m' L.lb L.l ((s.tt.size + 1) / 2)) :
    Rep L g .blkhdr1 y { { s with tt := #[] } with pc := .blkhdr1 } m' := by
  have c := h.core
  have rd := h.reader
  have sym := hi.symbols (by decide) (by decide)
  have hsz : s.tt.size ≤ cap s := by
    have := sym.nblock_le
    rw [sym.nblockMAX] at this
    exact this
  have keepD : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 8 ∨ L.d + 32 ≤ o ∧ o + bs.length ≤ L.d + 60 ∨
        L.d + 3152 ≤ o ∧ o + bs.length ≤ L.d + 3184) → At m' L.db o bs := by
    intro o bs ha h0 h1
    refine F.at_ ha fun k k1 k2 w => ?_
    have := OutW.dstate c hsz w rfl (by omega) (by omega)
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
      At m' L.sb o bs :=
    fun o bs ha h1 h2 => F.at_ ha fun k k1 k2 w => OutW.stream c hsz w rfl (by omega) (by omega)
  have ll4b : s.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap s) / 2) := by
    intro e i hi'
    by_cases hlo : i < (s.tt.size + 1) / 2
    · exact hll4 e i hlo
    · obtain ⟨v, hv, ok⟩ := c.ll4Bits e i hi'
      refine ⟨v, F.at_ hv fun k k1 k2 w => ?_, ok⟩
      simp only [List.length_singleton] at k2
      obtain ⟨_, ld, _, _, lt⟩ := c.ll4Reg e
      unfold Disj at ld lt
      rcases w with ⟨e', d⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩ | ⟨has, e', a, b'⟩
      · omega
      · have ar := hi.arrays (by decide)
        rw [ar.1] at has
        rw [ar.2.2] at e
        simp [e] at has
      · omega
      · omega
  have inp : s.pos < s.inEnd → Input L s m' := by
    intro l
    have hin := rd.input l
    obtain ⟨o, ho, hl, hs⟩ := hin.obj
    obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
    refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hin.d, hin.s_, hin.work⟩
    refine F.at_ (hin.bytes k k1 k2) fun j j1 j2 w => ?_
    simp only [List.length_singleton] at j2
    have hj : j = L.io + k := by omega
    subst hj
    rcases OutW.work hsz w with ⟨e, d⟩ | wb
    · have := hin.d
      unfold Disj at this
      omega
    · exact hin.work k k1 k2 wb
  refine ⟨?_, ?_, ?_⟩
  · refine
      { dreg := F.reg c.dreg, sreg := F.reg c.sreg, preg := F.reg c.preg, dalign := c.dalign,
        salign := c.salign, talign := c.talign, ds := c.ds, pd := c.pd, ps := c.ps,
        ttReg := fun e => ⟨F.reg (c.ttReg e).1, (c.ttReg e).2⟩,
        llReg := fun e => ⟨F.reg (c.llReg e).1, (c.llReg e).2⟩,
        ll4Reg := fun e => ⟨F.reg (c.ll4Reg e).1, (c.ll4Reg e).2⟩,
        ll4Bits := ll4b,
        strm := keepD _ _ c.strm (by omega) (by simp only [encodePtr_length]; omega),
        currBlockNo := keepD _ _ c.currBlockNo (by omega) (by simp only [enc32_length]; omega),
        verbosity := keepD _ _ c.verbosity (by omega) (by simp only [enc32_length]; omega),
        combinedCRC := by
          refine F.at_ c.combinedCRC fun k k1 k2 w => ?_
          rw [enc32_length] at k2
          have hd := OutW.dstate c hsz w rfl (by omega) (by omega)
          omega,
        small := keepD _ _ c.small (by omega) (by simp only [List.length_singleton]; omega),
        tt := keepD _ _ c.tt (by omega) (by simp only [encodePtr_length]; omega),
        ll16 := keepD _ _ c.ll16 (by omega) (by simp only [encodePtr_length]; omega),
        ll4 := keepD _ _ c.ll4 (by omega) (by simp only [encodePtr_length]; omega) }
  · refine
      { buff := keepD _ _ rd.buff (by omega) (by simp only [enc32_length]; omega),
        live := keepD _ _ rd.live (by omega) (by simp only [enc32_length]; omega),
        availIn := keepS _ _ rd.availIn (by omega) (by simp only [enc32_length]; omega),
        totalLo := keepS _ _ rd.totalLo (by omega) (by simp only [enc32_length]; omega),
        totalHi := keepS _ _ rd.totalHi (by omega) (by simp only [enc32_length]; omega),
        cursor := rd.cursor.keep keepS,
        input := fun l => ⟨(inp l).obj, (inp l).bytes, (inp l).d, (inp l).s_, (inp l).work⟩ }
  · refine
      { allocator := fun a => absurd a (by decide),
        level := fun _ => keepD _ _ (h.body.level (by decide)) (by omega)
          (by simp only [enc32_length]; omega),
        blockCrc := fun a => absurd a (by decide), randomised := fun a => absurd a (by decide),
        origPtr := fun a => absurd a (by decide), combinedCrc := fun a => absurd a (by decide),
        map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
        seqToUnseq := fun a => absurd a (by decide), nInUse := fun a => absurd a (by decide),
        nGroups := fun a => absurd a (by decide), nSelectors := fun a => absurd a (by decide),
        selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
        coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
        symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
        zvec := fun a => absurd a (by decide) }

end Bzip2.Bridge.Fn.BZ2_decompress
