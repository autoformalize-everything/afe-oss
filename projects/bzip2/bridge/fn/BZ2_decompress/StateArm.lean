import fn.BZ2_decompress.StateBits

/-!
# What every arm starts with

A label's block sets `s->state` and goes on into the loop of `GET_BITS` (`gbSet`, `GbLoop`).
`label_bits` takes a run from that block through the loop: to the block that takes the bits, or
to the common exit with `BZ_OK`, with `Rep` and `Inv` for the state `Machine.fill` leaves. An arm
goes on from there with `gbTake_run` or `gbTakeVar_run`, `Body.frame` for what the taking wrote,
and `getBits_run` for the Oracle's side.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)

/-- `s->state = lll;` -/
def gbSet {L R : Type} (d : Ptr) (code : BitVec 32) (head : L) : M (Step L R) := do
  let a ← gep d [8]
  store (Bits.ofBitVec code) a 8
  pure (.jump head)

/-! ## `Body` and `Inv` under the changes of `GET_BITS` -/

theorem AllocatorFields.frame {L m m' W} (h : AllocatorFields L m) (F : Frame W m m')
    (hd : ∀ k, L.s + 56 ≤ k → k < L.s + 80 → ¬ W L.sb k) : AllocatorFields L m' := by
  refine ⟨F.at_ h.alloc ?_, F.at_ h.context ?_, F.usable h.usable⟩
  all_goals
    rw [encodePtr_length]
    exact fun k h1 h2 => hd k (by omega) (by omega)

theorem Body.frame {L g pc x s m m' W} (h : Body L g pc x s m) (hc : Core L g s m)
    (hi : InvCommon pc s) (F : Frame W m m') (hW : ∀ b k, W b k → Scratch L b k) :
    Body L g pc x s m' := by
  have hds := hc.ds
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + bs.length ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + bs.length ≤ L.d + 64036 → At m' L.db o bs := by
    intro o bs ha h0 h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    unfold Disj at hds
    rcases hW _ _ c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  have keep4 : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) → L.d ≤ o →
      (o + 4 ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + 4 ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + 4 ≤ L.d + 64036 → At m' L.db o (encode 32 v) := fun o v ha h0 h1 h2 =>
    keep o _ ha h0 (by rw [enc32_length]; exact h1) (by rw [enc32_length]; exact h2)
  have keep1 : ∀ o (b : Byte), At m L.db o [b] → L.d ≤ o →
      (o + 1 ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + 1 ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + 1 ≤ L.d + 64036 → At m' L.db o [b] := fun o b ha h0 h1 h2 =>
    keep o _ ha h0 h1 h2
  -- the block arrays
  have keepT : ∀ (size : Nat), Disj L.tb L.t size L.db L.d 64144 → Disj L.tb L.t size L.sb L.s 80 →
      ∀ o bs, At m L.tb o bs → L.t ≤ o → o + bs.length ≤ L.t + size → At m' L.tb o bs := by
    intro size d1 d2 o bs ha h0 h1
    refine F.at_ ha fun k k1 k2 c => ?_
    unfold Disj at d1 d2
    rcases hW _ _ c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  have allocator : idx pc ≤ 3 → AllocatorFields L m' := by
    intro a
    refine (h.allocator a).frame F fun k k1 k2 c => ?_
    unfold Disj at hds
    rcases hW _ _ c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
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
      obtain ⟨_, d1, d2, _⟩ := hc.ttReg htt
      exact keepT _ d1 d2 _ _ (y.tt e k hk) (by omega) (by rw [enc32_length]; omega)
    · have hll : s.hasLl16 = true := by rw [harr.2.1, e]
      obtain ⟨_, d1, d2, _⟩ := hc.llReg hll
      have len : (encode 16 (s.tt[k]!.toBitVec.setWidth 16)).length = 2 := by simp [encode]
      exact keepT _ d1 d2 _ _ (y.ll16 e k hk) (by omega) (by rw [len]; omega)

/-- `s` with another label and another reader, which is what `GET_BITS` leaves. -/
abbrev withReader (s : PState) (pc : Pc) (buff : UInt32) (live pos : Nat) : PState :=
  { s with pc := pc, bsBuff := buff, bsLive := live, pos := pos }

theorem InvCommon.withReader {q s} (h : InvCommon q s) (pc buff live pos) (h1 : s.pos ≤ pos)
    (h2 : pos ≤ s.inEnd) (h3 : live < 32) : InvCommon q (withReader s pc buff live pos) := by
  have := h.avail
  exact ⟨h2, h.inEnd_le, show s.inEnd - pos < 2 ^ 32 by omega, h3, h.inUse16_size,
    h.level, h.noArrays, h.arrays,
    h.origPtrRead, h.origPtr, h.map1, h.map2, h.used, h.nGroups, h.nSelectorsRead, h.nSelectors,
    h.selectorMtf, h.selector, h.coding, h.row,
    fun a b =>
      let y := h.symbols a b
      ⟨y.tables_size, y.tables_ok, y.groupsUsed_pos, y.groupsUsed_le, y.groupPos_lt, y.gSel,
        y.nblockMAX, y.nblock_le, y.tt_lt, y.unzftab_size, y.unzftab_le, y.histogram,
        y.mtf_size, y.mtf_onto, y.mtf_used⟩,
    h.run⟩

theorem Inv.withReader {q s} (h : Inv q s) (pc buff live pos) (h1 : s.pos ≤ pos)
    (h2 : pos ≤ s.inEnd) (h3 : live < 32) : Inv q (withReader s pc buff live pos) :=
  ⟨h.toInvCommon.withReader pc buff live pos h1 h2 h3, h.first, h.further, fun h => by cases h⟩

theorem Body.withReader {L g q x s m} (h : Body L g q x s m) (pc buff live pos) :
    Body L g q x (withReader s pc buff live pos) m :=
  ⟨h.allocator, h.level, h.blockCrc, h.randomised, h.origPtr, h.combinedCrc, h.map1, h.map2,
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

/-! ## The write of `s->state` -/

/-- The bytes of `s->state`. -/
def StateW (L : Layout) : Nat → Nat → Prop := Bytes L.db (L.d + 8) 4

theorem state_store {Λ R : Type} {step : Λ → M (Step Λ R)} {lbl head : Λ} {code : BitVec 32}
    {L : Layout} {g : Ghost} {s : PState} {m : Mem} (hset : step lbl = gbSet L.dp code head)
    (hc : Core L g s m) :
    ∃ m', Frame (StateW L) m m' ∧ At m' L.db (L.d + 8) (encode 32 code) ∧
      (step lbl).run m = .ok (.jump head, m') := by
  have hD := hc.dreg
  have halign := hc.dalign
  refine ⟨putBytes m L.db (L.d + 8) (encode 32 code),
    (Frame.refl _ _).put fun k h1 h2 => ⟨rfl, h1, by simpa [enc32_length] using h2⟩,
    at_put (hD.sub (o' := L.d + 8) (n' := 4) (by omega) (by omega)) (by simp [enc32_length]), ?_⟩
  have g8 : (gep L.dp [8]).run m = .ok (.mem L.db ((L.d : Int) + 8), m) :=
    run_gep1 hD 8 (by omega) (by omega) (by omega) (by omega)
  have st : (store (Bits.ofBitVec code) (.mem L.db ((L.d : Int) + 8)) 8).run m =
      .ok ((), putBytes m L.db (L.d + 8) (encode 32 code)) :=
    run_store32 (z := (L.d : Int) + 8) (k := L.d + 8) (a := 8) hD (by omega) (by omega)
      (by omega) (by omega)
  rw [hset]
  unfold gbSet
  simp only [run_bind, g8, st, ok_bind, run_pure]

/-! ## From a label's block through the loop -/

theorem scratch_own (L : Layout) (s : PState) : ∀ b k, Scratch L b k → Own L s b k := by
  intro b k h
  rcases h with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · exact Or.inl ⟨c1, by omega, by omega⟩
  · exact Or.inl ⟨c1, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨c1, by omega, by omega⟩)
  · exact Or.inl ⟨c1, by omega, by omega⟩

theorem StateW_scratch (L : Layout) : ∀ b k, StateW L b k → Scratch L b k := fun _ _ h => Or.inl h

/-- What holds after the loop of the `GET_BITS` of the label `pc`, `f` being the filled state
and `m'` the memory. -/
structure Filled (L : Layout) (g : Ghost) (pc : Pc) (x : Locals) (s f : PState) (m m' : Mem) :
    Prop where
  frame : Frame (Scratch L) m m'
  state : At m' L.db (L.d + 8) (encode 32 (pcCode pc))
  core : Core L g f m'
  reader : Reader L g f m'
  body : Body L g pc x f m'
  inv : Inv pc f
  pc_eq : f.pc = pc
  eq : f = withReader s pc f.bsBuff f.bsLive f.pos

theorem label_bits {Λ R : Type} {step : Λ → M (Step Λ R)} {L : Layout} {g : Ghost}
    {lbl head take check refill hi latch zero : Λ} {nn : Nat} {pc : Pc} {x : Locals} {s : PState}
    {m : Mem} (hset : step lbl = gbSet L.dp (pcCode pc) head)
    (sh : GbLoop step L.dp (BitVec.ofNat 32 nn) head take check refill hi latch zero)
    (hinv : Inv pc s) (hrep : Rep L g pc x s m) (hn : nn ≤ 24) :
    ∃ k, k ≤ 5 * ((nn + 7) / 8) + 3 ∧ ∃ m',
      Filled L g pc x s (fill { s with pc := pc } nn) m m' ∧
      ∀ fuel, (Step.run step (fuel + k) lbl).run m =
        (Step.run step fuel
          (if nn ≤ (fill { s with pc := pc } nn).bsLive then take else zero)).run m' := by
  obtain ⟨m1, F1, hst, run1⟩ := state_store hset hrep.core
  have F1' := F1.mono (StateW_scratch L)
  have hc1 : Core L g { s with pc := pc } m1 :=
    (hrep.core.frame F1' fun _ _ h => h).congr rfl rfl rfl rfl rfl
  have hr1 : Reader L g { s with pc := pc } m1 :=
    let r := hrep.reader.frame hrep.core F1 fun _ _ h => h
    ⟨r.buff, r.live, r.availIn, r.totalLo, r.totalHi, r.cursor,
      fun l => let i := r.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
  have hb1 : Body L g pc x s m1 := hrep.body.frame hrep.core hinv.toInvCommon F1' fun _ _ h => h
  have hbl := hinv.bsLive
  have hpos := hinv.pos_le
  have hav := hinv.avail
  obtain ⟨k, hk, m2, F2, hc2, hr2, run2⟩ := gb_loop sh { s with pc := pc } m1 hc1 hr1 hbl hpos
    hav hn
  have F2' := F2.mono (GbW_scratch L)
  obtain ⟨e, p1, p2, p3⟩ := fill_spec nn { s with pc := pc } hpos
  have eq : fill { s with pc := pc } nn = withReader s pc (fill { s with pc := pc } nn).bsBuff
      (fill { s with pc := pc } nn).bsLive (fill { s with pc := pc } nn).pos := e.eq
  have hlive : (fill { s with pc := pc } nn).bsLive < 32 := by
    rcases p3 with h | h
    · rw [h]; exact hbl
    · omega
  have hb2 : Body L g pc x (withReader s pc (fill { s with pc := pc } nn).bsBuff
      (fill { s with pc := pc } nn).bsLive (fill { s with pc := pc } nn).pos) m1 :=
    hb1.withReader _ _ _ _
  have hi2 := hinv.withReader pc (fill { s with pc := pc } nn).bsBuff
    (fill { s with pc := pc } nn).bsLive (fill { s with pc := pc } nn).pos p1 p2 hlive
  rw [← eq] at hb2 hi2
  have hb3 : Body L g pc x (fill { s with pc := pc } nn) m2 := by
    refine hb2.frame ?_ hi2.toInvCommon F2' fun _ _ h => h
    exact hc2.frame (Frame.refl (fun _ _ => False) m2) (fun _ _ h => h.elim) |>.congr
      (f := fill { s with pc := pc } nn) rfl rfl rfl rfl rfl |> fun _ => by
      refine (hrep.core.frame F1' fun _ _ h => h).congr ?_ ?_ ?_ ?_ ?_ <;> rw [eq]
  have hst2 : At m2 L.db (L.d + 8) (encode 32 (pcCode pc)) := by
    refine F2.at_ hst fun j j1 j2 c => ?_
    have hds := hrep.core.ds
    unfold Disj at hds
    rw [enc32_length] at j2
    rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  refine ⟨k + 1, by omega, m2, ⟨F1'.trans F2', hst2, hc2, hr2, hb3, hi2, ?_, eq⟩, fun fuel => ?_⟩
  · rw [eq]
  · rw [show fuel + (k + 1) = fuel + k + 1 by omega, run_step_succ, run1]
    simp only [ok_bind]
    rw [run2]

/-- The needInput end of an arm. -/
theorem post_needInput {L g pc x s f m m'} (h : Filled L g pc x s f m m') :
    Post pc L g (.error .needInput) f (exitBlock L x 0) m' := by
  have e := h.pc_eq
  refine ⟨g, x, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [e]; exact h.inv
  · rw [e]; exact ⟨h.core, h.reader, h.body⟩
  · rw [e]; exact h.state

/-- An arm that has its bits and then finds bad data has what the cleanup needs. -/
theorem Filled.failed {L g pc x s f m m'} (h : Filled L g pc x s f m m') : Failed L f m' :=
  h.core.failed (by rw [h.pc_eq]; exact h.state)

/-- What holds after the bits are taken. -/
theorem Filled.take {L g pc x s f m m'} (h : Filled L g pc x s f m m') {nn : Nat} {m'' : Mem}
    (F : Frame (GbW L) m' m'') (hc : Core L g (gbDrop f nn) m'')
    (hr : Reader L g (gbDrop f nn) m'') :
    Filled L g pc x s (gbDrop f nn) m m'' := by
  have F' := F.mono (GbW_scratch L)
  have hbl := h.inv.bsLive
  have e : gbDrop f nn = withReader f f.pc f.bsBuff (f.bsLive - nn) f.pos := rfl
  have hi : Inv pc (gbDrop f nn) := by
    rw [e]
    exact h.inv.withReader _ _ _ _ (le_refl _) h.inv.pos_le (by omega)
  have hb : Body L g pc x (gbDrop f nn) m' := by
    rw [e]
    exact h.body.withReader _ _ _ _
  have hc' : Core L g (gbDrop f nn) m' := h.core.congr rfl rfl rfl rfl rfl
  have hst : At m'' L.db (L.d + 8) (encode 32 (pcCode pc)) := by
    refine F.at_ h.state fun j j1 j2 c => ?_
    have hds := h.core.ds
    unfold Disj at hds
    rw [enc32_length] at j2
    rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  refine ⟨h.frame.trans F', hst, hc, hr, hb.frame hc' hi.toInvCommon F' fun _ _ h => h, hi,
    h.pc_eq, ?_⟩
  show gbDrop f nn = withReader s pc f.bsBuff (f.bsLive - nn) f.pos
  conv => lhs; unfold gbDrop; rw [h.eq]

/-! ## The Oracle's side of an arm -/

theorem run_getBits_bind {α : Type} (label : Pc) (n : Nat)
    (k : UInt32 → Bzip2.Oracle.Stream.Decompress.Machine.M α) (s : PState) :
    (getBits label n >>= k).run.run s =
      if n ≤ (fill { s with pc := label } n).bsLive then
        (k (gbValue (fill { s with pc := label } n) n)).run.run
          (gbDrop (fill { s with pc := label } n) n)
      else (.error .needInput, fill { s with pc := label } n) := by
  rw [ExceptT.run_bind, StateT.run_bind, getBits_run]
  split <;> rfl

/-! ## The header's labels

From `blkhdr1` to `blkhdr6` (`idx` 4 to 9) a label reads nothing of `Body` but the level, and
`Inv` says the same. -/

theorem Body.header {L g p x s m} (h : Body L g p x s m) (q : Pc) (hp : 4 ≤ idx p)
    (hq0 : 4 ≤ idx q) (hq : idx q ≤ 9) : Body L g q x s m := by
  refine
    { allocator := fun a => absurd a (by omega),
      level := fun _ => h.level hp, blockCrc := fun a => ?_, randomised := fun a => ?_,
      origPtr := fun a => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a => ?_, nInUse := fun a => ?_,
      nGroups := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
      selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
      run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

theorem Inv.header {p s} (h : Inv p s) (q : Pc) (hp : 4 ≤ idx p) (hq : 4 ≤ idx q)
    (hq' : idx q ≤ 9) : Inv q s := by
  refine
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size,
      level := fun _ => h.level hp, noArrays := fun a => ?_, arrays := fun _ => h.arrays hp,
      origPtrRead := fun a => ?_, origPtr := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, used := fun a => ?_, nGroups := fun a => ?_,
      nSelectorsRead := fun a => ?_, nSelectors := fun a => ?_, selectorMtf := fun a => ?_,
      selector := fun a => ?_, coding := fun a => ?_, row := fun a => ?_, symbols := fun a => ?_,
      run := fun a => ?_, first := fun a => ?_, finish := fun h => (by cases h),
      further := fun a => ?_ }
  all_goals exact absurd a (by omega)

end Bzip2.Bridge.Fn.BZ2_decompress
