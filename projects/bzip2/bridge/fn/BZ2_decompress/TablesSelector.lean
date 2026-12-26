import fn.BZ2_decompress.TablesSelectorMtf

/-!
# The arm `selector3`: a unary digit of a selector, and the end of the selectors

`decompress.c:291-306`: each selector is a count of `1` bits below `nGroups`, ended by a `0`; at
most `BZ_MAX_SELECTORS` are kept. After the last one the move-to-front code is undone
(`SelectorMtf.selectors_done`) and the label is `coding1`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes putBytes_get? writeBytes_size)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Selector3

open Straight (slt_nat)
open Coding2 (n32 sext_index add_one Runs)
open SelectorMtf (SelW mtfRun mtfRun_spec undoMtf_eq selectors_done)

/-! ## The blocks -/

theorem loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (.g0 (.bb2203 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2207 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2219 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2226 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2261 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2267 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `j++` and the test against `nGroups` (`decompress.c:296-297`). -/
def oneBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2272 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
    x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
    x.nGroups x.alphaSize x.j x.i)

/-- The test `i < BZ_MAX_SELECTORS` (`decompress.c:302`). -/
def zeroBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2277 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
    x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
    x.nGroups x.alphaSize x.j x.i)

/-- `s->selectorMtf[i] = j`. -/
def keepBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2279 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
    x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
    x.nGroups x.alphaSize x.j x.i)

/-- `i++`. -/
def nextBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb2285 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
    x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
    x.nGroups x.alphaSize x.j x.i)

/-- The test `i < nSelectors` (`decompress.c:291`). -/
def testBlock (L : Layout) (x : Locals) (j i : Bits 32) : Label :=
  .g0 (.bb2197 x.nSelectors x.nGroups x.alphaSize j i L.dp L.pp x.t x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm)

/-- The next selector. -/
def moreBlock (L : Layout) (x : Locals) (j i : Bits 32) : Label :=
  .g0 (.bb2200 x.nSelectors x.nGroups x.alphaSize j i L.dp L.pp x.t x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen
    x.gLimit x.gBase x.gPerm)

theorem more_step (E : Env) (L : Layout) (x : Locals) (j i : Bits 32) (m : Mem) :
    (step E (moreBlock L x j i)).run m =
      .ok (.jump (labelBlock L { x with j := j, i := i } .selector3), m) := rfl

/-! ## What the end of the selectors keeps -/

/-- `s->selector`, `s->selectorMtf[i]` and `pos`. -/
def EndW (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.pb 0 6 b k ∨ Bytes L.db (L.d + 7884) 36004 b k

theorem keep_end {L : Layout} {m m' : Mem} (F : Frame (EndW L) m m')
    (hpd : Disj L.pb 0 6 L.db L.d 64144) {o : Nat} {bs : List Byte} (h : At m L.db o bs)
    (lo : L.d ≤ o) (hi : o + bs.length ≤ L.d + 64144)
    (ho : o + bs.length ≤ L.d + 7884 ∨ L.d + 43888 ≤ o) : At m' L.db o bs := by
  refine F.at_ h fun j j1 j2 c => ?_
  unfold Disj at hpd
  rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega

theorem core_end {L g s m m'} (h : Core L g s m) (F : Frame (EndW L) m m') : Core L g s m' := by
  have keep : ∀ o bs, At m L.db (L.d + o) bs → o + bs.length ≤ 7884 → At m' L.db (L.d + o) bs :=
    fun o bs ha h1 => keep_end F h.pd ha (by omega) (by omega) (Or.inl (by omega))
  have keepE : ∀ o p, At m L.db (L.d + o) (encodePtr p) → o + 8 ≤ 7884 →
      At m' L.db (L.d + o) (encodePtr p) := fun o p ha h1 =>
    keep _ _ ha (by rw [encodePtr_length]; omega)
  have keepI : ∀ o (v : BitVec 32), At m L.db (L.d + o) (encode 32 v) → o + 4 ≤ 7884 →
      At m' L.db (L.d + o) (encode 32 v) := fun o v ha h1 =>
    keep _ _ ha (by rw [enc32_length]; omega)
  have ll4 : s.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap s) / 2) := fun has => by
    obtain ⟨_, hd, _, hp, _⟩ := h.ll4Reg has
    refine (h.ll4Bits has).frame F.growing fun k lo hi hw => ?_
    unfold Disj at hd hp
    rcases hw with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  have strm : At m' L.db L.d (encodePtr L.sp) :=
    keep_end F h.pd h.strm (le_refl _) (by rw [encodePtr_length]; omega)
      (Or.inl (by rw [encodePtr_length]; omega))
  exact ⟨F.reg h.dreg, F.reg h.sreg, F.reg h.preg, h.dalign, h.salign, h.talign, h.ds, h.pd, h.ps,
    fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩, fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
    fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩, ll4, strm,
    keepI _ _ h.currBlockNo (by omega), keepI _ _ h.verbosity (by omega),
    keepI _ _ h.combinedCRC (by omega),
    keep _ _ h.small (by simp only [List.length_singleton]; omega),
    keepE _ _ h.tt (by omega), keepE _ _ h.ll16 (by omega), keepE _ _ h.ll4 (by omega)⟩

theorem reader_end {L g s m m'} (h : Reader L g s m) (hc : Core L g s m)
    (F : Frame (EndW L) m m') : Reader L g s m' := by
  have hds := hc.ds
  have hps := hc.ps
  unfold Disj at hds hps
  have keepD : ∀ o (v : BitVec 32), At m L.db (L.d + o) (encode 32 v) → o + 4 ≤ 7884 →
      At m' L.db (L.d + o) (encode 32 v) := fun o v ha h1 =>
    keep_end F hc.pd ha (by omega) (by rw [enc32_length]; omega)
      (Or.inl (by rw [enc32_length]; omega))
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  refine
    { buff := keepD _ _ h.buff (by omega), live := keepD _ _ h.live (by omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  have hd := hi.d
  have hw := hi.work k k1 k2
  simp only [Disj, List.length_singleton] at hd j2
  rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · exact hw (Or.inl ⟨by omega, by omega, by omega⟩)
  · omega

/-! ## The Oracle's side -/

/-- The state after a `0` bit: the selector is kept if there is room. -/
def closed (t : PState) : PState :=
  { t with
    i := t.i + 1, j := 0,
    selectorMtf := if t.i < maxSelectors then t.selectorMtf.push t.j else t.selectorMtf }

/-- The state after the last selector. -/
def finished (t : PState) : PState :=
  { t with
    nSelectors := min t.nSelectors maxSelectors, t := 0, tables := #[],
    selector := undoMtf t.nGroups t.selectorMtf }

/-- What `Parser.arm` does after the bit of `selector3`. -/
theorem after_bit (t : PState) (uc : UInt32) :
    (Next.label <$> (do
        if uc == 0 then
          modify fun m =>
            { m with
              i := m.i + 1, j := 0,
              selectorMtf :=
                if m.i < maxSelectors then m.selectorMtf.push m.j else m.selectorMtf }
          if (← Machine.test fun m => m.i < m.nSelectors) then pure Pc.selector3
          else selectorsDone
        else
          modify fun m => { m with j := m.j + 1 }
          if (← Machine.test fun m => m.j ≥ m.nGroups) then Machine.stop .dataError
          pure .selector3) : OM Next).run.run t =
      if uc == 0 then
        if t.i + 1 < t.nSelectors then (.ok (.label .selector3), closed t)
        else (.ok (.label .coding1), finished (closed t))
      else if t.nGroups ≤ t.j + 1 then (.error .dataError, { t with j := t.j + 1 })
      else (.ok (.label .selector3), { t with j := t.j + 1 }) := by
  cases huc : uc == 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a, ea⟩ : ∃ a : PState, a = { t with j := t.j + 1 } := ⟨_, rfl⟩
    have step1 : (Next.label <$> (do
          modify fun m => { m with j := m.j + 1 }
          if (← Machine.test fun m => m.j ≥ m.nGroups) then Machine.stop .dataError
          pure .selector3) : OM Next).run.run t =
        (Next.label <$> (do
          if decide (a.j ≥ a.nGroups) then Machine.stop .dataError
          pure Pc.selector3) : OM Next).run.run a := by
      rw [ea]
      rfl
    rw [step1, ← ea, show t.nGroups = a.nGroups by rw [ea], show t.j + 1 = a.j by rw [ea]]
    by_cases c : a.nGroups ≤ a.j
    · rw [ite_eq_left c, decide_eq_true (show a.j ≥ a.nGroups from c)]
      rfl
    · rw [ite_eq_right c, decide_eq_false (show ¬ a.j ≥ a.nGroups from c)]
      rfl
  · simp only [↓reduceIte]
    obtain ⟨a, ea⟩ : ∃ a : PState, a = closed t := ⟨_, rfl⟩
    have step1 : (Next.label <$> (do
          modify fun m =>
            { m with
              i := m.i + 1, j := 0,
              selectorMtf :=
                if m.i < maxSelectors then m.selectorMtf.push m.j else m.selectorMtf }
          if (← Machine.test fun m => m.i < m.nSelectors) then pure Pc.selector3
          else selectorsDone) : OM Next).run.run t =
        (Next.label <$> (if decide (a.i < a.nSelectors) then pure Pc.selector3
          else selectorsDone) : OM Next).run.run a := by
      rw [ea]
      rfl
    rw [step1, ← ea, show t.i + 1 = a.i by rw [ea]; rfl,
      show t.nSelectors = a.nSelectors by rw [ea]; rfl]
    by_cases c : a.i < a.nSelectors
    · rw [ite_eq_left c, decide_eq_true c]
      rfl
    · rw [ite_eq_right c, decide_eq_false c]
      rfl

/-! ## The arm -/

/-- **`ArmSpec` for `selector3`**: one bit of a selector's unary digit; after the last selector,
the move-to-front code is undone and the label is `coding1`. -/
theorem armSpec_selector3 (E : Env) : ArmSpec E .selector3 260000 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.selector3 } 1 := ⟨_, rfl⟩
  have harm := Straight.armF_read (pc := .selector3) (nn := 1) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := Straight.read_run (E := E) (pc := .selector3) (L := L) (g := g) (x := x)
    (nn := 1) (mask := 1)
    (K := fun w => do
      let c := Bits.eq ((w.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
      if (← c.branch) then pure (.jump (zeroBlock L x))
      else pure (.jump (oneBlock L x)))
    rfl (loop E L x) rfl (by decide) (by omega) hinv hrep f hf
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  rcases hcase with ⟨h, hlt, m1, m2, run, htake, hf'⟩ | ⟨h, m', run, hf'⟩
  swap
  · refine ⟨k, by omega, _, m', run, own hf'.frame, ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 1 := ⟨_, rfl⟩
  rw [← hv] at htake hlt
  rw [← hu] at hf'
  have I := hf'.inv
  have B := hf'.body
  obtain ⟨hil, hjl, hsz, hlt'⟩ := I.selectorMtf rfl
  have hG := I.nGroups (by decide) (by decide)
  have hS := I.nSelectorsRead rfl
  obtain ⟨xi, xj, xmtf⟩ := B.selectorMtf rfl
  have xg : x.nGroups = n32 u.nGroups := B.nGroups (by decide) (by decide)
  have xs : x.nSelectors = n32 u.nSelectors := B.nSelectors (by decide) (by decide)
  have xi' : x.i = n32 u.i := xi
  have xj' : x.j = n32 u.j := xj
  rw [harm, ite_eq_left h, ← hv, ← hu, after_bit u v]
  have bit := Coding2.bit_zero v (by omega)
  rw [show BitVec.ofNat 32 v.toNat = v.toBitVec by simp] at htake
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, bit, Bits.run_branch,
    ] at htake
  have hD := hf'.core.dreg
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .selector3)).run m =
      (Step.run (step E) fuel (if v == 0 then zeroBlock L x else oneBlock L x)).run m2 := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, run_step_succ, htake]
    cases v == 0 <;> rfl
  cases hz : v == 0
  · -- a `1`: the digit goes on
    rw [hz] at go
    simp only [Bool.false_eq_true, ↓reduceIte] at go ⊢
    have a0 := add_one u.j (by omega) m2
    have one : (step E (oneBlock L x)).run m2 = .ok (.jump
        (if u.nGroups ≤ u.j + 1 then
          exitBlock L { x with j := n32 (u.j + 1) } (BitVec.ofInt 32 (-4))
          else moreBlock L x (n32 (u.j + 1)) x.i), m2) := by
      have c : (Bits.sle x.nGroups (n32 (u.j + 1))) =
          Bits.ofBool (decide (u.nGroups ≤ u.j + 1)) := by
        rw [xg, Bits.sle_ofBitVec, BitVec.sle, Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 _
          (by omega), Fn.BZ2_hbCreateDecodeTables.toInt_ofNat32 _ (by omega)]
        congr 1
        exact decide_eq_decide.mpr (by omega)
      show (bb2272 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
        x.nGroups x.alphaSize x.j x.i).run m2 = _
      unfold bb2272
      rw [xj']
      simp only [run_bind, a0, c, Bits.run_branch]
      by_cases d : u.nGroups ≤ u.j + 1
      · rw [ite_eq_left d, decide_eq_true d]
        rfl
      · rw [ite_eq_right d, decide_eq_false d]
        rfl
    by_cases d : u.nGroups ≤ u.j + 1
    · rw [ite_eq_left d] at one ⊢
      refine ⟨k + 2, by omega, _, m2, fun fuel => ?_, own hf'.frame,
        { x with j := n32 (u.j + 1) }, rfl, hf'.failed.congr rfl rfl rfl rfl⟩
      rw [show fuel + (k + 2) = fuel + 1 + (k + 1) by omega, go, run_step_succ, one]
      rfl
    · rw [ite_eq_right d] at one ⊢
      refine ⟨k + 3, by omega, labelBlock L { x with j := n32 (u.j + 1), i := x.i } .selector3, m2,
        fun fuel => ?_, own hf'.frame, g, { x with j := n32 (u.j + 1), i := x.i },
        rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · rw [show fuel + (k + 3) = fuel + 1 + 1 + (k + 1) by omega, go, run_step_succ, one]
        dsimp only
        rw [run_step_succ, more_step]
      · exact
          { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
            inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
            noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
            origPtrRead := fun _ b => absurd b (by decide),
            origPtr := fun _ _ => I.origPtr (by decide) (by decide),
            map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
            used := fun _ _ => I.used (by decide) (by decide),
            nGroups := fun _ _ => I.nGroups (by decide) (by decide),
            nSelectorsRead := fun _ => hS, nSelectors := fun a => absurd a (by decide),
            selectorMtf := fun _ => ⟨hil, show u.j + 1 < u.nGroups by omega, hsz, hlt'⟩,
            selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
            row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
            run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
            finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
      · refine ⟨hf'.core.congr rfl rfl rfl rfl rfl,
          Straight.reader_congr hf'.reader rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
        exact
          { allocator := fun a => absurd a (by decide), level := fun _ => B.level (by decide),
            blockCrc := fun _ _ => B.blockCrc (by decide) (by decide),
            randomised := fun _ _ => B.randomised (by decide) (by decide),
            origPtr := fun _ _ => B.origPtr (by decide) (by decide),
            combinedCrc := fun a => absurd a (by decide), map1 := fun a => absurd a (by decide),
            map2 := fun a => absurd a (by decide),
            seqToUnseq := fun _ _ => B.seqToUnseq (by decide) (by decide),
            nInUse := fun _ _ => B.nInUse (by decide) (by decide),
            nGroups := fun _ _ => B.nGroups (by decide) (by decide),
            nSelectors := fun _ _ => B.nSelectors (by decide) (by decide),
            selectorMtf := fun _ => ⟨xi, rfl, xmtf⟩,
            selector := fun a => absurd a (by decide),
            coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
            symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
            zvec := fun a => absurd a (by decide) }
  · -- a `0`: the selector is complete
    rw [hz] at go
    simp only [↓reduceIte] at go ⊢
    -- the codes kept, and the memory that holds them
    have store : ∃ m3 c, c ≤ 3 ∧ Frame (Bytes L.db (L.d + 25886) 18002) m2 m3 ∧
        (∀ k < (closed u).selectorMtf.size,
          At m3 L.db (L.d + 25886 + k) [.val (BitVec.ofNat 8 (closed u).selectorMtf[k]!)]) ∧
        Runs E c (zeroBlock L x) m2 (testBlock L x x.j (n32 (u.i + 1))) m3 := by
      have c : (Bits.slt x.i (Bits.ofBitVec (18002 : BitVec 32))) =
          Bits.ofBool (decide (u.i < 18002)) := by
        rw [xi', Bits.slt_ofBitVec, show (18002 : BitVec 32) = BitVec.ofNat 32 18002 from rfl,
          slt_nat _ _ (by omega) (by omega)]
      have h0 : (step E (zeroBlock L x)).run m2 = .ok (.jump
          (if u.i < 18002 then keepBlock L x else nextBlock L x), m2) := by
        show (bb2277 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
          x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
          x.nGroups x.alphaSize x.j x.i).run m2 = _
        unfold bb2277
        simp only [run_bind, c, Bits.run_branch]
        by_cases d : u.i < 18002
        · rw [ite_eq_left d, decide_eq_true d]
          rfl
        · rw [ite_eq_right d, decide_eq_false d]
          rfl
      have next : ∀ m3, (step E (nextBlock L x)).run m3 =
          .ok (.jump (testBlock L x x.j (n32 (u.i + 1))), m3) := by
        intro m3
        have a0 := add_one u.i (by omega) m3
        show (bb2285 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
          x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors
          x.nGroups x.alphaSize x.j x.i).run m3 = _
        unfold bb2285
        rw [xi']
        simp only [run_bind, a0, run_pure]
        rfl
      by_cases d : u.i < 18002
      · rw [ite_eq_left d] at h0
        have hsz' : u.selectorMtf.size = u.i := by omega
        set m3 := putBytes m2 L.db (L.d + 25886 + u.i) [.val (BitVec.ofNat 8 u.j)] with hm3
        have h1 : (step E (keepBlock L x)).run m2 = .ok (.jump (nextBlock L x), m3) := by
          have g0 : (gep L.dp [25886]).run m2 = .ok (.mem L.db ((L.d : Int) + 25886), m2) :=
            run_gep1 hD 25886 (by omega) (by omega) (by omega) (by omega)
          have g1 : (gep (.mem L.db ((L.d : Int) + 25886)) [(u.i : Int)]).run m2 =
              .ok (.mem L.db ((L.d : Int) + 25886 + u.i), m2) :=
            run_gep1 hD u.i (by omega) (by omega) (by omega) (by omega)
          have tr : x.j.setWidth 8 = Bits.ofBitVec (BitVec.ofNat 8 u.j) := by
            have e : (BitVec.ofNat 32 u.j).setWidth 8 = BitVec.ofNat 8 u.j := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              omega
            rw [xj', Bits.setWidth_ofBitVec, e]
          have s0 : (store (Bits.ofBitVec (BitVec.ofNat 8 u.j))
              (.mem L.db ((L.d : Int) + 25886 + u.i)) 1).run m2 = .ok ((), m3) :=
            run_store8 (k := L.d + 25886 + u.i) hD (by omega) (by omega) (by omega)
          show (bb2279 E L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
            x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
            x.nSelectors x.nGroups x.alphaSize x.j x.i).run m2 = _
          unfold bb2279
          rw [tr, xi']
          simp only [run_bind, g0, sext_index u.i (by omega), g1, s0, run_pure]
          rw [← xi']
          rfl
        have F3 : Frame (Bytes L.db (L.d + 25886) 18002) m2 m3 :=
          (Frame.refl _ _).put fun j j1 j2 => by
            simp only [List.length_singleton] at j2
            exact ⟨rfl, by omega, by omega⟩
        refine ⟨m3, 3, by omega, F3, fun k hk => ?_,
          (Runs.one h0).trans ((Runs.one h1).trans (Runs.one (next m3)))⟩
        have e : (closed u).selectorMtf = u.selectorMtf.push u.j := by
          simp [closed, maxSelectors, d]
        rw [e] at hk ⊢
        rw [getElem!_pos _ k hk, Array.getElem_push]
        rw [Array.size_push] at hk
        split
        · rename_i c
          have := xmtf k c
          rw [getElem!_pos _ k c] at this
          refine this.put ?_
          simp only [Disj, List.length_singleton]
          omega
        · have ek : k = u.i := by omega
          rw [ek]
          exact at_put (hD.sub (o' := L.d + 25886 + u.i) (n' := 1) (by omega) (by omega))
            (le_refl _)
      · rw [ite_eq_right d] at h0
        refine ⟨m2, 2, by omega, Frame.refl _ _, fun k hk => ?_,
          (Runs.one h0).trans (Runs.one (next m2))⟩
        have e : (closed u).selectorMtf = u.selectorMtf := by
          simp [closed, maxSelectors, d]
        rw [e] at hk ⊢
        exact xmtf k hk
    obtain ⟨m3, c3, hc3, F3, hmtf, run3⟩ := store
    have F3' : Frame (EndW L) m2 m3 := F3.mono fun _ _ ⟨c1, c2, c3⟩ =>
      Or.inr ⟨c1, by omega, by omega⟩
    have hcore3 := core_end hf'.core F3'
    have hr3 := reader_end hf'.reader hf'.core F3'
    have endOwn : ∀ {a b : Mem}, Frame (EndW L) a b → Frame (Own L s) a b := fun F =>
      F.mono fun b k c => by
        rcases c with c | ⟨c1, c2, c3⟩
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inl ⟨c1, by omega, by omega⟩
    have F03 : Frame (Own L s) m m3 := (own hf'.frame).trans (endOwn F3')
    have size : (closed u).selectorMtf.size = min (u.i + 1) 18002 := by
      by_cases d : u.i < 18002
      · have e : (closed u).selectorMtf = u.selectorMtf.push u.j := by
          simp [closed, maxSelectors, d]
        rw [e, Array.size_push]
        omega
      · have e : (closed u).selectorMtf = u.selectorMtf := by simp [closed, maxSelectors, d]
        rw [e]
        omega
    have groups : ∀ k < (closed u).selectorMtf.size, (closed u).selectorMtf[k]! < u.nGroups := by
      intro k hk
      by_cases d : u.i < 18002
      · have e : (closed u).selectorMtf = u.selectorMtf.push u.j := by
          simp [closed, maxSelectors, d]
        rw [e] at hk ⊢
        rw [getElem!_pos _ k hk, Array.getElem_push]
        split
        · rename_i c
          have := hlt' k c
          rwa [getElem!_pos _ k c] at this
        · exact hjl
      · have e : (closed u).selectorMtf = u.selectorMtf := by simp [closed, maxSelectors, d]
        rw [e] at hk ⊢
        exact hlt' k hk
    have c : (Bits.slt (n32 (u.i + 1)) x.nSelectors) =
        Bits.ofBool (decide (u.i + 1 < u.nSelectors)) := by
      rw [xs, Bits.slt_ofBitVec, slt_nat _ _ (by omega) (by omega)]
    have test : (step E (testBlock L x x.j (n32 (u.i + 1)))).run m3 = .ok (.jump
        (if u.i + 1 < u.nSelectors then moreBlock L x (n32 0) (n32 (u.i + 1))
          else .g0 (.bb2287 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
            x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
            x.nSelectors x.nGroups x.alphaSize x.j)), m3) := by
      show (bb2197 E x.nSelectors x.nGroups x.alphaSize x.j (n32 (u.i + 1)) L.dp L.pp x.t x.EOB
        x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
        x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m3 = _
      unfold bb2197
      simp only [run_bind, c, Bits.run_branch]
      by_cases d : u.i + 1 < u.nSelectors
      · rw [ite_eq_left d, decide_eq_true d]
        rfl
      · rw [ite_eq_right d, decide_eq_false d]
        rfl
    have go2 : Runs E (k + 1 + c3 + 1) (labelBlock L x .selector3) m
        (if u.i + 1 < u.nSelectors then moreBlock L x (n32 0) (n32 (u.i + 1))
          else .g0 (.bb2287 L.dp L.pp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
            x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
            x.nSelectors x.nGroups x.alphaSize x.j)) m3 :=
      (Runs.trans (go : Runs E (k + 1) (labelBlock L x .selector3) m (zeroBlock L x) m2)
        run3).trans (Runs.one test)
    by_cases d : u.i + 1 < u.nSelectors
    · rw [ite_eq_left d] at go2 ⊢
      refine ⟨k + 1 + c3 + 1 + 1, by omega,
        labelBlock L { x with j := n32 0, i := n32 (u.i + 1) } .selector3, m3,
        go2.trans (Runs.one (more_step E L x _ _ m3)), F03, g,
        { x with j := n32 0, i := n32 (u.i + 1) }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact
          { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
            inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
            noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
            origPtrRead := fun _ b => absurd b (by decide),
            origPtr := fun _ _ => I.origPtr (by decide) (by decide),
            map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
            used := fun _ _ => I.used (by decide) (by decide),
            nGroups := fun _ _ => I.nGroups (by decide) (by decide),
            nSelectorsRead := fun _ => hS, nSelectors := fun a => absurd a (by decide),
            selectorMtf := fun _ => ⟨d, show 0 < u.nGroups by omega, size, groups⟩,
            selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
            row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
            run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
            finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
      · have keep : ∀ o bs, At m2 L.db (L.d + o) bs → o + bs.length ≤ 7884 →
            At m3 L.db (L.d + o) bs := fun o bs ha h1 =>
          keep_end F3' hf'.core.pd ha (by omega) (by omega) (Or.inl (by omega))
        refine ⟨hcore3.congr rfl rfl rfl rfl rfl,
          Straight.reader_congr hr3 rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
        exact
          { allocator := fun a => absurd a (by decide),
            level := fun _ => keep _ _ (B.level (by decide)) (by rw [enc32_length]; omega),
            blockCrc := fun _ _ => keep _ _ (B.blockCrc (by decide) (by decide))
              (by rw [enc32_length]; omega),
            randomised := fun _ _ => keep _ _ (B.randomised (by decide) (by decide))
              (by simp only [List.length_singleton]; omega),
            origPtr := fun _ _ => keep _ _ (B.origPtr (by decide) (by decide))
              (by rw [enc32_length]; omega),
            combinedCrc := fun a => absurd a (by decide), map1 := fun a => absurd a (by decide),
            map2 := fun a => absurd a (by decide),
            seqToUnseq := fun _ _ j hj => by
              have hj' : j < u.usedBytes.size := hj
              have := (I.used (by decide) (by decide)).2.1
              exact keep_end F3' hf'.core.pd (B.seqToUnseq (by decide) (by decide) j hj) (by omega)
                (by simp only [List.length_singleton]; omega)
                (Or.inl (by simp only [List.length_singleton]; omega)),
            nInUse := fun _ _ => ⟨keep _ _ (B.nInUse (by decide) (by decide)).1
              (by rw [enc32_length]; omega), (B.nInUse (by decide) (by decide)).2⟩,
            nGroups := fun _ _ => B.nGroups (by decide) (by decide),
            nSelectors := fun _ _ => B.nSelectors (by decide) (by decide),
            selectorMtf := fun _ => ⟨rfl, rfl, hmtf⟩,
            selector := fun a => absurd a (by decide),
            coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
            symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
            zvec := fun a => absurd a (by decide) }
    · -- the last selector: undo the move-to-front code
      rw [ite_eq_right d] at go2 ⊢
      have last : u.i + 1 = u.nSelectors := by omega
      have hlen : (closed u).selectorMtf.toList.length = min u.nSelectors 18002 := by
        rw [Array.length_toList, size, last]
      have hl : ∀ w ∈ (closed u).selectorMtf.toList, w < u.nGroups := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hk' : k < (closed u).selectorMtf.size := by simpa using hk
        have := groups k hk'
        rw [getElem!_pos _ k hk'] at this
        simpa using this
      have hmtf' : ∀ k < (closed u).selectorMtf.toList.length, At m3 L.db (L.d + 25886 + k)
          [.val (BitVec.ofNat 8 (closed u).selectorMtf.toList[k]!)] := by
        intro k hk
        have hk' : k < (closed u).selectorMtf.size := by simpa using hk
        have := hmtf k hk'
        rw [getElem!_pos _ k hk'] at this
        rw [getElem!_pos _ k hk, Array.getElem_toList]
        exact this
      obtain ⟨m4, F4, hsel, c4, hc4, run4⟩ := selectors_done E L x u.nGroups u.nSelectors
        (closed u).selectorMtf.toList hG.1 hG.2 xg (by omega) hlen hl m3 hcore3.preg
        hcore3.dreg hcore3.pd hmtf'
      have F4' : Frame (EndW L) m3 m4 := F4.mono fun _ _ c => by
        rcases c with c | ⟨c1, c2, c3⟩
        · exact Or.inl c
        · exact Or.inr ⟨c1, by omega, by omega⟩
      have hcore4 := core_end hcore3 F4'
      have hr4 := reader_end hr3 hcore3 F4'
      obtain ⟨x', hx'⟩ : ∃ x' : Locals, x' = { x with
          nSelectors := n32 (closed u).selectorMtf.toList.length, t := n32 0,
          i := n32 (closed u).selectorMtf.toList.length } := ⟨_, rfl⟩
      rw [← hx', ← xs] at run4
      have en : (finished (closed u)).nSelectors = min u.nSelectors 18002 := rfl
      have es : (finished (closed u)).selector =
          (mtfRun u.nGroups (closed u).selectorMtf.toList).2 := undoMtf_eq _ _
      obtain ⟨_, msize, mlt⟩ := mtfRun_spec u.nGroups (closed u).selectorMtf.toList hl
      have both : ∀ o bs, At m2 L.db (L.d + o) bs → o + bs.length ≤ 7884 →
          At m4 L.db (L.d + o) bs := fun o bs ha h1 =>
        keep_end F4' hcore3.pd (keep_end F3' hf'.core.pd ha (by omega) (by omega)
          (Or.inl (by omega))) (by omega) (by omega) (Or.inl (by omega))
      refine ⟨k + 1 + c3 + 1 + c4, by omega, labelBlock L x' .coding1, m4, go2.trans run4,
        F03.trans (endOwn F4'), g, x', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact
          { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
            inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
            noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
            origPtrRead := fun _ b => absurd b (by decide),
            origPtr := fun _ _ => I.origPtr (by decide) (by decide),
            map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
            used := fun _ _ => I.used (by decide) (by decide),
            nGroups := fun _ _ => I.nGroups (by decide) (by decide),
            nSelectorsRead := fun a => absurd a (by decide),
            nSelectors := fun _ _ => by rw [en]; omega,
            selectorMtf := fun a => absurd a (by decide),
            selector := fun _ _ => by
              rw [es, en]
              refine ⟨by rw [msize, hlen], fun k hk => mlt k (by omega)⟩,
            coding := fun _ _ => ⟨show 0 < u.nGroups by omega, rfl,
              fun t ht => absurd (show t < 0 from ht) (by omega)⟩,
            row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
            run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
            finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
      · refine ⟨hcore4.congr rfl rfl rfl rfl rfl,
          Straight.reader_congr hr4 rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
        subst hx'
        exact
          { allocator := fun a => absurd a (by decide),
            level := fun _ => both _ _ (B.level (by decide)) (by rw [enc32_length]; omega),
            blockCrc := fun _ _ => both _ _ (B.blockCrc (by decide) (by decide))
              (by rw [enc32_length]; omega),
            randomised := fun _ _ => both _ _ (B.randomised (by decide) (by decide))
              (by simp only [List.length_singleton]; omega),
            origPtr := fun _ _ => both _ _ (B.origPtr (by decide) (by decide))
              (by rw [enc32_length]; omega),
            combinedCrc := fun a => absurd a (by decide), map1 := fun a => absurd a (by decide),
            map2 := fun a => absurd a (by decide),
            seqToUnseq := fun _ _ j hj => by
              have hj' : j < u.usedBytes.size := hj
              have := (I.used (by decide) (by decide)).2.1
              have h3 := keep_end F3' hf'.core.pd (B.seqToUnseq (by decide) (by decide) j hj)
                (by omega) (by simp only [List.length_singleton]; omega)
                (Or.inl (by simp only [List.length_singleton]; omega))
              exact keep_end F4' hcore3.pd h3 (by omega)
                (by simp only [List.length_singleton]; omega)
                (Or.inl (by simp only [List.length_singleton]; omega)),
            nInUse := fun _ _ => ⟨both _ _ (B.nInUse (by decide) (by decide)).1
              (by rw [enc32_length]; omega), (B.nInUse (by decide) (by decide)).2⟩,
            nGroups := fun _ _ => B.nGroups (by decide) (by decide),
            nSelectors := fun _ _ => by
              show n32 (closed u).selectorMtf.toList.length =
                BitVec.ofNat 32 (finished (closed u)).nSelectors
              rw [en, hlen],
            selectorMtf := fun a => absurd a (by decide),
            selector := fun _ _ j hj => by
              rw [es] at hj ⊢
              exact hsel j (by omega),
            coding := fun _ _ => ⟨rfl, fun _ => #[],
              { size := fun t ht => absurd (show t < 0 from ht) (by omega),
                range := fun t ht => absurd (show t < 0 from ht) (by omega),
                table := fun t ht => absurd (show t < 0 from ht) (by omega),
                bytes := fun t ht => absurd (show t < 0 from ht) (by omega) }⟩,
            row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
            run := fun a => absurd a (by decide), zvec := fun a => absurd a (by decide) }

end Selector3

end Bzip2.Bridge.Fn.BZ2_decompress
