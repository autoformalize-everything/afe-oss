import fn.BZ2_decompress.StateCoding2

/-!
# The arms with no loop of their own: `selector1`, `selector2`, `coding1`, `coding3`

Each reads one field (`decompress.c:287`, `289`, `324`, `330`), tests it and goes on at the next
label or returns `BZ_DATA_ERROR`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Decompress.Huffman (Tables createDecodeTables)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

namespace Straight

/-! ## The loops of `GET_BITS` -/

theorem selector1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 3)
      (.g0 (.bb2057 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm x.alphaSize x.j x.i))
      (.g0 (.bb2061 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.alphaSize x.j x.i))
      (.g0 (.bb2072 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm x.alphaSize x.j x.i))
      (.g0 (.bb2079 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm x.alphaSize x.j x.i))
      (.g0 (.bb2114 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm x.alphaSize x.j x.i))
      (.g0 (.bb2120 L.dp L.pp x.t x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm x.alphaSize x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem selector2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 15)
      (.g0 (.bb2129 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2133 L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es
        x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nGroups
        x.alphaSize x.j x.i))
      (.g0 (.bb2144 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2151 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2186 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.nGroups x.alphaSize x.j x.i))
      (.g0 (.bb2192 L.dp L.pp x.t x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
        x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        x.nGroups x.alphaSize x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem coding1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 5)
      (.g1 (.bb2335 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2339 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.nSelectors x.nGroups
        x.alphaSize x.t x.j))
      (.g1 (.bb2350 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2357 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2392 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2398 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem coding3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 1)
      (.g1 (.bb2483 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2487 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2499 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2506 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2541 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (.g1 (.bb2547 L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.zt
        x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm x.curr x.nSelectors x.nGroups
        x.alphaSize x.t x.j x.i))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## What the four arms share -/

/-- `GET_BITS` of the label `pc` (`decompress.c:43-65`): with `nn` bits `v`, the run is at the
taking block, which goes on as `K v` on a memory that holds the state after them; without, it is
at the exit for want of input. -/
theorem read_run {E : Env} {pc : Pc} {L : Layout} {g : Ghost} {x : Locals} {s : PState} {m : Mem}
    {head take check refill hi latch : Label} {nn : Nat} {mask : BitVec 32}
    {K : Bits 32 → M (Step Label (Bits 32))}
    (hset : step E (labelBlock L x pc) = gbSet L.dp (pcCode pc) head)
    (sh : GbLoop (step E) L.dp (BitVec.ofNat 32 nn) head take check refill hi latch
        (exitBlock L x 0))
    (htake : step E take = gbTake L.dp (BitVec.ofNat 32 nn) mask K)
    (hmask : mask = ((1 : BitVec 32) <<< nn) - 1) (hn : nn ≤ 24)
    (hinv : Inv pc s) (hrep : Rep L g pc x s m)
        (f : PState) (hf : f = fill { s with pc := pc } nn) :
    ∃ k ≤ 5 * ((nn + 7) / 8) + 3,
      (nn ≤ f.bsLive ∧ (gbValue f nn).toNat < 2 ^ nn ∧ ∃ m1 m2,
        (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
          (Step.run (step E) fuel take).run m1) ∧
        (step E take).run m1 =
          (K (Bits.ofBitVec (BitVec.ofNat 32 (gbValue f nn).toNat))).run m2 ∧
        Filled L g pc x s (gbDrop f nn) m m2) ∨
      (¬ nn ≤ f.bsLive ∧ ∃ m',
        (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
          (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
        Filled L g pc x s f m m') := by
  subst hf
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hset sh hinv hrep hn
  refine ⟨k, hk, ?_⟩
  by_cases h : nn ≤ (fill { s with pc := pc } nn).bsLive
  · have hbl : (fill { s with pc := pc } nn).bsLive < 32 := hf.inv.bsLive
    obtain ⟨m'', F, hc, hr, ht⟩ := gbTake_run (L := L) (g := g) (mask := mask) K
      _ m' hf.core hf.reader hbl h hn hmask
    refine Or.inl ⟨h, gbValue_lt _ nn hn (by omega), m', m'',
      fun fuel => by rw [run, ite_eq_left h], ?_, hf.take F hc hr⟩
    rw [htake, ht]
    simp
  · exact Or.inr ⟨h, m', fun fuel => by rw [run, ite_eq_right h], hf⟩

/-- The Oracle's side of an arm that starts with `getBits`. -/
theorem armF_read {pc : Pc} {nn : Nat} {k : UInt32 → OM Pc} (h : armF pc = Next.label <$> arm pc)
    (e : arm pc = getBits pc nn >>= k) (s : PState) :
    (armF pc).run.run s =
      if nn ≤ (fill { s with pc := pc } nn).bsLive then
        (Next.label <$> k (gbValue (fill { s with pc := pc } nn) nn) : OM Next).run.run
          (gbDrop (fill { s with pc := pc } nn) nn)
      else (.error .needInput, fill { s with pc := pc } nn) := by
  rw [h, e, map_bind, run_getBits_bind]

theorem slt_nat (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) :=
  Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 a b ha hb

theorem or_ofBool (a b : Bool) :
    (Bits.ofBool a ||| Bits.ofBool b) = Bits.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- `Reader` reads the reader's fields, and through `Input` which arrays there are. -/
theorem reader_congr {L g s f m} (h : Reader L g s m) (h1 : f.bsBuff = s.bsBuff)
    (h2 : f.bsLive = s.bsLive) (h3 : f.pos = s.pos) (h4 : f.inEnd = s.inEnd) (h5 : f.inp = s.inp)
    (h6 : f.hasTt = s.hasTt) (h7 : f.hasLl16 = s.hasLl16) (h8 : f.hasLl4 = s.hasLl4)
    (h9 : f.blockSize100k = s.blockSize100k) : Reader L g f m := by
  have e : WorkBytes L f = WorkBytes L s := by
    unfold WorkBytes cap
    rw [h6, h7, h8, h9]
  refine ⟨h1 ▸ h.buff, h2 ▸ h.live, by rw [h3, h4]; exact h.availIn, h3 ▸ h.totalLo,
    h3 ▸ h.totalHi, by rw [h3, h4]; exact h.cursor, fun l => ?_⟩
  have i := h.input (by omega)
  exact ⟨h4 ▸ i.obj, by rw [h3, h4, h5]; exact i.bytes, by rw [h3, h4]; exact i.d,
    by rw [h3, h4]; exact i.s_, by rw [h3, h4, e]; exact i.work⟩

/-! ## `selector1` (`decompress.c:287-288`) -/

/-- **`ArmSpec` for `selector1`**: `nGroups` is read and must be 2 to 6. -/
theorem armSpec_selector1 (E : Env) : ArmSpec E .selector1 20 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.selector1 } 3 := ⟨_, rfl⟩
  have harm := armF_read (pc := .selector1) (nn := 3) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := read_run (E := E) (pc := .selector1) (L := L) (g := g) (x := x)
    (nn := 3) (mask := 7)
    (K := fun w => do
      if (← ((Bits.slt w (Bits.ofBitVec (2 : BitVec 32))) |||
          (Bits.slt (Bits.ofBitVec (6 : BitVec 32)) w)).branch) then
        pure (.jump (exitBlock L { x with nGroups := w } (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L { x with nGroups := w } .selector2)))
    rfl (selector1_loop E L x) rfl (by decide) (by omega) hinv hrep f hf
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  rcases hcase with ⟨h, hlt, m1, m2, run, htake, hf'⟩ | ⟨h, m', run, hf'⟩
  swap
  · refine ⟨k, by omega, _, m', run, own hf'.frame, ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 3 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 3 := ⟨_, rfl⟩
  rw [← hv] at htake hlt
  rw [← hu] at hf'
  rw [harm, ite_eq_left h, ← hv, ← hu]
  obtain ⟨n, hn⟩ : ∃ n, n = v.toNat := ⟨_, rfl⟩
  rw [← hn] at htake hlt
  have hn8 : n < 8 := hlt
  have c1 : BitVec.slt (BitVec.ofNat 32 n) 2 = decide (n < 2) := slt_nat n 2 (by omega) (by omega)
  have c2 : BitVec.slt 6 (BitVec.ofNat 32 n) = decide (6 < n) := slt_nat 6 n (by omega) (by omega)
  simp only [run_bind, Bits.slt_ofBitVec, c1, c2, or_ofBool, Bits.run_branch,
    ] at htake
  have d1 : decide (v < 2) = decide (n < 2) := by
    rw [hn]; exact decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have d2 : decide (v > 6) = decide (6 < n) := by
    rw [hn]; exact decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have ho : (Next.label <$> (do
        if v < 2 || v > 6 then Machine.stop .dataError
        modify fun m => { m with nGroups := v.toNat }
        pure Pc.selector2) : OM Next).run.run u =
      if (decide (n < 2) || decide (6 < n)) = true then (.error .dataError, u)
      else (.ok (.label .selector2), { u with nGroups := n }) := by
    rw [← d1, ← d2, hn]
    cases decide (v < 2) || decide (v > 6) <;> rfl
  rw [ho]
  cases hc : decide (n < 2) || decide (6 < n)
  case true =>
    rw [hc] at htake
    simp only [↓reduceIte, run_pure] at htake
    rw [ite_eq_left (rfl : true = true)]
    refine ⟨k + 1, by omega, _, m2, fun fuel => ?_, own hf'.frame,
      { x with nGroups := Bits.ofBitVec (BitVec.ofNat 32 n) }, rfl,
      hf'.failed.congr rfl rfl rfl rfl⟩
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, run_step_succ, htake]
    rfl
  case false =>
    rw [hc] at htake
    simp only [Bool.false_eq_true, ↓reduceIte, run_pure] at htake
    rw [ite_eq_right Bool.false_ne_true]
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hc
    have I := hf'.inv
    refine ⟨k + 1, by omega,
      labelBlock L { x with nGroups := Bits.ofBitVec (BitVec.ofNat 32 n) } .selector2, m2,
      fun fuel => ?_, own hf'.frame, g, { x with nGroups := Bits.ofBitVec (BitVec.ofNat 32 n) },
      rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, run_step_succ, htake]
    · exact
        { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
          inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
          noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
          origPtrRead := fun _ b => absurd b (by decide),
          origPtr := fun _ _ => I.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
          used := fun _ _ => I.used (by decide) (by decide),
          nGroups := fun _ _ => show 2 ≤ n ∧ n ≤ 6 by omega,
          nSelectorsRead := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide),
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
          finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
    · refine ⟨hf'.core.congr rfl rfl rfl rfl rfl,
        reader_congr hf'.reader rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      exact
        { allocator := fun a => absurd a (by decide), level := fun _ => hf'.body.level (by decide),
          blockCrc := fun _ _ => hf'.body.blockCrc (by decide) (by decide),
          randomised := fun _ _ => hf'.body.randomised (by decide) (by decide),
          origPtr := fun _ _ => hf'.body.origPtr (by decide) (by decide),
          combinedCrc := fun a => absurd a (by decide), map1 := fun a => absurd a (by decide),
          map2 := fun a => absurd a (by decide),
          seqToUnseq := fun _ _ => hf'.body.seqToUnseq (by decide) (by decide),
          nInUse := fun _ _ => hf'.body.nInUse (by decide) (by decide),
          nGroups := fun _ _ => rfl, nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }

/-! ## `selector2` (`decompress.c:289-290`) -/

/-- **`ArmSpec` for `selector2`**: `nSelectors` is read and must not be 0. -/
theorem armSpec_selector2 (E : Env) : ArmSpec E .selector2 30 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.selector2 } 15 := ⟨_, rfl⟩
  have harm := armF_read (pc := .selector2) (nn := 15) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := read_run (E := E) (pc := .selector2) (L := L) (g := g) (x := x)
    (nn := 15) (mask := 32767)
    (K := fun w => do
      if (← (Bits.slt w (Bits.ofBitVec (1 : BitVec 32))).branch) then
        pure (.jump (exitBlock L { x with nSelectors := w } (BitVec.ofInt 32 (-4))))
      else pure (.jump (.g0 (.bb2197 w x.nGroups x.alphaSize x.j
        (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
        x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
        x.gBase x.gPerm))))
    rfl (selector2_loop E L x) rfl (by decide) (by omega) hinv hrep f hf
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  rcases hcase with ⟨h, hlt, m1, m2, run, htake, hf'⟩ | ⟨h, m', run, hf'⟩
  swap
  · refine ⟨k, by omega, _, m', run, own hf'.frame, ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 15 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 15 := ⟨_, rfl⟩
  rw [← hv] at htake hlt
  rw [← hu] at hf'
  rw [harm, ite_eq_left h, ← hv, ← hu]
  obtain ⟨n, hn⟩ : ∃ n, n = v.toNat := ⟨_, rfl⟩
  rw [← hn] at htake hlt
  have hn8 : n < 32768 := hlt
  have c1 : BitVec.slt (BitVec.ofNat 32 n) 1 = decide (n < 1) := slt_nat n 1 (by omega) (by omega)
  simp only [run_bind, Bits.slt_ofBitVec, c1, Bits.run_branch] at htake
  have d1 : decide (v < 1) = decide (n < 1) := by
    rw [hn]; exact decide_eq_decide.mpr UInt32.lt_iff_toNat_lt
  have ho : (Next.label <$> (do
        if v < 1 then Machine.stop .dataError
        modify fun m => { m with nSelectors := v.toNat, i := 0, j := 0, selectorMtf := #[] }
        pure Pc.selector3) : OM Next).run.run u =
      if decide (n < 1) = true then (.error .dataError, u)
      else (.ok (.label .selector3),
        { u with nSelectors := n, i := 0, j := 0, selectorMtf := #[] }) := by
    rw [← d1, hn]
    by_cases c : v < 1 <;> simp only [c, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> rfl
  rw [ho]
  cases hc : decide (n < 1)
  case true =>
    rw [hc] at htake
    simp only [↓reduceIte, run_pure] at htake
    rw [ite_eq_left (rfl : true = true)]
    refine ⟨k + 1, by omega, _, m2, fun fuel => ?_, own hf'.frame,
      { x with nSelectors := Bits.ofBitVec (BitVec.ofNat 32 n) }, rfl,
      hf'.failed.congr rfl rfl rfl rfl⟩
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, run_step_succ, htake]
    rfl
  case false =>
    rw [hc] at htake
    simp only [Bool.false_eq_true, ↓reduceIte, run_pure] at htake
    rw [ite_eq_right Bool.false_ne_true]
    rw [decide_eq_false_iff_not] at hc
    obtain ⟨x', hx⟩ : ∃ x' : Locals, x' = { x with
        nSelectors := Bits.ofBitVec (BitVec.ofNat 32 n), i := Bits.ofBitVec (BitVec.ofNat 32 0),
        j := Bits.ofBitVec (BitVec.ofNat 32 0) } := ⟨_, rfl⟩
    have b1 : (step E (.g0 (.bb2197 (Bits.ofBitVec (BitVec.ofNat 32 n)) x.nGroups x.alphaSize x.j
          (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB x.groupNo x.groupPos x.nextSym
          x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
          x.gBase x.gPerm))).run m2 = .ok (.jump
        (.g0 (.bb2200 (Bits.ofBitVec (BitVec.ofNat 32 n)) x.nGroups x.alphaSize
          (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB
          x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
          x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m2) := by
      have c : BitVec.slt 0 (BitVec.ofNat 32 n) = true := by
        rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl, slt_nat 0 n (by omega) (by omega)]
        exact decide_eq_true (by omega)
      show (bb2197 E _ _ _ _ _ L.dp L.pp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m2 = _
      unfold bb2197
      simp only [run_bind, Bits.slt_ofBitVec, c, Bits.run_branch, ↓reduceIte]
      rfl
    have b2 : (step E (.g0 (.bb2200 (Bits.ofBitVec (BitVec.ofNat 32 n)) x.nGroups x.alphaSize
          (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.t x.EOB
          x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
          x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m2 =
        .ok (.jump (labelBlock L x' .selector3), m2) := by
      subst hx
      rfl
    have I := hf'.inv
    have G := I.nGroups (by decide) (by decide)
    refine ⟨k + 3, by omega, labelBlock L x' .selector3, m2,
      fun fuel => ?_, own hf'.frame, g, x', rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [show fuel + (k + 3) = fuel + 1 + 1 + 1 + k by omega, run, run_step_succ, htake]
      dsimp only
      rw [run_step_succ, b1]
      dsimp only
      rw [run_step_succ, b2]
    · exact
        { pos_le := I.pos_le, inEnd_le := I.inEnd_le, avail := I.avail, bsLive := I.bsLive,
          inUse16_size := I.inUse16_size, level := fun _ => I.level (by decide),
          noArrays := fun a => absurd a (by decide), arrays := fun _ => I.arrays (by decide),
          origPtrRead := fun _ b => absurd b (by decide),
          origPtr := fun _ _ => I.origPtr (by decide) (by decide),
          map1 := fun a => absurd a (by decide), map2 := fun a => absurd a (by decide),
          used := fun _ _ => I.used (by decide) (by decide),
          nGroups := fun _ _ => I.nGroups (by decide) (by decide),
          nSelectorsRead := fun _ => show 1 ≤ n ∧ n < 2 ^ 15 by omega,
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun _ =>
            ⟨show 0 < n by omega, show 0 < u.nGroups by omega, show 0 = min 0 18002 by omega,
              fun k hk => absurd (show k < 0 from hk) (by omega)⟩,
          selector := fun a => absurd a (by decide), coding := fun a => absurd a (by decide),
          row := fun a => absurd a (by decide), symbols := fun a => absurd a (by decide),
          run := fun a => absurd a (by decide), first := fun a => absurd a (by decide),
          finish := fun h => (by cases h), further := fun a => absurd a (by decide) }
    · refine ⟨hf'.core.congr rfl rfl rfl rfl rfl,
        reader_congr hf'.reader rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      subst hx
      exact
        { allocator := fun a => absurd a (by decide), level := fun _ => hf'.body.level (by decide),
          blockCrc := fun _ _ => hf'.body.blockCrc (by decide) (by decide),
          randomised := fun _ _ => hf'.body.randomised (by decide) (by decide),
          origPtr := fun _ _ => hf'.body.origPtr (by decide) (by decide),
          combinedCrc := fun a => absurd a (by decide), map1 := fun a => absurd a (by decide),
          map2 := fun a => absurd a (by decide),
          seqToUnseq := fun _ _ => hf'.body.seqToUnseq (by decide) (by decide),
          nInUse := fun _ _ => hf'.body.nInUse (by decide) (by decide),
          nGroups := fun _ _ => hf'.body.nGroups (by decide) (by decide),
              nSelectors := fun _ _ => rfl,
          selectorMtf := fun _ => ⟨rfl, rfl, fun k hk => absurd (show k < 0 from hk) (by omega)⟩,
          selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }

/-! ## The code lengths: `coding1` and `coding3` (`decompress.c:324-331`) -/

/-- The block of the test `curr < 1 || curr > 20` (`decompress.c:327`). -/
def checkBlock (L : Layout) (x : Locals) (c : Bits 32) : Label :=
  .g1 (.bb2403 c x.nSelectors x.nGroups x.alphaSize x.t x.j x.i L.dp x.EOB x.groupNo x.groupPos
    x.nextSym x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
    x.gPerm)

theorem check_run (E : Env) (L : Layout) (x : Locals) (c : Nat) (hc : c < 2 ^ 31) (m : Mem) :
    (step E (checkBlock L x (Bits.ofBitVec (BitVec.ofNat 32 c)))).run m =
      .ok (.jump (if c < 1 ∨ 20 < c then
        exitBlock L { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) } (BitVec.ofInt 32 (-4))
        else labelBlock L { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) } .coding2), m) := by
  have c1 : BitVec.slt (BitVec.ofNat 32 c) 1 = decide (c < 1) := slt_nat c 1 hc (by omega)
  have c2 : BitVec.slt 20 (BitVec.ofNat 32 c) = decide (20 < c) := slt_nat 20 c (by omega) hc
  show (bb2403 E _ _ _ _ _ _ _ L.dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m = _
  unfold bb2403
  simp only [run_bind, Bits.slt_ofBitVec, c1, c2, or_ofBool, Bits.run_branch,
    ]
  by_cases h : c < 1 ∨ 20 < c
  · have e : (decide (c < 1) || decide (20 < c)) = true := by simpa using h
    rw [ite_eq_left h, e]
    rfl
  · have e : (decide (c < 1) || decide (20 < c)) = false := by simpa using h
    rw [ite_eq_right h, e]
    rfl

/-- `codingCheck` on the Oracle's side. -/
theorem codingCheck_run (a : PState) :
    (Next.label <$> codingCheck : OM Next).run.run a =
      if a.curr < 1 ∨ 20 < a.curr then (.error .dataError, a)
      else (.ok (.label .coding2), a) := by
  have e : (Next.label <$> codingCheck : OM Next).run.run a =
      (Next.label <$> (if (decide (a.curr < 1) || decide (20 < a.curr)) then
        Machine.stop .dataError else pure Pc.coding2) : OM Next).run.run a := rfl
  rw [e]
  by_cases h : a.curr < 1 ∨ 20 < a.curr
  · have c : (decide (a.curr < 1) || decide (20 < a.curr)) = true := by simpa using h
    rw [ite_eq_left h, c]
    rfl
  · have c : (decide (a.curr < 1) || decide (20 < a.curr)) = false := by simpa using h
    rw [ite_eq_right h, c]
    rfl

/-- `Inv` from one of the labels of the code lengths to another. -/
theorem inv_lengths {p q : Pc} {u : PState} (h : Inv p u) (hp : 23 ≤ idx p) (hp' : idx p ≤ 25)
    (hq : 23 ≤ idx q) (hq' : idx q ≤ 25) (row : Array UInt8) (i curr : Nat)
    (hr : 24 ≤ idx q → i < u.usedBytes.size + 2 ∧ row.size = i ∧
      (∀ k < i, 1 ≤ row[k]!.toNat ∧ row[k]!.toNat ≤ 20) ∧ 1 ≤ curr ∧ curr ≤ 20) :
    Inv q { u with row := row, i := i, curr := curr } :=
  { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
    inUse16_size := h.inUse16_size, level := fun _ => h.level (by omega),
    noArrays := fun a => absurd a (by omega), arrays := fun _ => h.arrays (by omega),
    origPtrRead := fun _ b => absurd b (by omega),
    origPtr := fun _ _ => h.origPtr (by omega) (by omega),
    map1 := fun a => absurd a (by omega), map2 := fun a => absurd a (by omega),
    used := fun _ _ => h.used (by omega) (by omega),
    nGroups := fun _ _ => h.nGroups (by omega) (by omega),
    nSelectorsRead := fun a => absurd a (by omega),
    nSelectors := fun _ _ => h.nSelectors (by omega) (by omega),
    selectorMtf := fun a => absurd a (by omega),
    selector := fun _ _ => h.selector (by omega) (by omega),
    coding := fun _ _ => h.coding (by omega) (by omega), row := fun a _ => hr a,
    symbols := fun a => absurd a (by omega), run := fun a => absurd a (by omega),
    first := fun a => absurd a (by omega), finish := fun h => (by cases h),
    further := fun a => absurd a (by omega) }

/-- `Body` from one of the labels of the code lengths to another, on the same memory. -/
theorem body_lengths {L : Layout} {g : Ghost} {p q : Pc} {x x' : Locals} {u : PState} {m : Mem}
    (h : Body L g p x u m) (hp : 23 ≤ idx p) (hp' : idx p ≤ 25)
    (hq : 23 ≤ idx q) (hq' : idx q ≤ 25) (row : Array UInt8) (i curr : Nat)
    (ha : x'.alphaSize = x.alphaSize) (hg : x'.nGroups = x.nGroups)
    (hs : x'.nSelectors = x.nSelectors) (ht : x'.t = x.t)
    (hr : 24 ≤ idx q → x'.i = BitVec.ofNat 32 i ∧ x'.curr = BitVec.ofNat 32 curr ∧
      ∀ k < i, At m L.db (L.d + 43888 + 258 * u.t + k) [.val row[k]!.toBitVec]) :
    Body L g q x' { u with row := row, i := i, curr := curr } m := by
  have n := h.nInUse (by omega) (by omega)
  have c := h.coding (by omega) (by omega)
  obtain ⟨xt, rows, R⟩ := c
  exact
    { allocator := fun a => absurd a (by omega), level := fun _ => h.level (by omega),
      blockCrc := fun _ _ => h.blockCrc (by omega) (by omega),
      randomised := fun _ _ => h.randomised (by omega) (by omega),
      origPtr := fun _ _ => h.origPtr (by omega) (by omega),
      combinedCrc := fun a => absurd a (by omega), map1 := fun a => absurd a (by omega),
      map2 := fun a => absurd a (by omega),
      seqToUnseq := fun _ _ => h.seqToUnseq (by omega) (by omega),
      nInUse := fun _ _ => ⟨n.1, ha.trans n.2⟩,
      nGroups := fun _ _ => hg.trans (h.nGroups (by omega) (by omega)),
      nSelectors := fun _ _ => hs.trans (h.nSelectors (by omega) (by omega)),
      selectorMtf := fun a => absurd a (by omega),
      selector := fun _ _ => h.selector (by omega) (by omega),
      coding := fun _ _ => ⟨ht.trans xt, rows, ⟨R.size, R.range, R.table, R.bytes⟩⟩,
      row := fun a _ => hr a, symbols := fun a => absurd a (by omega),
      run := fun a => absurd a (by omega), zvec := fun a => absurd a (by omega) }

/-- **`ArmSpec` for `coding1`**: the first length of a group, five bits. -/
theorem armSpec_coding1 (E : Env) : ArmSpec E .coding1 20 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.coding1 } 5 := ⟨_, rfl⟩
  have harm := armF_read (pc := .coding1) (nn := 5) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := read_run (E := E) (pc := .coding1) (L := L) (g := g) (x := x)
    (nn := 5) (mask := 31)
    (K := fun w => pure (.jump (.g1 (.bb2400 w x.nSelectors x.nGroups x.alphaSize x.t x.j
      (Bits.ofBitVec (0 : BitVec 32)) L.dp x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))))
    rfl (coding1_loop E L x) rfl (by decide) (by omega) hinv hrep f hf
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  rcases hcase with ⟨h, hlt, m1, m2, run, htake, hf'⟩ | ⟨h, m', run, hf'⟩
  swap
  · refine ⟨k, by omega, _, m', run, own hf'.frame, ?_⟩
    rw [harm, ite_eq_right h]
    exact post_needInput hf'
  obtain ⟨v, hv⟩ : ∃ v, v = gbValue f 5 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gbDrop f 5 := ⟨_, rfl⟩
  rw [← hv] at htake hlt
  rw [← hu] at hf'
  rw [harm, ite_eq_left h, ← hv, ← hu]
  obtain ⟨n, hn⟩ : ∃ n, n = v.toNat := ⟨_, rfl⟩
  rw [← hn] at htake hlt
  have hn32 : n < 32 := hlt
  have ho : (Next.label <$> (do
        modify fun m => { m with curr := v.toNat, i := 0, row := #[] }
        codingCheck) : OM Next).run.run u =
      if n < 1 ∨ 20 < n then (.error .dataError, { u with row := #[], i := 0, curr := n })
      else (.ok (.label .coding2), { u with row := #[], i := 0, curr := n }) := by
    rw [hn]
    exact codingCheck_run { u with row := #[], i := 0, curr := v.toNat }
  rw [ho]
  have I := hf'.inv
  have U := (I.used (by decide) (by decide)).1
  have xa := (hf'.body.nInUse (by decide) (by decide)).2
  have U2 := (I.used (by decide) (by decide)).2.1
  obtain ⟨x0, hx0⟩ : ∃ x0 : Locals, x0 = { x with i := Bits.ofBitVec (BitVec.ofNat 32 0) } :=
    ⟨_, rfl⟩
  have b1 : (step E (.g1 (.bb2400 (Bits.ofBitVec (BitVec.ofNat 32 n)) x.nSelectors x.nGroups
      x.alphaSize x.t x.j (Bits.ofBitVec (0 : BitVec 32)) L.dp x.EOB x.groupNo x.groupPos x.nextSym
      x.nblockMAX x.nblock x.es x.N x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
      x.gPerm))).run m2 =
      .ok (.jump (checkBlock L x0 (Bits.ofBitVec (BitVec.ofNat 32 n))), m2) := by
    have c : BitVec.slt 0 x0.alphaSize.val = true := by
      subst hx0
      rw [show x.alphaSize = Bits.ofBitVec (BitVec.ofNat 32 (u.usedBytes.size + 2)) from xa]
      show BitVec.slt (BitVec.ofNat 32 0) (BitVec.ofNat 32 (u.usedBytes.size + 2)) = true
      rw [slt_nat 0 _ (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have c' : (Bits.slt (Bits.ofBitVec (0 : BitVec 32)) x.alphaSize) = Bits.ofBool true := by
      rw [show x.alphaSize = Bits.ofBitVec (BitVec.ofNat 32 (u.usedBytes.size + 2)) from xa,
        Bits.slt_ofBitVec, show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        slt_nat 0 _ (by omega) (by omega), decide_eq_true (by omega)]
    subst hx0
    show (bb2400 E _ _ _ _ _ _ _ L.dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run m2 = _
    unfold bb2400
    simp only [run_bind, c', Bits.run_branch, ↓reduceIte]
    rfl
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 3)) (labelBlock L x .coding1)).run m =
      (Step.run (step E) fuel (if n < 1 ∨ 20 < n then
        exitBlock L { x0 with curr := Bits.ofBitVec (BitVec.ofNat 32 n) } (BitVec.ofInt 32 (-4))
        else labelBlock L { x0 with curr := Bits.ofBitVec (BitVec.ofNat 32 n) } .coding2
            )).run m2 := by
    intro fuel
    rw [show fuel + (k + 3) = fuel + 1 + 1 + 1 + k by omega, run, run_step_succ, htake]
    simp only [run_pure]
    rw [run_step_succ, b1]
    dsimp only
    rw [run_step_succ, check_run E L x0 n (by omega)]
  by_cases c : n < 1 ∨ 20 < n
  · rw [ite_eq_left c] at go ⊢
    exact ⟨k + 3, by omega, _, m2, go, own hf'.frame,
      { x0 with curr := Bits.ofBitVec (BitVec.ofNat 32 n) }, rfl,
      hf'.failed.congr rfl rfl rfl rfl⟩
  · rw [ite_eq_right c] at go ⊢
    refine ⟨k + 3, by omega, _, m2, go, own hf'.frame, g,
      { x0 with curr := Bits.ofBitVec (BitVec.ofNat 32 n) }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact inv_lengths I (by decide) (by decide) (by decide) (by decide) #[] 0 n
        (fun _ => ⟨by omega, rfl, fun k hk => absurd hk (by omega), by omega, by omega⟩)
    · refine ⟨hf'.core.congr rfl rfl rfl rfl rfl,
        reader_congr hf'.reader rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      subst hx0
      exact body_lengths hf'.body (by decide) (by decide) (by decide) (by decide) #[] 0 n
        rfl rfl rfl rfl (fun _ => ⟨rfl, rfl, fun k hk => absurd hk (by omega)⟩)

/-- **`ArmSpec` for `coding3`**: the bit that says whether the length goes up or down. -/
theorem armSpec_coding3 (E : Env) : ArmSpec E .coding3 20 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨f, hf⟩ : ∃ f, f = fill { s with pc := Pc.coding3 } 1 := ⟨_, rfl⟩
  have harm := armF_read (pc := .coding3) (nn := 1) rfl (by rfl) s
  rw [← hf] at harm
  obtain ⟨k, hk, hcase⟩ := read_run (E := E) (pc := .coding3) (L := L) (g := g) (x := x)
    (nn := 1) (mask := 1)
    (K := fun w => do
      let up := Bits.eq ((w.setWidth 8).setWidth 32) (Bits.ofBitVec (0 : BitVec 32))
      let inc ← add true false x.curr (Bits.ofBitVec (1 : BitVec 32))
      let dec ← add true false x.curr (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
      let c ← Bits.select up inc dec
      pure (.jump (checkBlock L x c)))
    rfl (coding3_loop E L x) rfl (by decide) (by omega) hinv hrep f hf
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
  rw [harm, ite_eq_left h, ← hv, ← hu]
  have I := hf'.inv
  obtain ⟨hil, hrs, hrr, hc1, hc20⟩ := I.row (by decide) (by decide)
  obtain ⟨xi, xc, xrow⟩ := hf'.body.row (by decide) (by decide)
  obtain ⟨c, hc⟩ : ∃ c, c = if (v == 0) = true then u.curr + 1 else u.curr - 1 := ⟨_, rfl⟩
  have hc21 : c ≤ 21 := by rw [hc]; split <;> omega
  have ho : (Next.label <$> (do
        modify fun m => { m with curr := if v == 0 then m.curr + 1 else m.curr - 1 }
        codingCheck) : OM Next).run.run u =
      if c < 1 ∨ 20 < c then (.error .dataError, { u with row := u.row, i := u.i, curr := c })
      else (.ok (.label .coding2), { u with row := u.row, i := u.i, curr := c }) := by
    rw [hc]
    exact codingCheck_run
      { u with curr := if (v == 0) = true then u.curr + 1 else u.curr - 1 }
  rw [ho]
  have bit := Coding2.bit_zero v (by omega)
  rw [show BitVec.ofNat 32 v.toNat = v.toBitVec by simp] at htake
  have xc' : x.curr = Coding2.n32 u.curr := xc
  rw [xc'] at htake
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, bit,
    Coding2.add_one u.curr (by omega), Coding2.add_neg_one u.curr (by omega) (by omega),
    Bits.run_select, run_pure] at htake
  have pick : (if (v == 0) = true then BitVec.ofNat 32 (u.curr + 1)
      else BitVec.ofNat 32 (u.curr - 1)) = BitVec.ofNat 32 c := by
    rw [hc]
    cases v == 0 <;> rfl
  rw [pick, ← xc'] at htake
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 2)) (labelBlock L x .coding3)).run m =
      (Step.run (step E) fuel (if c < 1 ∨ 20 < c then
        exitBlock L { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) } (BitVec.ofInt 32 (-4))
        else labelBlock L { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) } .coding2
            )).run m2 := by
    intro fuel
    rw [show fuel + (k + 2) = fuel + 1 + 1 + k by omega, run, run_step_succ, htake]
    dsimp only
    rw [run_step_succ, check_run E L x c (by omega)]
  by_cases d : c < 1 ∨ 20 < c
  · rw [ite_eq_left d] at go ⊢
    exact ⟨k + 2, by omega, _, m2, go, own hf'.frame,
      { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) }, rfl,
      hf'.failed.congr rfl rfl rfl rfl⟩
  · rw [ite_eq_right d] at go ⊢
    refine ⟨k + 2, by omega, _, m2, go, own hf'.frame, g,
      { x with curr := Bits.ofBitVec (BitVec.ofNat 32 c) }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact inv_lengths I (by decide) (by decide) (by decide) (by decide) u.row u.i c
        (fun _ => ⟨hil, hrs, hrr, by omega, by omega⟩)
    · refine ⟨hf'.core.congr rfl rfl rfl rfl rfl,
        reader_congr hf'.reader rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_⟩
      exact body_lengths hf'.body (by decide) (by decide) (by decide) (by decide) u.row u.i c
        rfl rfl rfl rfl (fun _ => ⟨xi, rfl, xrow⟩)

end Straight

end Bzip2.Bridge.Fn.BZ2_decompress
