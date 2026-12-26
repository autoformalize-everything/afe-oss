import fn.BZ2_decompress.Header

/-! The block-header discriminator (`decompress.c:222-226`). -/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The end marker follows a block header without changing the parser fields. -/
theorem Inv.blkhdr1End {s : PState} (h : Inv .blkhdr1 s) : Inv .endhdr2 s := by
  refine
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size, level := fun _ => h.level (by decide),
      noArrays := fun a => ?_, arrays := fun _ => h.arrays (by decide),
      origPtrRead := fun a b => ?_, origPtr := fun a b => ?_,
      map1 := fun a => ?_, map2 := fun a => ?_, used := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectorsRead := fun a => ?_,
      nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_,
      row := fun a b => ?_, symbols := fun a b => ?_,
      run := fun a => ?_, first := fun a b => ?_,
      further := fun a => ?_, finish := fun a => by cases a }
  all_goals first | exact absurd a (by decide) | exact absurd b (by decide)

/-- The end marker retains the level and arrays already represented in memory. -/
theorem Body.blkhdr1End {L g x s m} (h : Body L g .blkhdr1 x s m) :
    Body L g .endhdr2 x s m := by
  refine
    { allocator := fun a => ?_, level := fun _ => h.level (by decide),
      blockCrc := fun a b => ?_, randomised := fun a b => ?_,
      origPtr := fun a b => ?_, combinedCrc := fun a => ?_,
      map1 := fun a => ?_, map2 := fun a => ?_,
      seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_,
      selectorMtf := fun a => ?_, selector := fun a b => ?_,
      coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_,
      zvec := fun a => ?_ }
  all_goals first | exact absurd a (by decide) | exact absurd b (by decide)

/-- The byte equality in the lifted discriminator agrees with the Oracle's byte. -/
theorem header_uchar_eq (u : UInt32) (h : u.toNat < 256) (c : Nat) :
    ((u.toBitVec.setWidth 8).setWidth 32 == BitVec.ofNat 32 c) =
      (u == c.toUInt32) := by
  have e : (u.toBitVec.setWidth 8).setWidth 32 = u.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
    omega
  have e' : BitVec.ofNat 32 c = c.toUInt32.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [e, e']
  rfl

/-- The lifted taking block dispatches the end marker or the ordinary block marker.
The second comparison is performed by `bb877`. -/
theorem blkhdr1_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hbl : s.bsLive < 32) (h : 8 ≤ s.bsLive) :
    ∃ m', Frame (GbW L) m m' ∧ Core L g (gbDrop s 8) m' ∧
      Reader L g (gbDrop s 8) m' ∧
      (step E (.g0 (.bb812 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m =
        .ok (.jump
          (if gbValue s 8 == 0x17 then labelBlock L x .endhdr2
           else .g0 (.bb877 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
             x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
             x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
             (Bits.ofBitVec ((gbValue s 8).toBitVec.setWidth 8)))), m') := by
  obtain ⟨m', F, hc', hr', htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (23 : BitVec 32))
      if (← c.branch) then pure (.jump (labelBlock L x .endhdr2))
      else pure (.jump (.g0 (.bb877 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
        x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
        (v.setWidth 8)))))
    s m hc hr hbl h (by decide) (by decide)
  refine ⟨m', F, hc', hr', ?_⟩
  have hb : (step E (.g0 (.bb812 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
      x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.eq ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (23 : BitVec 32))
        if (← c.branch) then pure (.jump (labelBlock L x .endhdr2))
        else pure (.jump (.g0 (.bb877 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
          x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm
          (v.setWidth 8)))))).run m := rfl
  rw [hb, htake]
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.eq_ofBitVec, Bits.run_branch]
  rw [show (23 : BitVec 32) = BitVec.ofNat 32 23 from rfl,
    header_uchar_eq _ (gbValue_lt s 8 (by omega) (by omega)) 23]
  cases gbValue s 8 == 0x17 <;> rfl

/-- The second lifted marker test accepts `0x31` and returns a data error
for every other non-end marker (`decompress.c:224-225`). -/
theorem blkhdr1_marker (E : Env) (L : Layout) (x : Locals) (u : UInt32)
    (hu : u.toNat < 256) :
    (step E (.g0 (.bb877 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock
      x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
      x.gBase x.gPerm (Bits.ofBitVec (u.toBitVec.setWidth 8))))).run =
      fun m => .ok (.jump (if u != 0x31 then
        exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .blkhdr2), m) := by
  funext m
  simp only [step, step0, bb877, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec,
    Bits.run_branch, run_bind, run_pure]
  rw [show (49 : BitVec 32) = BitVec.ofNat 32 49 from rfl,
    header_uchar_ne u hu 49 (by omega),
    show Nat.toUInt32 49 = 0x31 from rfl]
  cases u != 0x31 <;> rfl

/-- The first block marker either starts a block, starts the end header, or
returns a data error (`decompress.c:222-226`). -/
theorem armSpec_blkhdr1 (E : Env) : ArmSpec E .blkhdr1 20 := by
  intro _ L g x s m _ hinv hrep _ _
  obtain ⟨k, hk, m', hf, run⟩ := blkhdr1_bits E L g x s m hinv hrep
  have harm : (armF .blkhdr1).run.run s =
      if 8 ≤ (fill { s with pc := .blkhdr1 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .blkhdr1 } 8) 8 == 0x17 then
          pure Pc.endhdr2 else if gbValue (fill { s with pc := .blkhdr1 } 8) 8 != 0x31 then
          Machine.stop .dataError else pure Pc.blkhdr2) : OM Next).run.run
          (gbDrop (fill { s with pc := .blkhdr1 } 8) 8)
      else (.error .needInput, fill { s with pc := .blkhdr1 } 8) := by
    have e : armF .blkhdr1 = getBits .blkhdr1 8 >>= fun uc =>
        Next.label <$> (if uc == 0x17 then pure Pc.endhdr2
          else if uc != 0x31 then Machine.stop .dataError else pure Pc.blkhdr2) := by
      simp only [armF, arm, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .blkhdr1 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .blkhdr1 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := blkhdr1_take E L g x
    (fill { s with pc := .blkhdr1 } 8) m' hf.core hf.reader hbl h
  have hf' := hf.take F hc hr
  let u := gbValue (fill { s with pc := .blkhdr1 } 8) 8
  have hu : u.toNat < 256 := gbValue_lt _ 8 (by omega) (by omega)
  have own' : Frame (Own L s) m m'' := own hf'.frame
  by_cases hend : u == 0x17
  · have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1))
        (labelBlock L x .blkhdr1)).run m =
          (Step.run (step E) fuel (labelBlock L x .endhdr2)).run m'' := by
      intro fuel
      rw [show fuel + (k + 1) = fuel + 1 + k by omega, run,
        ite_eq_left h, run_step_succ, htake]
      dsimp only [u] at hend
      simp only [hend, ↓reduceIte]
    refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
    rw [harm, ite_eq_left h]
    dsimp only [u] at hend
    simp only [hend, ↓reduceIte, Functor.map, ExceptT.run_pure]
    exact ⟨g, x, rfl, rfl, rfl, rfl, rfl, hf'.inv.blkhdr1End,
      hf'.core, hf'.reader, hf'.body.blkhdr1End⟩
  have hmarker := blkhdr1_marker E L x u hu
  dsimp only [u] at hmarker
  by_cases hbad : u != 0x31
  · have go : ∀ fuel, (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .blkhdr1)).run m =
          (Step.run (step E) fuel (exitBlock L x (BitVec.ofInt 32 (-4)))).run m'' := by
      intro fuel
      rw [show fuel + (k + 2) = fuel + 1 + 1 + k by omega, run,
        ite_eq_left h, run_step_succ, htake]
      dsimp only [u] at hend hbad
      simp only [hend, Bool.false_eq_true, ↓reduceIte, run_step_succ, hmarker,
        hbad, ↓reduceIte]
    refine ⟨k + 2, by omega, _, m'', go, own', ?_⟩
    rw [harm, ite_eq_left h]
    dsimp only [u] at hend hbad
    simp only [hend, hbad, ↓reduceIte, Functor.map, Machine.stop]
    exact ⟨x, rfl, hf'.failed⟩
  · have go : ∀ fuel, (Step.run (step E) (fuel + (k + 2))
        (labelBlock L x .blkhdr1)).run m =
          (Step.run (step E) fuel (labelBlock L x .blkhdr2)).run m'' := by
      intro fuel
      rw [show fuel + (k + 2) = fuel + 1 + 1 + k by omega, run,
        ite_eq_left h, run_step_succ, htake]
      dsimp only [u] at hend hbad
      simp only [hend, Bool.false_eq_true, ↓reduceIte, run_step_succ, hmarker,
        hbad, ↓reduceIte]
    refine ⟨k + 2, by omega, _, m'', go, own', ?_⟩
    rw [harm, ite_eq_left h]
    dsimp only [u] at hend hbad
    simp only [hend, hbad, ↓reduceIte, Functor.map, ExceptT.run_pure]
    exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.header .blkhdr2 (by decide) (by decide) (by decide),
      hf'.core, hf'.reader,
      hf'.body.header .blkhdr2 (by decide) (by decide) (by decide)⟩

end Bzip2.Bridge.Fn.BZ2_decompress
