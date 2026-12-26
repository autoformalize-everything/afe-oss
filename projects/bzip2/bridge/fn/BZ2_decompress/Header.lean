import fn.BZ2_decompress.StateArm

/-!
# Stream header input loops

The first three stream header bytes use the shared `GET_BITS` loop
(`decompress.c:197-204`). These lemmas take the lifted code through that loop,
including the path that returns for more input. The byte comparisons follow
the taking blocks.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- A byte comparison against a stream magic character. -/
theorem header_uchar_ne (u : UInt32) (h : u.toNat < 256) (c : Nat) (hc : c < 256) :
    ((u.toBitVec.setWidth 8).setWidth 32 != BitVec.ofNat 32 c) = (u != c.toUInt32) := by
  have e : (u.toBitVec.setWidth 8).setWidth 32 = u.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
    omega
  have e' : BitVec.ofNat 32 c = c.toUInt32.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [e, e']
  rfl

/-- Change between labels of the stream magic without changing parser fields. -/
theorem Body.streamMagic {L g p x s m} (h : Body L g p x s m) (q : Pc)
    (hp : idx p ≤ 2) (hq : idx q ≤ 3) : Body L g q x s m := by
  refine
    { allocator := fun _ => h.allocator (by omega),
      level := fun a => ?_, blockCrc := fun a b => ?_, randomised := fun a b => ?_,
      origPtr := fun a b => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

/-- The stream magic byte tests preserve the initial parser invariant. -/
theorem Inv.streamMagic {p s} (h : Inv p s) (q : Pc)
    (hp : idx p ≤ 2) (hq : idx q ≤ 3) : Inv q s := by
  refine
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size, level := fun a => ?_,
      noArrays := fun _ => h.noArrays (by omega), arrays := fun a => ?_,
      origPtrRead := fun a b => ?_, origPtr := fun a b => ?_,
      map1 := fun a => ?_, map2 := fun a => ?_, used := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectorsRead := fun a => ?_,
      nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, first := fun a b => ?_,
      further := fun a => ?_, finish := fun a => by cases a }
  all_goals exact absurd a (by omega)

/-- The end magic bytes leave the already allocated arrays and level intact. -/
theorem Body.endMagic {L g p x s m} (h : Body L g p x s m) (q : Pc)
    (hp : 32 ≤ idx p) (hp' : idx p ≤ 35)
    (hq : 32 ≤ idx q) (hq' : idx q ≤ 36) : Body L g q x s m := by
  refine
    { allocator := fun a => ?_, level := fun _ => h.level (by omega),
      blockCrc := fun a b => ?_, randomised := fun a b => ?_,
      origPtr := fun a b => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

theorem Inv.endMagic {p s} (h : Inv p s) (q : Pc)
    (hp : 32 ≤ idx p) (hp' : idx p ≤ 35)
    (hq : 32 ≤ idx q) (hq' : idx q ≤ 36) : Inv q s := by
  refine
    { pos_le := h.pos_le, inEnd_le := h.inEnd_le, avail := h.avail, bsLive := h.bsLive,
      inUse16_size := h.inUse16_size, level := fun _ => h.level (by omega),
      noArrays := fun a => ?_, arrays := fun _ => h.arrays (by omega),
      origPtrRead := fun a b => ?_, origPtr := fun a b => ?_,
      map1 := fun a => ?_, map2 := fun a => ?_, used := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectorsRead := fun a => ?_,
      nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, first := fun a b => ?_,
      further := fun a => ?_, finish := fun a => by cases a }
  all_goals exact absurd a (by omega)

/-- The lifted `GET_BITS` loop for `magic1`. -/
theorem magic1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb452 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb456 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb468 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb475 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb510 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb516 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Run `magic1` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem magic1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic1 s) (hr : Rep L g .magic1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .magic1 x s (fill { s with pc := .magic1 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic1)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .magic1 } 8).bsLive then
            (.g0 (.bb456 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .magic1) =
      gbSet L.dp (pcCode .magic1) (.g0 (.bb452 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (magic1_loop E L x) hi hr (by omega : 8 ≤ 24)

/-- The lifted `GET_BITS` loop for `magic2`. -/
theorem magic2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb524 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb528 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb540 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb547 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb582 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb588 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Run `magic2` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem magic2_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic2 s) (hr : Rep L g .magic2 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .magic2 x s (fill { s with pc := .magic2 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic2)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .magic2 } 8).bsLive then
            (.g0 (.bb528 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .magic2) =
      gbSet L.dp (pcCode .magic2) (.g0 (.bb524 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (magic2_loop E L x) hi hr (by omega : 8 ≤ 24)

/-- The lifted `GET_BITS` loop for `magic3`. -/
theorem magic3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb596 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb600 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb612 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb619 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb654 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (.g0 (.bb660 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Run `magic3` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem magic3_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic3 s) (hr : Rep L g .magic3 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .magic3 x s (fill { s with pc := .magic3 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic3)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .magic3 } 8).bsLive then
            (.g0 (.bb600 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .magic3) =
      gbSet L.dp (pcCode .magic3) (.g0 (.bb596 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (magic3_loop E L x) hi hr (by omega : 8 ≤ 24)

/-- If the `magic1` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem magic1_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic1 s) (hr : Rep L g .magic1 x s m)
    (hno : (fill { s with pc := .magic1 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic1)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .magic1 L g ((armF .magic1).run.run s).1 ((armF .magic1).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := magic1_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic1 } 8).bsLive)]
      using run
  · have horacle : (armF .magic1).run.run s =
        (.error .needInput, fill { s with pc := .magic1 } 8) := by
      simp only [armF, arm, expect, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic1 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf

/-- If the `magic2` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem magic2_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic2 s) (hr : Rep L g .magic2 x s m)
    (hno : (fill { s with pc := .magic2 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic2)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .magic2 L g ((armF .magic2).run.run s).1 ((armF .magic2).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := magic2_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic2 } 8).bsLive)]
      using run
  · have horacle : (armF .magic2).run.run s =
        (.error .needInput, fill { s with pc := .magic2 } 8) := by
      simp only [armF, arm, expect, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic2 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf

/-- If the `magic3` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem magic3_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic3 s) (hr : Rep L g .magic3 x s m)
    (hno : (fill { s with pc := .magic3 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic3)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .magic3 L g ((armF .magic3).run.run s).1 ((armF .magic3).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := magic3_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic3 } 8).bsLive)]
      using run
  · have horacle : (armF .magic3).run.run s =
        (.error .needInput, fill { s with pc := .magic3 } 8) := by
      simp only [armF, arm, expect, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic3 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf

/-- **`ArmSpec` for `magic2`**, within 19 blocks. -/
theorem armSpec_magic2 (E : Env) : ArmSpec E .magic2 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .magic2) =
      gbSet L.dp (pcCode .magic2)
        (.g0 (.bb524 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (magic2_loop E L x) hinv hrep (by omega)
  have harm : (armF .magic2).run.run s =
      if 8 ≤ (fill { s with pc := .magic2 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .magic2 } 8) 8 != 0x5a then
          Machine.stop .dataErrorMagic else pure Pc.magic3) : OM Next).run.run
            (gbDrop (fill { s with pc := .magic2 } 8) 8)
      else (.error .needInput, fill { s with pc := .magic2 } 8) := by
    have e : armF .magic2 = getBits .magic2 8 >>= fun uc =>
        Next.label <$> (if uc != 0x5a then Machine.stop .dataErrorMagic else pure Pc.magic3) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .magic2 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .magic2 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (90 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
      else pure (.jump (labelBlock L x .magic3)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb528 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (90 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
        else pure (.jump (labelBlock L x .magic3)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .magic2 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 90 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (90 : BitVec 32) = BitVec.ofNat 32 90 from rfl, hne,
    show Nat.toUInt32 90 = 0x5a from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .magic2)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .magic2 } 8) 8 != 0x5a then
          exitBlock L x (BitVec.ofInt 32 (-5)) else labelBlock L x .magic3)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .magic2 } 8) 8 != 0x5a <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .magic2 } 8) 8 != 0x5a
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.streamMagic .magic3 (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.streamMagic .magic3 (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

/-- **`ArmSpec` for `magic1`**, within 19 blocks. -/
theorem armSpec_magic1 (E : Env) : ArmSpec E .magic1 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .magic1) =
      gbSet L.dp (pcCode .magic1)
        (.g0 (.bb452 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (magic1_loop E L x) hinv hrep (by omega)
  have harm : (armF .magic1).run.run s =
      if 8 ≤ (fill { s with pc := .magic1 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .magic1 } 8) 8 != 0x42 then
          Machine.stop .dataErrorMagic else pure Pc.magic2) : OM Next).run.run
            (gbDrop (fill { s with pc := .magic1 } 8) 8)
      else (.error .needInput, fill { s with pc := .magic1 } 8) := by
    have e : armF .magic1 = getBits .magic1 8 >>= fun uc =>
        Next.label <$> (if uc != 0x42 then Machine.stop .dataErrorMagic else pure Pc.magic2) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .magic1 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .magic1 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (66 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
      else pure (.jump (labelBlock L x .magic2)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb456 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (66 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
        else pure (.jump (labelBlock L x .magic2)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .magic1 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 66 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (66 : BitVec 32) = BitVec.ofNat 32 66 from rfl, hne,
    show Nat.toUInt32 66 = 0x42 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .magic1)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .magic1 } 8) 8 != 0x42 then
          exitBlock L x (BitVec.ofInt 32 (-5)) else labelBlock L x .magic2)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .magic1 } 8) 8 != 0x42 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .magic1 } 8) 8 != 0x42
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.streamMagic .magic2 (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.streamMagic .magic2 (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

/-- **`ArmSpec` for `magic3`**, within 19 blocks. -/
theorem armSpec_magic3 (E : Env) : ArmSpec E .magic3 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .magic3) =
      gbSet L.dp (pcCode .magic3)
        (.g0 (.bb596 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (magic3_loop E L x) hinv hrep (by omega)
  have harm : (armF .magic3).run.run s =
      if 8 ≤ (fill { s with pc := .magic3 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .magic3 } 8) 8 != 0x68 then
          Machine.stop .dataErrorMagic else pure Pc.magic4) : OM Next).run.run
            (gbDrop (fill { s with pc := .magic3 } 8) 8)
      else (.error .needInput, fill { s with pc := .magic3 } 8) := by
    have e : armF .magic3 = getBits .magic3 8 >>= fun uc =>
        Next.label <$> (if uc != 0x68 then Machine.stop .dataErrorMagic else pure Pc.magic4) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .magic3 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .magic3 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (104 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
      else pure (.jump (labelBlock L x .magic4)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb600 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (104 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
        else pure (.jump (labelBlock L x .magic4)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .magic3 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 104 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (104 : BitVec 32) = BitVec.ofNat 32 104 from rfl, hne,
    show Nat.toUInt32 104 = 0x68 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .magic3)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .magic3 } 8) 8 != 0x68 then
          exitBlock L x (BitVec.ofInt 32 (-5)) else labelBlock L x .magic4)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .magic3 } 8) 8 != 0x68 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .magic3 } 8) 8 != 0x68
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.streamMagic .magic4 (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.streamMagic .magic4 (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

/-- The loop of `GET_BITS` of `blkhdr3`. -/
theorem blkhdr3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb956 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb960 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb972 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb979 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1014 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1020 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `blkhdr3`**, within 19 blocks. -/
theorem armSpec_blkhdr3 (E : Env) : ArmSpec E .blkhdr3 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .blkhdr3) =
      gbSet L.dp (pcCode .blkhdr3)
        (.g0 (.bb956 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (blkhdr3_loop E L x) hinv hrep (by omega)
  have harm : (armF .blkhdr3).run.run s =
      if 8 ≤ (fill { s with pc := .blkhdr3 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .blkhdr3 } 8) 8 != 0x59 then
          Machine.stop .dataError else pure Pc.blkhdr4) : OM Next).run.run
            (gbDrop (fill { s with pc := .blkhdr3 } 8) 8)
      else (.error .needInput, fill { s with pc := .blkhdr3 } 8) := by
    have e : armF .blkhdr3 = getBits .blkhdr3 8 >>= fun uc =>
        Next.label <$> (if uc != 0x59 then Machine.stop .dataError else pure Pc.blkhdr4) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .blkhdr3 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .blkhdr3 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (89 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .blkhdr4)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb960 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (89 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .blkhdr4)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .blkhdr3 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 89 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (89 : BitVec 32) = BitVec.ofNat 32 89 from rfl, hne,
    show Nat.toUInt32 89 = 0x59 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .blkhdr3)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .blkhdr3 } 8) 8 != 0x59 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .blkhdr4)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .blkhdr3 } 8) 8 != 0x59 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .blkhdr3 } 8) 8 != 0x59
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.header .blkhdr4 (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.header .blkhdr4 (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩
/-- The loop of `GET_BITS` of `blkhdr4`. -/
theorem blkhdr4_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1028 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1032 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1044 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1051 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1086 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1092 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `blkhdr4`**, within 19 blocks. -/
theorem armSpec_blkhdr4 (E : Env) : ArmSpec E .blkhdr4 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .blkhdr4) =
      gbSet L.dp (pcCode .blkhdr4)
        (.g0 (.bb1028 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (blkhdr4_loop E L x) hinv hrep (by omega)
  have harm : (armF .blkhdr4).run.run s =
      if 8 ≤ (fill { s with pc := .blkhdr4 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .blkhdr4 } 8) 8 != 0x26 then
          Machine.stop .dataError else pure Pc.blkhdr5) : OM Next).run.run
            (gbDrop (fill { s with pc := .blkhdr4 } 8) 8)
      else (.error .needInput, fill { s with pc := .blkhdr4 } 8) := by
    have e : armF .blkhdr4 = getBits .blkhdr4 8 >>= fun uc =>
        Next.label <$> (if uc != 0x26 then Machine.stop .dataError else pure Pc.blkhdr5) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .blkhdr4 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .blkhdr4 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (38 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .blkhdr5)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb1032 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (38 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .blkhdr5)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .blkhdr4 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 38 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (38 : BitVec 32) = BitVec.ofNat 32 38 from rfl, hne,
    show Nat.toUInt32 38 = 0x26 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .blkhdr4)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .blkhdr4 } 8) 8 != 0x26 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .blkhdr5)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .blkhdr4 } 8) 8 != 0x26 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .blkhdr4 } 8) 8 != 0x26
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.header .blkhdr5 (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.header .blkhdr5 (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩
/-- The loop of `GET_BITS` of `blkhdr5`. -/
theorem blkhdr5_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb1100 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1104 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1116 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1123 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1158 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb1164 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `blkhdr5`**, within 19 blocks. -/
theorem armSpec_blkhdr5 (E : Env) : ArmSpec E .blkhdr5 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .blkhdr5) =
      gbSet L.dp (pcCode .blkhdr5)
        (.g0 (.bb1100 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (blkhdr5_loop E L x) hinv hrep (by omega)
  have harm : (armF .blkhdr5).run.run s =
      if 8 ≤ (fill { s with pc := .blkhdr5 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .blkhdr5 } 8) 8 != 0x53 then
          Machine.stop .dataError else pure Pc.blkhdr6) : OM Next).run.run
            (gbDrop (fill { s with pc := .blkhdr5 } 8) 8)
      else (.error .needInput, fill { s with pc := .blkhdr5 } 8) := by
    have e : armF .blkhdr5 = getBits .blkhdr5 8 >>= fun uc =>
        Next.label <$> (if uc != 0x53 then Machine.stop .dataError else pure Pc.blkhdr6) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .blkhdr5 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .blkhdr5 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (83 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .blkhdr6)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb1104 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (83 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .blkhdr6)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .blkhdr5 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 83 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (83 : BitVec 32) = BitVec.ofNat 32 83 from rfl, hne,
    show Nat.toUInt32 83 = 0x53 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .blkhdr5)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .blkhdr5 } 8) 8 != 0x53 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .blkhdr6)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .blkhdr5 } 8) 8 != 0x53 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .blkhdr5 } 8) 8 != 0x53
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.header .blkhdr6 (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.header .blkhdr6 (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

/-- The loop of `GET_BITS` of `endhdr2`. -/
theorem endhdr2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4124 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4128 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4140 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4147 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4182 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4188 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `endhdr2`**, within 19 blocks. -/
theorem armSpec_endhdr2 (E : Env) : ArmSpec E .endhdr2 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .endhdr2) =
      gbSet L.dp (pcCode .endhdr2)
        (.g2 (.bb4124 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (endhdr2_loop E L x) hinv hrep (by omega)
  have harm : (armF .endhdr2).run.run s =
      if 8 ≤ (fill { s with pc := .endhdr2 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .endhdr2 } 8) 8 != 0x72 then
          Machine.stop .dataError else pure Pc.endhdr3) : OM Next).run.run
            (gbDrop (fill { s with pc := .endhdr2 } 8) 8)
      else (.error .needInput, fill { s with pc := .endhdr2 } 8) := by
    have e : armF .endhdr2 = getBits .endhdr2 8 >>= fun uc =>
        Next.label <$> (if uc != 0x72 then Machine.stop .dataError else pure Pc.endhdr3) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .endhdr2 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .endhdr2 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (114 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .endhdr3)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g2 (.bb4128 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (114 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .endhdr3)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .endhdr2 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 114 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (114 : BitVec 32) = BitVec.ofNat 32 114 from rfl, hne,
    show Nat.toUInt32 114 = 0x72 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .endhdr2)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .endhdr2 } 8) 8 != 0x72 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .endhdr3)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .endhdr2 } 8) 8 != 0x72 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .endhdr2 } 8) 8 != 0x72
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.endMagic .endhdr3 (by decide) (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.endMagic .endhdr3 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩
/-- The loop of `GET_BITS` of `endhdr3`. -/
theorem endhdr3_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4196 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4200 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4212 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4219 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4254 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4260 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `endhdr3`**, within 19 blocks. -/
theorem armSpec_endhdr3 (E : Env) : ArmSpec E .endhdr3 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .endhdr3) =
      gbSet L.dp (pcCode .endhdr3)
        (.g2 (.bb4196 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (endhdr3_loop E L x) hinv hrep (by omega)
  have harm : (armF .endhdr3).run.run s =
      if 8 ≤ (fill { s with pc := .endhdr3 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .endhdr3 } 8) 8 != 0x45 then
          Machine.stop .dataError else pure Pc.endhdr4) : OM Next).run.run
            (gbDrop (fill { s with pc := .endhdr3 } 8) 8)
      else (.error .needInput, fill { s with pc := .endhdr3 } 8) := by
    have e : armF .endhdr3 = getBits .endhdr3 8 >>= fun uc =>
        Next.label <$> (if uc != 0x45 then Machine.stop .dataError else pure Pc.endhdr4) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .endhdr3 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .endhdr3 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (69 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .endhdr4)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g2 (.bb4200 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (69 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .endhdr4)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .endhdr3 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 69 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (69 : BitVec 32) = BitVec.ofNat 32 69 from rfl, hne,
    show Nat.toUInt32 69 = 0x45 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .endhdr3)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .endhdr3 } 8) 8 != 0x45 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .endhdr4)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .endhdr3 } 8) 8 != 0x45 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .endhdr3 } 8) 8 != 0x45
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.endMagic .endhdr4 (by decide) (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.endMagic .endhdr4 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩
/-- The loop of `GET_BITS` of `endhdr4`. -/
theorem endhdr4_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4268 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4272 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4284 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4291 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4326 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4332 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `endhdr4`**, within 19 blocks. -/
theorem armSpec_endhdr4 (E : Env) : ArmSpec E .endhdr4 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .endhdr4) =
      gbSet L.dp (pcCode .endhdr4)
        (.g2 (.bb4268 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (endhdr4_loop E L x) hinv hrep (by omega)
  have harm : (armF .endhdr4).run.run s =
      if 8 ≤ (fill { s with pc := .endhdr4 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .endhdr4 } 8) 8 != 0x38 then
          Machine.stop .dataError else pure Pc.endhdr5) : OM Next).run.run
            (gbDrop (fill { s with pc := .endhdr4 } 8) 8)
      else (.error .needInput, fill { s with pc := .endhdr4 } 8) := by
    have e : armF .endhdr4 = getBits .endhdr4 8 >>= fun uc =>
        Next.label <$> (if uc != 0x38 then Machine.stop .dataError else pure Pc.endhdr5) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .endhdr4 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .endhdr4 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (56 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .endhdr5)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g2 (.bb4272 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (56 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .endhdr5)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .endhdr4 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 56 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (56 : BitVec 32) = BitVec.ofNat 32 56 from rfl, hne,
    show Nat.toUInt32 56 = 0x38 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .endhdr4)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .endhdr4 } 8) 8 != 0x38 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .endhdr5)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .endhdr4 } 8) 8 != 0x38 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .endhdr4 } 8) 8 != 0x38
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.endMagic .endhdr5 (by decide) (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.endMagic .endhdr5 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩
/-- The loop of `GET_BITS` of `endhdr5`. -/
theorem endhdr5_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g2 (.bb4340 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4344 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4356 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4363 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4398 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g2 (.bb4404 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


/-- **`ArmSpec` for `endhdr5`**, within 19 blocks. -/
theorem armSpec_endhdr5 (E : Env) : ArmSpec E .endhdr5 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .endhdr5) =
      gbSet L.dp (pcCode .endhdr5)
        (.g2 (.bb4340 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (endhdr5_loop E L x) hinv hrep (by omega)
  have harm : (armF .endhdr5).run.run s =
      if 8 ≤ (fill { s with pc := .endhdr5 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .endhdr5 } 8) 8 != 0x50 then
          Machine.stop .dataError else pure Pc.endhdr6) : OM Next).run.run
            (gbDrop (fill { s with pc := .endhdr5 } 8) 8)
      else (.error .needInput, fill { s with pc := .endhdr5 } 8) := by
    have e : armF .endhdr5 = getBits .endhdr5 8 >>= fun uc =>
        Next.label <$> (if uc != 0x50 then Machine.stop .dataError else pure Pc.endhdr6) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .endhdr5 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .endhdr5 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (80 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .endhdr6)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g2 (.bb4344 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (80 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .endhdr6)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .endhdr5 } 8) 8 (by omega) (by omega)
  have hne := header_uchar_ne _ hlt 80 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (80 : BitVec 32) = BitVec.ofNat 32 80 from rfl, hne,
    show Nat.toUInt32 80 = 0x50 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .endhdr5)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .endhdr5 } 8) 8 != 0x50 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .endhdr6)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .endhdr5 } 8) 8 != 0x50 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .endhdr5 } 8) 8 != 0x50
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.endMagic .endhdr6 (by decide) (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.endMagic .endhdr6 (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

/-- The loop of `GET_BITS` of `blkhdr1`. -/
theorem blkhdr1_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb808 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb812 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb824 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb831 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb866 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb872 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩



/-- Run `blkhdr1` through its lifted input loop. The result is at the byte-taking
block when eight bits are available, and at the common exit otherwise. -/
theorem blkhdr1_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .blkhdr1 s) (hr : Rep L g .blkhdr1 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .blkhdr1 x s (fill { s with pc := .blkhdr1 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .blkhdr1)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .blkhdr1 } 8).bsLive then
            (.g0 (.bb812 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .blkhdr1) =
      gbSet L.dp (pcCode .blkhdr1) (.g0 (.bb808 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
                x.groupNo x.groupPos x.nextSym
                x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
                x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (blkhdr1_loop E L x) hi hr (by omega : 8 ≤ 24)


/-- If the `blkhdr1` byte is incomplete, the lifted arm returns for more input
with the Oracle reader state. -/
theorem blkhdr1_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .blkhdr1 s) (hr : Rep L g .blkhdr1 x s m)
    (hno : (fill { s with pc := .blkhdr1 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .blkhdr1)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post .blkhdr1 L g ((armF .blkhdr1).run.run s).1 ((armF .blkhdr1).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := blkhdr1_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .blkhdr1 } 8).bsLive)]
      using run
  · have horacle : (armF .blkhdr1).run.run s =
        (.error .needInput, fill { s with pc := .blkhdr1 } 8) := by
      simp only [armF, arm, expect, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .blkhdr1 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf


end Bzip2.Bridge.Fn.BZ2_decompress
