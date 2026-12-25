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

end Bzip2.Bridge.Fn.BZ2_decompress
