import fn.BZ2_decompress.StateArm

/-!
# The arm `blkhdr2`: a straight-line arm

The second byte of the block magic (`decompress.c:226-227`): the block `bb882` sets the state,
`bb884` to `bb948` are the loop of `GET_BITS`, and `bb888` takes the byte and tests it against
`0x41`. The other arms that test one byte differ in the blocks, the byte and the error.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The loop of `GET_BITS` of `blkhdr2`. -/
theorem blkhdr2_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb884 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb888 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb900 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb907 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb942 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb948 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A byte of the block magic, as the block compares it. -/
theorem uchar_ne (u : UInt32) (h : u.toNat < 256) (c : Nat) (hc : c < 256) :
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

/-- **`ArmSpec` for `blkhdr2`**, within 19 blocks. -/
theorem armSpec_blkhdr2 (E : Env) : ArmSpec E .blkhdr2 19 := by
  intro _ L g x s m _ hinv hrep _ _
  have hstep : step E (labelBlock L x .blkhdr2) =
      gbSet L.dp (pcCode .blkhdr2)
        (.g0 (.bb884 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm)) := rfl
  obtain ⟨k, hk, m', hf, run⟩ := label_bits hstep (blkhdr2_loop E L x) hinv hrep (by omega)
  have harm : (armF .blkhdr2).run.run s =
      if 8 ≤ (fill { s with pc := .blkhdr2 } 8).bsLive then
        (Next.label <$> (if gbValue (fill { s with pc := .blkhdr2 } 8) 8 != 0x41 then
          Machine.stop .dataError else pure Pc.blkhdr3) : OM Next).run.run
            (gbDrop (fill { s with pc := .blkhdr2 } 8) 8)
      else (.error .needInput, fill { s with pc := .blkhdr2 } 8) := by
    have e : armF .blkhdr2 = getBits .blkhdr2 8 >>= fun uc =>
        Next.label <$> (if uc != 0x41 then Machine.stop .dataError else pure Pc.blkhdr3) := by
      simp only [armF, arm, expect, map_bind]
    rw [e, run_getBits_bind]
  have own : ∀ {a}, Frame (Scratch L) m a → Frame (Own L s) m a := fun F =>
    F.mono (scratch_own L s)
  by_cases h : 8 ≤ (fill { s with pc := .blkhdr2 } 8).bsLive
  case neg =>
    refine ⟨k, by omega, exitBlock L x 0, m', fun fuel => ?_, own hf.frame, ?_⟩
    · rw [run, ite_eq_right h]
    · rw [harm, ite_eq_right h]
      exact post_needInput hf
  have hbl : (fill { s with pc := .blkhdr2 } 8).bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hr, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (65 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (labelBlock L x .blkhdr3)))
    _ m' hf.core hf.reader hbl h (by omega) (by decide)
  have hf' := hf.take F hc hr
  have hblock : (step E (.g0 (.bb888 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))).run m' =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (65 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (labelBlock L x .blkhdr3)))).run m' := rfl
  have hlt := gbValue_lt (fill { s with pc := .blkhdr2 } 8) 8 (by omega) (by omega)
  have hne := uchar_ne _ hlt 65 (by omega)
  rw [htake] at hblock
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind] at hblock
  rw [show (65 : BitVec 32) = BitVec.ofNat 32 65 from rfl, hne,
    show Nat.toUInt32 65 = 0x41 from rfl] at hblock
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1)) (labelBlock L x .blkhdr2)).run m =
      (Step.run (step E) fuel
        (if gbValue (fill { s with pc := .blkhdr2 } 8) 8 != 0x41 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else labelBlock L x .blkhdr3)).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run, ite_eq_left h, run_step_succ, hblock]
    cases gbValue (fill { s with pc := .blkhdr2 } 8) 8 != 0x41 <;> rfl
  have own' : Frame (Own L s) m m'' := own hf'.frame
  refine ⟨k + 1, by omega, _, m'', go, own', ?_⟩
  rw [harm, ite_eq_left h]
  cases hv : gbValue (fill { s with pc := .blkhdr2 } 8) 8 != 0x41
  · exact ⟨g, x, rfl, rfl, rfl, rfl, rfl,
      hf'.inv.header .blkhdr3 (by decide) (by decide) (by decide),
      hf'.core, hf'.reader, hf'.body.header .blkhdr3 (by decide) (by decide) (by decide)⟩
  · exact ⟨x, rfl, hf'.failed⟩

end Bzip2.Bridge.Fn.BZ2_decompress
