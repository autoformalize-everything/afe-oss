import fn.BZ2_decompress.Header
import fn.BZ2_decompress.HeaderInputs

/-! The last end-header marker (`decompress.c:598-603`). -/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The lifted byte-taking block checks the final end marker. On success it enters
the block that clears `storedCombinedCRC`; on failure it returns `BZ_DATA_ERROR`. -/
theorem endhdr6_take (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hbl : s.bsLive < 32) (h : 8 ≤ s.bsLive) :
    ∃ m', Frame (GbW L) m m' ∧ Core L g (gbDrop s 8) m' ∧
      Reader L g (gbDrop s 8) m' ∧
      (step E (.g2 (.bb4416 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m =
        .ok (.jump (if gbValue s 8 != 0x90 then
          exitBlock L x (BitVec.ofInt 32 (-4)) else
          (.g2 (.bb4481 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
            x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
            x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))), m') := by
  obtain ⟨m', F, hc', hr', htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (144 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (.g2 (.bb4481 L.dp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
        x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))))
    s m hc hr hbl h (by decide) (by decide)
  refine ⟨m', F, hc', hr', ?_⟩
  have hb : (step E (.g2 (.bb4416 L.dp x.i x.j x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
      x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m =
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
        let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (144 : BitVec 32))
        if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
        else pure (.jump (.g2 (.bb4481 L.dp x.i x.j x.t x.alphaSize x.nGroups
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
          x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))))).run m := rfl
  rw [hb, htake]
  simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch]
  rw [show (144 : BitVec 32) = BitVec.ofNat 32 144 from rfl,
    header_uchar_ne _ (gbValue_lt s 8 (by omega) (by omega)) 144 (by decide)]
  cases gbValue s 8 != 0x90 <;> rfl

/-- An invalid final end marker returns `BZ_DATA_ERROR` before the combined CRC
is cleared (`decompress.c:599-601`). -/
theorem endhdr6_badMarker (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hi : Inv .endhdr6 s) (hr : Rep L g .endhdr6 x s m)
    (hready : 8 ≤ (fill { s with pc := .endhdr6 } 8).bsLive)
    (hbad : gbValue (fill { s with pc := .endhdr6 } 8) 8 != 0x90) :
    ∃ k ≤ 9, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .endhdr6)).run m =
        (Step.run (step E) fuel (exitBlock L x (BitVec.ofInt 32 (-4)))).run m') ∧
      Frame (Own L s) m m' ∧
      Post .endhdr6 L g ((armF .endhdr6).run.run s).1
        ((armF .endhdr6).run.run s).2 (exitBlock L x (BitVec.ofInt 32 (-4))) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := endhdr6_bits E L g x s m hi hr
  obtain ⟨m'', F, hc, hreader, htake⟩ := endhdr6_take E L g x
    (fill { s with pc := .endhdr6 } 8) m' hf.core hf.reader hf.inv.bsLive hready
  have hf' := hf.take F hc hreader
  have go : ∀ fuel, (Step.run (step E) (fuel + (k + 1))
      (labelBlock L x .endhdr6)).run m =
        (Step.run (step E) fuel (exitBlock L x (BitVec.ofInt 32 (-4)))).run m'' := by
    intro fuel
    rw [show fuel + (k + 1) = fuel + 1 + k by omega, run,
      ite_eq_left hready, run_step_succ, htake]
    simp only [hbad, ↓reduceIte]
  refine ⟨k + 1, by omega, m'', go, hf'.frame.mono (scratch_own L s), ?_⟩
  have horacle : (armF .endhdr6).run.run s =
      (.error .dataError, gbDrop (fill { s with pc := .endhdr6 } 8) 8) := by
    have e : armF .endhdr6 = Machine.getBits .endhdr6 8 >>= fun uc =>
        (if uc != 0x90 then Machine.stop .dataError else pure Pc.ccrc1) >>=
          (fun next => (do
            modify fun (a : PState) => { a with storedCombinedCRC := 0 }
            pure (Next.label next)) : Pc → OM Next) := by
      simp only [armF, arm, expect, map_bind, bind_assoc, map_pure]
    rw [e, run_getBits_bind, ite_eq_left hready]
    simp [hbad, Machine.stop]
    rfl
  rw [horacle]
  exact ⟨x, rfl, hf'.failed⟩

end Bzip2.Bridge.Fn.BZ2_decompress
