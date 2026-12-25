import fn.BZ2_decompress.StateArm

/-!
# The `magic4` input loop

`magic4_bits` runs the lifted `GET_BITS` loop for the block size byte
(`decompress.c:205-206`). It establishes the state relation at the taking block or at the
common exit when more input is needed. Allocation after the taking block is separate.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- The loop of `GET_BITS` of `magic4`. -/
theorem magic4_loop (E : Env) (L : Layout) (x : Locals) :
    GbLoop (step E) L.dp (BitVec.ofNat 32 8)
      (.g0 (.bb668 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb672 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb684 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb691 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb726 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (.g0 (.bb732 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos
  x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit
  x.gBase x.gPerm))
      (exitBlock L x 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The lifted `magic4` block and its bit loop agree with `fill` and preserve the state
relation until the byte is available or input runs out (`decompress.c:205-206`). -/
theorem magic4_bits (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic4 s) (hr : Rep L g .magic4 x s m) :
    ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g .magic4 x s (fill { s with pc := .magic4 } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic4)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := .magic4 } 8).bsLive then
            (.g0 (.bb672 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
              x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn
              x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
           else exitBlock L x 0)).run m' := by
  have hstep : step E (labelBlock L x .magic4) =
      gbSet L.dp (pcCode .magic4)
        (.g0 (.bb668 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
          x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn
          x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) := rfl
  simpa using label_bits hstep (magic4_loop E L x) hi hr (by omega : 8 ≤ 24)

/-- If the block size byte is incomplete, the lifted `magic4` arm exits with the Oracle's
`needInput` state and preserves `Rep` (`decompress.c:205-206`). -/
theorem magic4_needInput (E : Env) (L : Layout) (g : Ghost) (x : Locals) (s : PState)
    (m : Mem) (hi : Inv .magic4 s) (hr : Rep L g .magic4 x s m)
    (hno : (fill { s with pc := .magic4 } 8).bsLive < 8) :
    ∃ k ≤ 8, ∃ m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x .magic4)).run m =
        (Step.run (step E) fuel (exitBlock L x 0)).run m') ∧
      Frame (Own L s) m m' ∧
      Post L g ((armF .magic4).run.run s).1 ((armF .magic4).run.run s).2
        (exitBlock L x 0) m' := by
  obtain ⟨k, hk, m', hf, run⟩ := magic4_bits E L g x s m hi hr
  refine ⟨k, hk, m', ?_, hf.frame.mono (scratch_own L s), ?_⟩
  · simpa only [ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic4 } 8).bsLive)]
      using run
  · have horacle : (armF .magic4).run.run s =
        (.error .needInput, fill { s with pc := .magic4 } 8) := by
      simp only [armF, arm, levelByte, map_bind, run_getBits_bind,
        ite_eq_right (by omega : ¬8 ≤ (fill { s with pc := .magic4 } 8).bsLive)]
    rw [horacle]
    exact post_needInput hf

/-! The second range check of the block size byte (`decompress.c:207-209`).  This
block is also reached after the first check accepted a byte. -/

def magic4_highBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb737 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

def magic4_subBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb742 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

/-- The lifted second range check branches to `BZ_DATA_ERROR_MAGIC` exactly when the
byte exceeds `'9'`; it reads memory but changes none (`decompress.c:207-209`). -/
theorem magic4_high_run (E : Env) (L : Layout) (x : Locals) (m : Mem) (v : Nat)
    (hc : Reg m L.db L.d 64144) (halign : L.d % 8 = 0)
    (hv : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v))) (h8 : v < 256) :
    (step E (magic4_highBlock L x)).run m =
      .ok (.jump (if 57 < v then exitBlock L x (BitVec.ofInt 32 (-5))
        else magic4_subBlock L x), m) := by
  have hg : (gep L.dp [40]).run m = .ok (.mem L.db ((L.d : Int) + 40), m) :=
    run_gep1 hc 40 (by omega) (by omega) (by omega) (by omega)
  have hl : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m) :=
    run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) hc
      (by omega) hv (by omega)
  have hcmp : BitVec.slt (57 : BitVec 32) (BitVec.ofNat 32 v) = decide (57 < v) := by
    rw [show (57 : BitVec 32) = BitVec.ofNat 32 57 from rfl,
      Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 57 v (by omega) (by omega)]
  unfold magic4_highBlock
  simp only [step, step0, bb737, run_bind, hg, hl, ok_bind, Bits.slt_ofBitVec,
    Bits.run_branch, hcmp, run_pure]
  by_cases h : 57 < v <;> simp [h, magic4_subBlock, exitBlock, Bits.phi] <;> rfl

end Bzip2.Bridge.Fn.BZ2_decompress
