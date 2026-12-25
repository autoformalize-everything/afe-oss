import fn.BZ2_decompress.StateArm

/-!
# The `magic4` input loop

`magic4_bits` runs the lifted `GET_BITS` loop for the block size byte
(`decompress.c:205-206`). It establishes the state relation at the taking block or at the
common exit when more input is needed. Allocation after the taking block is separate.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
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
      Post .magic4 L g ((armF .magic4).run.run s).1 ((armF .magic4).run.run s).2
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

/-! The first range check is in the taking block itself (`decompress.c:207-208`). -/

def magic4_takeBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb672 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

private def magic4_lowTail (L : Layout) (x : Locals) (v : Bits 32) :
    M (Step Label (Bits 32)) := do
  let p ← gep L.dp [40]
  store v p 8
  let q ← gep L.dp [40]
  let w ← load 32 q 8
  if (← (Bits.slt w (Bits.ofBitVec (49 : BitVec 32))).branch) then
    pure (.jump (exitBlock L x (BitVec.ofInt 32 (-5))))
  else
    pure (.jump (magic4_highBlock L x))

/-- The lifted taking block has the shared `GET_BITS` shape followed by the low range check. -/
theorem magic4_take_shape (E : Env) (L : Layout) (x : Locals) :
    step E (magic4_takeBlock L x) =
      gbTake L.dp (BitVec.ofNat 32 8) (255 : BitVec 32) (magic4_lowTail L x) := by
  rfl

/-- The low range check stores the byte and branches to `BZ_DATA_ERROR_MAGIC` precisely
when the byte is below `'1'` (`decompress.c:207-208`). -/
theorem magic4_low_run (L : Layout) (x : Locals) (m : Mem) (v : Nat)
    (hc : Reg m L.db L.d 64144) (halign : L.d % 8 = 0) (h8 : v < 256) :
    (magic4_lowTail L x (Bits.ofBitVec (BitVec.ofNat 32 v))).run m =
      .ok (.jump (if v < 49 then exitBlock L x (BitVec.ofInt 32 (-5))
        else magic4_highBlock L x),
        putBytes m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v))) := by
  let m' := putBytes m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v))
  have hg : (gep L.dp [40]).run m = .ok (.mem L.db ((L.d : Int) + 40), m) :=
    run_gep1 hc 40 (by omega) (by omega) (by omega) (by omega)
  have hs : (store (Bits.ofBitVec (BitVec.ofNat 32 v))
      (.mem L.db ((L.d : Int) + 40)) 8).run m = .ok ((), m') :=
    run_store32 hc (by omega) (by omega) (by omega) (by omega)
  have hc' : Reg m' L.db L.d 64144 := hc.put
  have hg' : (gep L.dp [40]).run m' = .ok (.mem L.db ((L.d : Int) + 40), m') :=
    run_gep1 hc' 40 (by omega) (by omega) (by omega) (by omega)
  have hv : At m' L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v)) :=
    at_put (hc.sub (o' := L.d + 40) (n' := 4) (by omega) (by omega))
      (by simp [encode])
  have hl : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m' =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m') :=
    run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) hc'
      (by omega) hv (by omega)
  have hcmp : BitVec.slt (BitVec.ofNat 32 v) (49 : BitVec 32) = decide (v < 49) := by
    rw [show (49 : BitVec 32) = BitVec.ofNat 32 49 from rfl,
      Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 v 49 (by omega) (by omega)]
  unfold magic4_lowTail
  simp only [run_bind, hg, hs, hg', hl, ok_bind, Bits.slt_ofBitVec,
    Bits.run_branch, hcmp, run_pure]
  by_cases h : v < 49 <;> simp [h] <;> rfl

/-- From a filled reader, the actual lifted taking block performs the low range check.
The resulting memory has consumed eight bits and holds the tested byte at `d + 40`. -/
theorem magic4_take_low (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hl : 8 ≤ s.bsLive) :
    ∃ m', Frame (GbW L) m m' ∧
      (step E (magic4_takeBlock L x)).run m =
        .ok (.jump (if (gbValue s 8).toNat < 49 then
            exitBlock L x (BitVec.ofInt 32 (-5)) else magic4_highBlock L x),
          putBytes m' L.db (L.d + 40)
            (encode 32 (BitVec.ofNat 32 (gbValue s 8).toNat))) := by
  have hm : (255 : BitVec 32) = ((1 : BitVec 32) <<< 8) - 1 := by decide
  obtain ⟨m', F, hc', _, hrun⟩ := gbTake_run (L := L) (g := g)
    (k := magic4_lowTail L x) s m hc hr hb hl (by omega : 8 ≤ 24) hm
  have hv : (gbValue s 8).toNat < 256 := gbValue_lt s 8 (by omega) (by omega)
  have ev : BitVec.ofNat 32 (gbValue s 8).toNat = (gbValue s 8).toBitVec := by
    rw [← UInt32.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨m', F, ?_⟩
  rw [magic4_take_shape, hrun]
  simpa only [ev] using magic4_low_run L x m' (gbValue s 8).toNat hc'.dreg hc'.dalign hv

/-- Once the first range check accepts the byte, the lifted second check rejects bytes
above `'9'` and otherwise reaches the subtraction block (`decompress.c:207-209`). -/
theorem magic4_take_high (E : Env) (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hl : 8 ≤ s.bsLive)
    (hlo : 49 ≤ (gbValue s 8).toNat) :
    ∃ m', Frame (GbW L) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + 2) (magic4_takeBlock L x)).run m =
        (Step.run (step E) fuel
          (if 57 < (gbValue s 8).toNat then
            exitBlock L x (BitVec.ofInt 32 (-5)) else magic4_subBlock L x)).run
          (putBytes m' L.db (L.d + 40)
            (encode 32 (BitVec.ofNat 32 (gbValue s 8).toNat))) := by
  obtain ⟨m', F, htake⟩ := magic4_take_low E L g x s m hc hr hb hl
  let v := (gbValue s 8).toNat
  let m'' := putBytes m' L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v))
  have hv : v < 256 := gbValue_lt s 8 (by omega) (by omega)
  have hc' : Reg m' L.db L.d 64144 := F.reg hc.dreg
  have hat : At m'' L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v)) :=
    at_put (hc'.sub (o' := L.d + 40) (n' := 4) (by omega) (by omega))
      (by simp [encode])
  have hhigh := magic4_high_run E L x m'' v hc'.put hc.dalign hat hv
  refine ⟨m', F, fun fuel => ?_⟩
  rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, htake]
  simp only [ite_eq_right (by omega : ¬(gbValue s 8).toNat < 49)]
  rw [run_step_succ, hhigh]

def magic4_smallAllocBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb749 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

def magic4_fastAllocBlock (L : Layout) (x : Locals) : Label :=
  .g0 (.bb786 L.dp L.pp L.sp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
    x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)

/-- The lifted subtraction converts an accepted header byte to a block size in `1..9`,
then chooses the small or fast allocation path (`decompress.c:207-211`). -/
theorem magic4_sub_run (E : Env) (L : Layout) (x : Locals) (m : Mem)
    (v : Nat) (small : Bool) (hc : Reg m L.db L.d 64144)
    (halign : L.d % 8 = 0)
    (hv : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 v)))
    (hsmall : At m L.db (L.d + 44) [boolByte small])
    (hlo : 49 ≤ v) (hhi : v ≤ 57) :
    (step E (magic4_subBlock L x)).run m =
      .ok (.jump (if small then magic4_smallAllocBlock L x
        else magic4_fastAllocBlock L x),
        putBytes m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 (v - 48)))) := by
  let m' := putBytes m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 (v - 48)))
  have hg : (gep L.dp [40]).run m = .ok (.mem L.db ((L.d : Int) + 40), m) :=
    run_gep1 hc 40 (by omega) (by omega) (by omega) (by omega)
  have hl : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m) :=
    run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) hc
      (by omega) hv (by omega)
  have hs : (sub true false (Bits.ofBitVec (BitVec.ofNat 32 v))
      (Bits.ofBitVec (48 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (v - 48)), m) := by
    rw [show (48 : BitVec 32) = BitVec.ofNat 32 48 from rfl,
      run_sub_nsw (ssub_small v 48 (by omega) (by omega)),
      ofNat32_sub v 48 (by omega)]
  have hst : (store (Bits.ofBitVec (BitVec.ofNat 32 (v - 48)))
      (.mem L.db ((L.d : Int) + 40)) 8).run m = .ok ((), m') :=
    run_store32 hc (by omega) (by omega) (by omega) (by omega)
  have hc' : Reg m' L.db L.d 64144 := hc.put
  have hg' : (gep L.dp [44]).run m' = .ok (.mem L.db ((L.d : Int) + 44), m') :=
    run_gep1 hc' 44 (by omega) (by omega) (by omega) (by omega)
  have hsmall' : At m' L.db (L.d + 44) [boolByte small] :=
    hsmall.put (by simp only [enc32_length, Disj]; omega)
  have hl' : (load 8 (.mem L.db ((L.d : Int) + 44)) 4).run m' =
      .ok (Bits.ofBitVec (if small then 1 else 0 : BitVec 8), m') := by
    obtain ⟨obj, hb, hLive, _, _⟩ := hc'
    obtain ⟨obj', hb', hs', hr'⟩ := hsmall'.bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hs' hr'
    refine run_load hb hLive (by omega) (by omega) (by omega) ?_
    rw [show Int.toNat ((L.d : Int) + 44) = L.d + 44 by omega, hr']
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  unfold magic4_subBlock
  simp only [step, step0, bb742, run_bind, hg, hl, hs, hst, hg', hl', ok_bind,
    Bits.ne_ofBitVec, Bits.run_branch, run_pure]
  cases small <;> simp [magic4_smallAllocBlock, magic4_fastAllocBlock, Bits.phi] <;> rfl

end Bzip2.Bridge.Fn.BZ2_decompress
