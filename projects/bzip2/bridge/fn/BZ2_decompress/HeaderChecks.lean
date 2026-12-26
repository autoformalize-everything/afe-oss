import fn.BZ2_decompress.HeaderFields
import fn.BZ2_decompress.HeaderEndhdr6
import fn.BZ2_decompress.StateEnv

/-!
# The header arms with a check or a call after the byte

`origptr3` checks `origPtr` (`decompress.c:259-264`), `endhdr6` clears the combined CRC
(`decompress.c:598-601`) and `blkhdr6` counts the block, may print, and clears the block CRC
(`decompress.c:232-241`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes toInt_ofNat32)
open Bzip2.Oracle.Stream.Decompress.Parser

/-! ## The third byte of `origPtr` -/

theorem armSpec_origptr3 (E : Env) : ArmSpec E .origptr3 11 := by
  intro _ L g x s m _ hi hr _ _
  let f := fill { s with pc := .origptr3 } 8
  let n := f.origPtr * 256 + (gbValue f 8).toNat
  let s1 : PState := { gbDrop f 8 with origPtr := n }
  let R : Except Ret Next × PState :=
    if 10 + 100000 * f.blockSize100k < n then (.error .dataError, s1)
    else (.ok (.label .mapping1), { s1 with i := 0 })
  refine arm_take (nn := 8) (K := 8) (N := 3) (R := R)
    (by decide) (origptr3_bits E L g x s m hi hr)
    (by
      have e : armF .origptr3 = getBits .origptr3 8 >>= fun uc =>
          (modify fun a : PState =>
            { a with origPtr := a.origPtr * 256 + uc.toNat } : OM Unit) >>= fun _ =>
          Machine.test (fun a => a.origPtr > 10 + 100000 * a.blockSize100k) >>= fun b =>
          Next.label <$> (if b then Machine.stop .dataError else
            (modify fun a : PState => { a with i := 0 } : OM Unit) >>= fun _ =>
              pure Pc.mapping1) := by
        simp only [armF, arm, origPtrByte, bind_assoc, map_bind]
        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun b => ?_
        cases b <;> first | rfl | simp [map_bind]
      have t : ∀ (s2 : PState) (k : Bool → OM Next),
          (Machine.test (fun a => a.origPtr > 10 + 100000 * a.blockSize100k) >>= k).run.run s2 =
            (k (decide (s2.origPtr > 10 + 100000 * s2.blockSize100k))).run.run s2 :=
        fun _ _ => rfl
      rw [e, run_getBits_bind]
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      change ((Machine.test (fun a => a.origPtr > 10 + 100000 * a.blockSize100k) >>= fun b =>
          Next.label <$> (if b then Machine.stop .dataError else
            (modify fun a : PState => { a with i := 0 } : OM Unit) >>= fun _ =>
              pure Pc.mapping1)).run.run s1) = R
      rw [t]
      change _ = (if 10 + 100000 * f.blockSize100k < n then _ else _)
      by_cases c : 10 + 100000 * f.blockSize100k < n
      · have c' : s1.origPtr > 10 + 100000 * s1.blockSize100k := c
        rw [decide_eq_true c', ite_eq_left c]
        rfl
      · have c' : ¬ s1.origPtr > 10 + 100000 * s1.blockSize100k := c
        rw [decide_eq_false c', ite_eq_right c]
        rfl)
    fun h m' hf => ?_
  have hbl : f.bsLive < 32 := hf.inv.bsLive
  have hu : (gbValue f 8).toNat < 256 := gbValue_lt f 8 (by omega) (by omega)
  have hread : f.origPtr < 256 ^ 2 := hf.inv.origPtrRead (by decide) (by decide)
  have h16 : f.origPtr < 2 ^ 16 := by omega
  have hn : n < 2 ^ 24 := by show f.origPtr * 256 + (gbValue f 8).toNat < 2 ^ 24; omega
  have hlvl : 1 ≤ f.blockSize100k ∧ f.blockSize100k ≤ 9 := hf.inv.level (by decide)
  -- the block: shift the byte in, then test the sign
  obtain ⟨m₁, F, hc, hreader, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let r ← shiftK L 56 8 (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) v
      let a ← gep L.dp [56]
      let w ← load 32 a 8
      let c := Bits.slt w (Bits.ofBitVec (0 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure r)
    f m' hf.core hf.reader hbl h (by decide) (by decide)
  have hf' := hf.take F hc hreader
  let w : BitVec 32 := BitVec.ofNat 32 n
  let m₂ := putBytes m₁ L.db (L.d + 56) (encode 32 w)
  have F2 : Frame (HdrFieldW L) m₁ m₂ := field_put 56 _ (by rw [enc32_length]; omega)
  have hc2 := hc.frame_field F2
  have hr2 := hreader.frame_field hc F2
  have hd2 := hc2.dreg
  have ha := hc.dalign
  have hv2 : At m₂ L.db (L.d + 56) (encode 32 w) :=
    at_put (hc.dreg.sub (o' := L.d + 56) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have hshift : (shiftK L 56 8 (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
        (Bits.ofBitVec (gbValue f 8).toBitVec)).run m₁ =
      .ok (.jump (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m₂) := by
    have hv : At m₁ L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 f.origPtr)) := by
      have hds := hc.ds
      unfold Disj at hds
      refine F.at_ (hf.body.origPtr (by decide) (by decide)) fun k k1 k2 c => ?_
      rw [enc32_length] at k2
      unfold GbW Bytes at c
      omega
    unfold shiftK
    simp only [Bits.setWidth_ofBitVec]
    rw [byte_word _ hu]
    have run := shiftStore_run (L := L) hc.dreg hc.dalign 56 8 (BitVec.ofNat 32 f.origPtr)
      (gbValue f 8).toBitVec (by omega) (by omega) (by omega) hv
      (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))
    rw [orig_shift _ _ h16 hu] at run
    exact run
  have g56 : (gep L.dp [56]).run m₂ = .ok (.mem L.db ((L.d : Int) + 56), m₂) :=
    run_gep1 hd2 56 (by omega) (by omega) (by omega) (by omega)
  have l56 : (load 32 (.mem L.db ((L.d : Int) + 56)) 8).run m₂ = .ok (Bits.ofBitVec w, m₂) :=
    run_load32 (z := (L.d : Int) + 56) (k := L.d + 56) (a := 8) hd2 (by omega) hv2 (by omega)
  have hw : w.toInt = (n : Int) := toInt_ofNat32 n (by omega)
  have neg : BitVec.slt w (0 : BitVec 32) = false := by
    rw [BitVec.slt_eq_decide, hw, show (0 : BitVec 32).toInt = 0 from rfl]
    exact decide_eq_false (by omega)
  have htake' : (step E (.g0 (.bb1775 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m' =
      .ok (.jump (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
        x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
        x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m₂) := by
    have e : step E (.g0 (.bb1775 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) =
        gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
          let r ← shiftK L 56 8 (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
            x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
            x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) v
          let a ← gep L.dp [56]
          let w ← load 32 a 8
          let c := Bits.slt w (Bits.ofBitVec (0 : BitVec 32))
          if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
          else pure r) := by
      change bb1775 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm = _
      simp only [bb1775, gbTake, shiftK, bind_assoc, pure_bind, Nat.cast_ofNat]
      rfl
    rw [e, htake]
    simp only [run_bind, hshift, g56, l56, ok_bind, Bits.slt_ofBitVec, neg, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  -- `bb1847`: the bound on `origPtr`
  have hlevel : At m₂ L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 f.blockSize100k)) := by
    refine (hf'.body.level (by decide)).put ?_
    simp only [enc32_length, Disj]
    omega
  have g40 : (gep L.dp [40]).run m₂ = .ok (.mem L.db ((L.d : Int) + 40), m₂) :=
    run_gep1 hd2 40 (by omega) (by omega) (by omega) (by omega)
  have l40 : (load 32 (.mem L.db ((L.d : Int) + 40)) 8).run m₂ =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 f.blockSize100k), m₂) :=
    run_load32 (z := (L.d : Int) + 40) (k := L.d + 40) (a := 8) hd2 (by omega) hlevel (by omega)
  have hB : (BitVec.ofNat 32 f.blockSize100k).toInt = (f.blockSize100k : Int) :=
    toInt_ofNat32 _ (by omega)
  have hmul : (mul true false (Bits.ofBitVec (100000 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 f.blockSize100k))).run m₂ =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * f.blockSize100k)), m₂) := by
    rw [run_mul (fun _ => ?_) (by simp)]
    · rw [show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl, ← BitVec.ofNat_mul]
    · rw [BitVec.smulOverflow, hB, show (100000 : BitVec 32).toInt = 100000 from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      omega
  have hA : (BitVec.ofNat 32 (100000 * f.blockSize100k)).toInt =
      (100000 * f.blockSize100k : Nat) := toInt_ofNat32 _ (by omega)
  have hadd : (add true false (Bits.ofBitVec (10 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 (100000 * f.blockSize100k)))).run m₂ =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (10 + 100000 * f.blockSize100k)), m₂) := by
    rw [run_add_nsw ?_]
    · rw [show (10 : BitVec 32) = BitVec.ofNat 32 10 from rfl, ← BitVec.ofNat_add]
    · rw [BitVec.saddOverflow, hA, show (10 : BitVec 32).toInt = 10 from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      omega
  have cmp : BitVec.slt (BitVec.ofNat 32 (10 + 100000 * f.blockSize100k)) w =
      decide (10 + 100000 * f.blockSize100k < n) := by
    rw [BitVec.slt_eq_decide, hw, toInt_ofNat32 _ (by omega)]
    exact decide_eq_decide.mpr Int.ofNat_lt
  have h1847 : (step E (.g0 (.bb1847 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
      x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m₂ =
      .ok (.jump (if 10 + 100000 * f.blockSize100k < n then
        exitBlock L x (BitVec.ofInt 32 (-4)) else
        .g0 (.bb1857 (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.j x.t x.alphaSize x.nGroups
          x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
          x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m₂) := by
    change (bb1847 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
      x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr
      x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m₂ = _
    simp only [bb1847, run_bind, g56, l56, g40, l40, hmul, hadd, ok_bind, Bits.slt_ofBitVec, cmp,
      Bits.run_branch]
    by_cases c : 10 + 100000 * f.blockSize100k < n
    · simp only [c, decide_true, ↓reduceIte, run_pure]
      rfl
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  have own : Frame (Own L s) m' m₂ :=
    ((F.mono (GbW_scratch L)).mono (scratch_own L s)).trans (F2.mono (HdrFieldW_own L s))
  by_cases c : 10 + 100000 * f.blockSize100k < n
  · refine ⟨2, by omega, exitBlock L x (BitVec.ofInt 32 (-4)), m₂, fun fuel => ?_, own, ?_⟩
    · rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, htake']
      simp only [ok_bind]
      rw [run_step_succ, h1847, ite_eq_left c]
    · rw [show R = (.error .dataError, s1) from ite_eq_left c]
      exact ⟨x, rfl, (hf'.failed.frame F2 fun k c => by
        rcases c with c | c | c <;> (unfold Bytes at c; omega)).congr rfl rfl rfl rfl⟩
  have h1857 : (step E (.g0 (.bb1857 (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.j x.t
      x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
      x.gPerm))).run m₂ =
      .ok (.jump (labelBlock L { x with i := Bits.ofBitVec (0 : BitVec 32) } .mapping1), m₂) := by
    change (bb1857 E (Bits.ofBitVec (0 : BitVec 32)) L.dp L.pp x.j x.t
      x.alphaSize x.nGroups x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX
      x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase
      x.gPerm).run m₂ = _
    have lt : BitVec.slt (0 : BitVec 32) 16 = true := rfl
    simp only [bb1857, run_bind, Bits.slt_ofBitVec, lt, Bits.run_branch, ok_bind, ↓reduceIte,
      run_pure]
    rfl
  refine ⟨3, le_refl _, labelBlock L { x with i := Bits.ofBitVec (0 : BitVec 32) } .mapping1, m₂,
    fun fuel => ?_, own, ?_⟩
  · rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl, run_step_succ, htake']
    simp only [ok_bind]
    rw [run_step_succ, h1847, ite_eq_right c]
    simp only [ok_bind]
    rw [run_step_succ, h1857]
  · rw [show R = (.ok (.label .mapping1), { s1 with i := 0 }) from ite_eq_right c]
    have hinv := hf'.inv
    refine ⟨g, { x with i := Bits.ofBitVec (0 : BitVec 32) }, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact Inv.ofFields (by decide) (by decide) hinv.pos_le hinv.inEnd_le hinv.avail
        hinv.bsLive hinv.inUse16_size (hinv.level (by decide)) (hinv.arrays (by decide))
        (fun _ a => absurd a (by decide))
        (fun _ => by show n ≤ 10 + 100000 * f.blockSize100k; omega)
        (fun _ => by show (0 : Nat) < 16; omega)
    · refine ⟨hc2.congr rfl rfl rfl rfl rfl, ?_, ?_⟩
      · exact ⟨hr2.buff, hr2.live, hr2.availIn, hr2.totalLo, hr2.totalHi, hr2.cursor,
          fun l => let i := hr2.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      have keep : ∀ (o : Nat) (bs : List Byte), At m₁ L.db (L.d + o) bs →
          o + bs.length ≤ 56 ∨ 60 ≤ o → At m₂ L.db (L.d + o) bs := by
        intro o bs hv ho
        refine hv.put ?_
        simp only [enc32_length, Disj]
        omega
      have level := keep 40 _ (hf'.body.level (by decide)) (by rw [enc32_length]; omega)
      have crc := keep 3176 _ (hf'.body.blockCrc (by decide) (by decide)) (by omega)
      have rand := keep 20 _ (hf'.body.randomised (by decide) (by decide)) (by simp)
      refine
        { allocator := fun a => absurd a (by decide), level := fun _ => level,
          blockCrc := fun _ _ => crc, randomised := fun _ _ => rand,
          origPtr := fun _ _ => hv2, combinedCrc := fun a => absurd a (by decide),
          map1 := fun _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
          map2 := fun a => absurd a (by decide), seqToUnseq := fun a => absurd a (by decide),
          nInUse := fun a => absurd a (by decide), nGroups := fun a => absurd a (by decide),
          nSelectors := fun a => absurd a (by decide),
          selectorMtf := fun a => absurd a (by decide), selector := fun a => absurd a (by decide),
          coding := fun a => absurd a (by decide), row := fun a => absurd a (by decide),
          symbols := fun a => absurd a (by decide), run := fun a => absurd a (by decide),
          zvec := fun a => absurd a (by decide) }

/-! ## The last byte of the end marker -/

theorem armSpec_endhdr6 (E : Env) : ArmSpec E .endhdr6 10 := by
  intro _ L g x s m _ hi hr _ _
  let f := fill { s with pc := .endhdr6 } 8
  let R : Except Ret Next × PState :=
    if gbValue f 8 != 0x90 then (.error .dataError, gbDrop f 8)
    else (.ok (.label .ccrc1), { gbDrop f 8 with storedCombinedCRC := 0 })
  refine arm_take (nn := 8) (K := 8) (N := 2) (R := R)
    (by decide) (endhdr6_bits E L g x s m hi hr)
    (by
      have e : armF .endhdr6 = getBits .endhdr6 8 >>= fun uc =>
          Next.label <$> ((if uc != 0x90 then Machine.stop .dataError else pure Pc.ccrc1) >>=
            fun next => (modify fun a : PState => { a with storedCombinedCRC := 0 } : OM Unit)
              >>= fun _ => pure next) := by
        simp only [armF, arm, expect, map_bind, bind_assoc]
      rw [e, run_getBits_bind]
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      have t : ∀ (u : UInt32) (s2 : PState),
          (Next.label <$> ((if u != 0x90 then Machine.stop .dataError else pure Pc.ccrc1) >>=
            fun next => (modify fun a : PState => { a with storedCombinedCRC := 0 } : OM Unit)
              >>= fun _ => pure next)).run.run s2 =
          if u != 0x90 then (.error .dataError, s2)
          else (.ok (.label .ccrc1), { s2 with storedCombinedCRC := 0 }) := by
        intro u s2
        cases u != 0x90 <;> rfl
      exact t (gbValue f 8) (gbDrop f 8))
    fun h m' hf => ?_
  obtain ⟨m'', F, hc, hreader, htake⟩ := endhdr6_take E L g x f m' hf.core hf.reader
    hf.inv.bsLive h
  have hf' := hf.take F hc hreader
  have own : Frame (Own L s) m' m'' := (F.mono (GbW_scratch L)).mono (scratch_own L s)
  cases hv : gbValue f 8 != 0x90
  case true =>
    refine ⟨1, by omega, exitBlock L x (BitVec.ofInt 32 (-4)), m'', fun fuel => ?_, own, ?_⟩
    · rw [run_step_succ, htake, hv]
      rfl
    · rw [show R = (.error .dataError, gbDrop f 8) from ite_eq_left hv]
      exact ⟨x, rfl, hf'.failed⟩
  have hne : ¬ (gbValue f 8 != 0x90) = true := by rw [hv]; decide
  have hd := hc.dreg
  have ha := hc.dalign
  let m₃ := putBytes m'' L.db (L.d + 3180) (encode 32 (0 : BitVec 32))
  have F3 : Frame (HdrFieldW L) m'' m₃ := field_put 3180 _ (by rw [enc32_length]; omega)
  have hc3 := hc.frame_field F3
  have hr3 := hreader.frame_field hc F3
  have g3180 : (gep L.dp [3180]).run m'' = .ok (.mem L.db ((L.d : Int) + 3180), m'') :=
    run_gep1 hd 3180 (by omega) (by omega) (by omega) (by omega)
  have s3180 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 3180)) 4).run m'' =
      .ok ((), m₃) :=
    run_store32 (z := (L.d : Int) + 3180) (k := L.d + 3180) (a := 4) hd (by omega) (by omega)
      (by omega) (by omega)
  have h4481 : (step E (.g2 (.bb4481 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m'' =
      .ok (.jump (labelBlock L x .ccrc1), m₃) := by
    change (bb4481 E L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m'' = _
    simp only [bb4481, run_bind, g3180, s3180, ok_bind, run_pure]
    rfl
  refine ⟨2, le_refl _, labelBlock L x .ccrc1, m₃, fun fuel => ?_,
    own.trans (F3.mono (HdrFieldW_own L s)), ?_⟩
  · rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, htake, hv]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    rw [run_step_succ, h4481]
  · rw [show R = (.ok (.label .ccrc1), { gbDrop f 8 with storedCombinedCRC := 0 }) from
      ite_eq_right hne]
    have hinv := hf'.inv
    refine ⟨g, x, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact Inv.ofFields (by decide) (by decide) hinv.pos_le hinv.inEnd_le hinv.avail
        hinv.bsLive hinv.inUse16_size (hinv.level (by decide)) (hinv.arrays (by decide))
        (fun _ a => absurd a (by decide)) (fun a => absurd a (by decide))
        (fun a => absurd a (by decide))
    · refine ⟨hc3.congr rfl rfl rfl rfl rfl, ?_, Body.ofCombined (by decide) ?_ ?_⟩
      · exact ⟨hr3.buff, hr3.live, hr3.availIn, hr3.totalLo, hr3.totalHi, hr3.cursor,
          fun l => let i := hr3.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      · refine (hf'.body.level (by decide)).put ?_
        simp only [enc32_length, Disj]
        omega
      · exact at_put (hd.sub (o' := L.d + 3180) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length])

/-! ## The last byte of the block magic -/

/-- `s->currBlockNo`. -/
def BlockNoW (L : Layout) : Nat → Nat → Prop := Bytes L.db (L.d + 48) 4

theorem Core.bumpBlock {L g s m v} (h : Core L g s m) :
    Core L { g with currBlockNo := v } s (putBytes m L.db (L.d + 48) (encode 32 v)) := by
  have F : Frame (BlockNoW L) m (putBytes m L.db (L.d + 48) (encode 32 v)) :=
    (frame_put m L.db (L.d + 48) (encode 32 v)).mono fun _ _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, by rwa [enc32_length] at h3⟩
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 48 ∨ L.d + 52 ≤ o) →
      At (putBytes m L.db (L.d + 48) (encode 32 v)) L.db o bs := by
    intro o bs ha _ h1
    refine ha.put ?_
    simp only [enc32_length, Disj]
    omega
  have keepP : ∀ o (p : Ptr), At m L.db o (encodePtr p) → L.d ≤ o →
      (o + 8 ≤ L.d + 48 ∨ L.d + 52 ≤ o) →
      At (putBytes m L.db (L.d + 48) (encode 32 v)) L.db o (encodePtr p) := fun o p ha h0 h1 =>
    keep o _ ha h0 (by rw [encodePtr_length]; exact h1)
  refine
    { dreg := F.reg h.dreg, sreg := F.reg h.sreg, preg := F.reg h.preg, dalign := h.dalign,
      salign := h.salign, talign := h.talign, ds := h.ds, pd := h.pd, ps := h.ps,
      ttReg := fun a => ⟨F.reg (h.ttReg a).1, (h.ttReg a).2⟩,
      llReg := fun a => ⟨F.reg (h.llReg a).1, (h.llReg a).2⟩,
      ll4Reg := fun a => ⟨F.reg (h.ll4Reg a).1, (h.ll4Reg a).2⟩,
      ll4Bits := fun a => ?_,
      strm := keepP _ _ h.strm (by omega) (by omega),
      currBlockNo := at_put (h.dreg.sub (o' := L.d + 48) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length]),
      verbosity := keep _ _ h.verbosity (by omega) (by rw [enc32_length]; omega),
      combinedCRC := keep _ _ h.combinedCRC (by omega) (by rw [enc32_length]; omega),
      small := keep _ _ h.small (by omega) (by simp only [List.length_singleton]; omega),
      tt := keepP _ _ h.tt (by omega) (by omega),
      ll16 := keepP _ _ h.ll16 (by omega) (by omega),
      ll4 := keepP _ _ h.ll4 (by omega) (by omega) }
  refine h.frame_ll4 F (fun b k c => Or.inl ?_) a
  unfold BlockNoW Bytes at c
  unfold Bytes
  omega

theorem armSpec_blkhdr6 (E : Env) : ArmSpec E .blkhdr6 12 := by
  intro hcallees L g x s m _ hi hr henv hbn
  let f := fill { s with pc := .blkhdr6 } 8
  let R : Except Ret Next × PState :=
    if gbValue f 8 != 0x59 then (.error .dataError, gbDrop f 8)
    else (.ok (.label .bcrc1), { gbDrop f 8 with storedBlockCRC := 0 })
  refine arm_take (nn := 8) (K := 8) (N := 4) (R := R)
    (by decide) (blkhdr6_bits E L g x s m hi hr)
    (by
      have e : armF .blkhdr6 = getBits .blkhdr6 8 >>= fun uc =>
          Next.label <$> ((if uc != 0x59 then Machine.stop .dataError else pure Pc.bcrc1) >>=
            fun next => (modify fun a : PState => { a with storedBlockCRC := 0 } : OM Unit)
              >>= fun _ => pure next) := by
        simp only [armF, arm, expect, map_bind, bind_assoc]
      rw [e, run_getBits_bind]
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      have t : ∀ (u : UInt32) (s2 : PState),
          (Next.label <$> ((if u != 0x59 then Machine.stop .dataError else pure Pc.bcrc1) >>=
            fun next => (modify fun a : PState => { a with storedBlockCRC := 0 } : OM Unit)
              >>= fun _ => pure next)).run.run s2 =
          if u != 0x59 then (.error .dataError, s2)
          else (.ok (.label .bcrc1), { s2 with storedBlockCRC := 0 }) := by
        intro u s2
        cases u != 0x59 <;> rfl
      exact t (gbValue f 8) (gbDrop f 8))
    fun h m' hf => ?_
  have hbl : f.bsLive < 32 := hf.inv.bsLive
  obtain ⟨m'', F, hc, hreader, htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (fun v => do
      let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (89 : BitVec 32))
      if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
      else pure (.jump (.g0 (.bb1241 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn
        x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))))
    f m' hf.core hf.reader hbl h (by decide) (by decide)
  have hf' := hf.take F hc hreader
  have own : Frame (Own L s) m' m'' := (F.mono (GbW_scratch L)).mono (scratch_own L s)
  have htake' : (step E (.g0 (.bb1176 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m' =
      .ok (.jump (if gbValue f 8 != 0x59 then exitBlock L x (BitVec.ofInt 32 (-4)) else
        .g0 (.bb1241 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
          x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn
          x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)), m'') := by
    have e : step E (.g0 (.bb1176 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
        x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
        x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) =
        gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
          let c := Bits.ne ((v.setWidth 8).setWidth 32) (Bits.ofBitVec (89 : BitVec 32))
          if (← c.branch) then pure (.jump (exitBlock L x (BitVec.ofInt 32 (-4))))
          else pure (.jump (.g0 (.bb1241 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups
            x.nSelectors x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N
            x.curr x.zt x.zn x.zvec x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)))) := rfl
    rw [e, htake]
    simp only [run_bind, Bits.setWidth_ofBitVec, Bits.ne_ofBitVec, Bits.run_branch, ok_bind]
    rw [show (89 : BitVec 32) = BitVec.ofNat 32 89 from rfl,
      header_uchar_ne _ (gbValue_lt f 8 (by omega) (by omega)) 89 (by decide),
      show Nat.toUInt32 89 = 0x59 from rfl]
    cases gbValue f 8 != 0x59 <;> rfl
  cases hv : gbValue f 8 != 0x59
  case true =>
    refine ⟨1, by omega, exitBlock L x (BitVec.ofInt 32 (-4)), m'', fun fuel => ?_, own, ?_⟩
    · rw [run_step_succ, htake', hv]
      rfl
    · rw [show R = (.error .dataError, gbDrop f 8) from ite_eq_left hv]
      exact ⟨x, rfl, hf'.failed⟩
  have hne : ¬ (gbValue f 8 != 0x59) = true := by rw [hv]; decide
  -- `s->currBlockNo++` and the test of `s->verbosity`
  have hd := hc.dreg
  have ha := hc.dalign
  let w : BitVec 32 := g.currBlockNo + 1
  let g' : Ghost := { g with currBlockNo := w }
  let m₃ := putBytes m'' L.db (L.d + 48) (encode 32 w)
  have F3 : Frame (BlockNoW L) m'' m₃ :=
    (frame_put m'' L.db (L.d + 48) (encode 32 w)).mono fun _ _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, by rwa [enc32_length] at h3⟩
  have hc3 : Core L g' (gbDrop f 8) m₃ := hc.bumpBlock
  have hd3 := hc3.dreg
  have ownB : ∀ b k, BlockNoW L b k → Own L s b k := by
    intro b k c
    refine Or.inl ?_
    unfold BlockNoW Bytes at c
    unfold Bytes
    omega
  have g48 : (gep L.dp [48]).run m'' = .ok (.mem L.db ((L.d : Int) + 48), m'') :=
    run_gep1 hd 48 (by omega) (by omega) (by omega) (by omega)
  have l48 : (load 32 (.mem L.db ((L.d : Int) + 48)) 8).run m'' =
      .ok (Bits.ofBitVec g.currBlockNo, m'') :=
    run_load32 (z := (L.d : Int) + 48) (k := L.d + 48) (a := 8) hd (by omega) hc.currBlockNo
      (by omega)
  have hmax : g.currBlockNo.toInt ≠ 2147483647 := fun e =>
    hbn rfl (BitVec.eq_of_toInt_eq (e.trans (by decide)))
  have hinc : (add true false (Bits.ofBitVec g.currBlockNo)
      (Bits.ofBitVec (1 : BitVec 32))).run m'' = .ok (Bits.ofBitVec w, m'') := by
    rw [run_add_nsw ?_]
    have hb := @BitVec.toInt_lt 32 g.currBlockNo
    have lb := @BitVec.le_toInt 32 g.currBlockNo
    rw [BitVec.saddOverflow, show (1 : BitVec 32).toInt = 1 from rfl]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
    omega
  have s48 : (store (Bits.ofBitVec w) (.mem L.db ((L.d : Int) + 48)) 8).run m'' =
      .ok ((), m₃) :=
    run_store32 (z := (L.d : Int) + 48) (k := L.d + 48) (a := 8) hd (by omega) (by omega)
      (by omega) (by omega)
  have g52 : (gep L.dp [52]).run m₃ = .ok (.mem L.db ((L.d : Int) + 52), m₃) :=
    run_gep1 hd3 52 (by omega) (by omega) (by omega) (by omega)
  have l52 : (load 32 (.mem L.db ((L.d : Int) + 52)) 4).run m₃ =
      .ok (Bits.ofBitVec g.verbosity, m₃) :=
    run_load32 (z := (L.d : Int) + 52) (k := L.d + 52) (a := 4) hd3 (by omega) hc3.verbosity
      (by omega)
  let printB : Label := .g0 (.bb1248 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
    x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
  let clearB : Label := .g0 (.bb1253 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
    x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
    x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)
  have h1241 : (step E (.g0 (.bb1241 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m'' =
      .ok (.jump (if BitVec.sle (2 : BitVec 32) g.verbosity then printB else clearB), m₃) := by
    change (bb1241 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m'' = _
    simp only [bb1241, run_bind, g48, l48, hinc, s48, g52, l52, ok_bind, Bits.sle_ofBitVec,
      Bits.run_branch]
    cases BitVec.sle (2 : BitVec 32) g.verbosity <;> rfl
  have hstate : At m₃ L.db (L.d + 8) (encode 32 (pcCode .blkhdr6)) := by
    refine hf'.state.put ?_
    simp only [enc32_length, Disj]
    omega
  -- `bb1253` clears the block CRC
  let m₄ := putBytes m₃ L.db (L.d + 3176) (encode 32 (0 : BitVec 32))
  have F4 : Frame (HdrFieldW L) m₃ m₄ := field_put 3176 _ (by rw [enc32_length]; omega)
  have g3176 : (gep L.dp [3176]).run m₃ = .ok (.mem L.db ((L.d : Int) + 3176), m₃) :=
    run_gep1 hd3 3176 (by omega) (by omega) (by omega) (by omega)
  have s3176 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 3176)) 8).run m₃ =
      .ok ((), m₄) :=
    run_store32 (z := (L.d : Int) + 3176) (k := L.d + 3176) (a := 8) hd3 (by omega) (by omega)
      (by omega) (by omega)
  have h1253 : (step E clearB).run m₃ = .ok (.jump (labelBlock L x .bcrc1), m₄) := by
    change (bb1253 E L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm).run m₃ = _
    simp only [bb1253, run_bind, g3176, s3176, ok_bind, run_pure]
    rfl
  have own4 : Frame (Own L s) m' m₄ :=
    (own.trans (F3.mono ownB)).trans (F4.mono (HdrFieldW_own L s))
  have post : Post .blkhdr6 L g R.1 R.2 (labelBlock L x .bcrc1) m₄ := by
    rw [show R = (.ok (.label .bcrc1), { gbDrop f 8 with storedBlockCRC := 0 }) from
      ite_eq_right hne]
    have hinv := hf'.inv
    have hc4 := hc3.frame_field F4
    have hreader3 : Reader L g' (gbDrop f 8) m₃ := by
      have r := hreader.frame hc (W := BlockNoW L) F3
      have hds := hc.ds
      unfold Disj at hds
      have keep : ∀ b o bs, At m'' b o bs →
          Disj L.db (L.d + 48) 4 b o bs.length → At m₃ b o bs := by
        intro b o bs hv hd'
        refine hv.put ?_
        rw [enc32_length]
        unfold Disj at hd' ⊢
        omega
      refine
        { buff := keep _ _ _ hreader.buff (by simp only [enc32_length, Disj]; omega),
          live := keep _ _ _ hreader.live (by simp only [enc32_length, Disj]; omega),
          availIn := keep _ _ _ hreader.availIn (by simp only [enc32_length, Disj]; omega),
          totalLo := keep _ _ _ hreader.totalLo (by simp only [enc32_length, Disj]; omega),
          totalHi := keep _ _ _ hreader.totalHi (by simp only [enc32_length, Disj]; omega),
          cursor := hreader.cursor.keep fun o bs hv h1 h2 =>
            keep _ _ _ hv (by unfold Disj; omega),
          input := fun l => ?_ }
      have i := hreader.input l
      obtain ⟨o, ho, hl, hs⟩ := i.obj
      obtain ⟨o', q1, q2, _, _, q3, _⟩ := F3.obj _ _ ho
      refine ⟨⟨o', q1, q2.trans hl, by omega⟩, fun k k1 k2 => ?_, i.d, i.s_, i.work⟩
      refine keep _ _ _ (i.bytes k k1 k2) ?_
      have := i.d
      simp only [Disj, List.length_singleton] at this ⊢
      omega
    have hr4 := hreader3.frame_field hc3 F4
    refine ⟨g', x, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact Inv.ofFields (by decide) (by decide) hinv.pos_le hinv.inEnd_le hinv.avail
        hinv.bsLive hinv.inUse16_size (hinv.level (by decide)) (hinv.arrays (by decide))
        (fun a => absurd a (by decide)) (fun a => absurd a (by decide))
        (fun a => absurd a (by decide))
    · refine ⟨hc4.congr rfl rfl rfl rfl rfl, ?_, Body.ofCrc (by decide) (by decide) ?_ ?_⟩
      · exact ⟨hr4.buff, hr4.live, hr4.availIn, hr4.totalLo, hr4.totalHi, hr4.cursor,
          fun l => let i := hr4.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      · refine ((hf'.body.level (by decide)).put ?_).put ?_ <;>
          simp only [enc32_length, Disj] <;> omega
      · exact at_put (hd3.sub (o' := L.d + 3176) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length])
  by_cases verbose : BitVec.sle (2 : BitVec 32) g.verbosity
  case neg =>
    refine ⟨3, by omega, labelBlock L x .bcrc1, m₄, fun fuel => ?_, own4, post⟩
    rw [show fuel + 3 = fuel + 1 + 1 + 1 from rfl, run_step_succ, htake', hv]
    simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
    rw [run_step_succ, h1241, ite_eq_right verbose]
    simp only [ok_bind]
    rw [run_step_succ, h1253]
  have h2 : 2 ≤ g.verbosity.toInt := by
    rw [BitVec.sle_eq_decide, show (2 : BitVec 32).toInt = 2 from rfl] at verbose
    exact of_decide_eq_true verbose
  have pg : PrintGlobals E (Reach L s) m₃ := by
    have F03 : Frame (Reach L s) m m₃ :=
      ((hf.frame.mono (scratch_own L s)).trans (own.trans (F3.mono ownB))).mono
        fun _ _ => Or.inl
    exact (henv.printing (Or.inl rfl) h2).frame F03
  have h1248 := print_header_run (L := L) hcallees pg x hd3 ha hc3.currBlockNo
  refine ⟨4, le_refl _, labelBlock L x .bcrc1, m₄, fun fuel => ?_, own4, post⟩
  rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 from rfl, run_step_succ, htake', hv]
  simp only [ok_bind, Bool.false_eq_true, ↓reduceIte]
  rw [run_step_succ, h1241, ite_eq_left verbose]
  simp only [ok_bind]
  rw [run_step_succ, show (step E printB).run m₃ = .ok (.jump clearB, m₃) from h1248]
  simp only [ok_bind]
  rw [run_step_succ, h1253]

end Bzip2.Bridge.Fn.BZ2_decompress
