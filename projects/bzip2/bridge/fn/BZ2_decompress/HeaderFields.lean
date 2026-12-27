import fn.BZ2_decompress.HeaderCommon

/-!
# The bytes shifted into `storedBlockCRC`, `origPtr` and `storedCombinedCRC`

`bcrc1` to `bcrc4` (`decompress.c:242-249`), `randbit` (`decompress.c:251`), `origptr1` to
`origptr3` (`decompress.c:253-264`) and `ccrc1` to `ccrc4` (`decompress.c:601-612`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Oracle.Stream.Decompress.Parser

/-- A byte, truncated and zero-extended again. -/
theorem byte_word (u : UInt32) (h : u.toNat < 256) :
    (u.toBitVec.setWidth 8).setWidth 32 = u.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
  omega

/-- What follows the taking of a byte that is shifted into the field at `off`. -/
def shiftK (L : Layout) (off : Nat) (al : Nat) (nxt : Label) :
    Bits 32 → M (Step Label (Bits 32)) := fun v => do
  let a ← gep L.dp [(off : Int)]
  let w ← load 32 a al
  let sh ← shl false false w (Bits.ofBitVec (8 : BitVec 32))
  let b ← gep L.dp [(off : Int)]
  store (sh ||| (v.setWidth 8).setWidth 32) b al
  pure (.jump nxt)

/-- The byte-taking block of a shifted field. -/
theorem shift_take {L : Layout} {g : Ghost} {s : PState} {m : Mem} (hc : Core L g s m)
    (hr : Reader L g s m) (hbl : s.bsLive < 32) (h : 8 ≤ s.bsLive) (off al : Nat)
    (w : BitVec 32) (hoff : off = 56 ∨ off = 3176 ∨ off = 3180)
    (hal : al = 4 ∨ al = 8 ∧ off % 8 = 0) (hv : At m L.db (L.d + off) (encode 32 w))
    (nxt : Label) :
    ∃ m₁, Frame (GbW L) m m₁ ∧ Core L g (gbDrop s 8) m₁ ∧ Reader L g (gbDrop s 8) m₁ ∧
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (shiftK L off al nxt)).run m =
        .ok (.jump nxt, putBytes m₁ L.db (L.d + off)
          (encode 32 ((w <<< 8) ||| (gbValue s 8).toBitVec))) := by
  obtain ⟨m₁, F, hc', hr', htake⟩ := gbTake_run (L := L) (g := g) (nn := 8) (mask := 255)
    (shiftK L off al nxt) s m hc hr hbl h (by decide) (by decide)
  refine ⟨m₁, F, hc', hr', ?_⟩
  have hds := hc.ds
  unfold Disj at hds
  have hv' : At m₁ L.db (L.d + off) (encode 32 w) := by
    refine F.at_ hv fun k k1 k2 c => ?_
    rw [enc32_length] at k2
    unfold GbW Bytes at c
    omega
  rw [htake]
  unfold shiftK
  simp only [Bits.setWidth_ofBitVec]
  rw [byte_word _ (gbValue_lt s 8 (by omega) (by omega))]
  exact shiftStore_run hc'.dreg hc'.dalign off al w _ (by omega) (by omega) hal hv' nxt

/-! ## `Body` and `Inv` of the labels here -/

theorem Body.ofCrc {L g q x s m} (lo : 10 ≤ idx q) (hi : idx q ≤ 14)
    (level : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k)))
    (crc : At m L.db (L.d + 3176) (encode 32 s.storedBlockCRC.toBitVec)) :
    Body L g q x s m := by
  refine
    { allocator := fun a => ?_, level := fun _ => level,
      blockCrc := fun _ _ => crc, randomised := fun a b => ?_,
      origPtr := fun a b => ?_, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

theorem Body.ofOrig {L g q x s m} (lo : 15 ≤ idx q) (hi : idx q ≤ 17)
    (level : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k)))
    (crc : At m L.db (L.d + 3176) (encode 32 s.storedBlockCRC.toBitVec))
    (rand : At m L.db (L.d + 20) [boolByte s.blockRandomised])
    (orig : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 s.origPtr))) :
    Body L g q x s m := by
  refine
    { allocator := fun a => ?_, level := fun _ => level,
      blockCrc := fun _ _ => crc, randomised := fun _ _ => rand,
      origPtr := fun _ _ => orig, combinedCrc := fun a => ?_, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

theorem Body.ofCombined {L g q x s m} (lo : 37 ≤ idx q)
    (level : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 s.blockSize100k)))
    (crc : At m L.db (L.d + 3180) (encode 32 s.storedCombinedCRC.toBitVec)) :
    Body L g q x s m := by
  refine
    { allocator := fun a => ?_, level := fun _ => level,
      blockCrc := fun a b => ?_, randomised := fun a b => ?_,
      origPtr := fun a b => ?_, combinedCrc := fun _ => crc, map1 := fun a => ?_,
      map2 := fun a => ?_, seqToUnseq := fun a b => ?_, nInUse := fun a b => ?_,
      nGroups := fun a b => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, zvec := fun a => ?_ }
  all_goals exact absurd a (by omega)

/-- `Inv` at a label of the headers after `magic4` (and of the trailer), from the facts that
do not depend on the label. -/
theorem Inv.ofFields {q : Pc} {s : PState} (hq : 4 ≤ idx q) (hq' : idx q ≤ 18 ∨ 32 ≤ idx q)
    (pos_le : s.pos ≤ s.inEnd) (inEnd_le : s.inEnd ≤ s.inp.size)
    (avail : s.inEnd - s.pos < 2 ^ 32) (bsLive : s.bsLive < 32)
    (inUse16_size : s.inUse16.size = 16)
    (level : 1 ≤ s.blockSize100k ∧ s.blockSize100k ≤ 9)
    (arrays : s.hasTt = !s.small ∧ s.hasLl16 = s.small ∧ s.hasLl4 = s.small)
    (read : 15 ≤ idx q → idx q ≤ 17 → s.origPtr < 256 ^ (idx q - 15))
    (orig : idx q = 18 → s.origPtr ≤ 10 + 100000 * s.blockSize100k)
    (map1 : idx q = 18 → s.i < 16) : Inv q s := by
  refine
    { pos_le, inEnd_le, avail, bsLive, inUse16_size, level := fun _ => level,
      noArrays := fun a => ?_, arrays := fun _ => arrays, origPtrRead := read,
      origPtr := fun a b => orig (by omega), map1 := fun a => ⟨map1 a, inUse16_size⟩,
      map2 := fun a => ?_, used := fun a b => ?_, nGroups := fun a b => ?_,
      nSelectorsRead := fun a => ?_, nSelectors := fun a b => ?_, selectorMtf := fun a => ?_,
      selector := fun a b => ?_, coding := fun a b => ?_, row := fun a b => ?_,
      symbols := fun a b => ?_, run := fun a => ?_, first := fun a b => ?_,
      further := fun a => ?_, finish := fun a => by cases a }
  all_goals exact absurd a (by omega)

/-! ## The block CRC -/

theorem arm_bcrc {E : Env} {pc q : Pc} {T : Label} (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hi : Inv pc s)
    (hp : 10 ≤ idx pc) (hp' : idx pc ≤ 13) (hq : 10 ≤ idx q) (hq' : idx q ≤ 14)
    (bits : ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g pc x s (fill { s with pc := pc } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := pc } 8).bsLive then T else exitBlock L x 0)).run m')
    (hstep : step E T = gbTake L.dp (BitVec.ofNat 32 8) 255
      (shiftK L 3176 8 (labelBlock L x q)))
    (harmF : armF pc = getBits pc 8 >>= fun uc => Next.label <$>
      ((modify fun a : PState =>
        { a with storedBlockCRC := (a.storedBlockCRC <<< 8) ||| uc } : OM Unit) >>=
        fun _ => pure q))
    (hne : pc ≠ .magic4) (hne' : pc ≠ .blkhdr6) :
    ∃ k ≤ 9, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m' := by
  let f := fill { s with pc := pc } 8
  refine arm_take (nn := 8) (K := 8) (N := 1)
    (R := (.ok (.label q), { gbDrop f 8 with
      storedBlockCRC := (f.storedBlockCRC <<< 8) ||| gbValue f 8 }))
    hne bits (by rw [harmF, run_getBits_bind]; rfl) fun h m' hf => ?_
  obtain ⟨m₁, F, hc, hr, run⟩ := shift_take hf.core hf.reader hf.inv.bsLive h 3176 8
    f.storedBlockCRC.toBitVec (by omega) (by omega)
    (hf.body.blockCrc (by omega) (by omega)) (labelBlock L x q)
  have hf' := hf.take F hc hr
  have hcrc : (f.storedBlockCRC.toBitVec <<< 8) ||| (gbValue f 8).toBitVec =
      ((f.storedBlockCRC <<< 8) ||| gbValue f 8).toBitVec := rfl
  rw [hcrc] at run
  have F2 : Frame (HdrFieldW L) m₁ (putBytes m₁ L.db (L.d + 3176)
      (encode 32 ((f.storedBlockCRC <<< 8) ||| gbValue f 8).toBitVec)) :=
    field_put 3176 _ (by rw [enc32_length]; omega)
  have hc2 := hc.frame_field F2
  have hr2 := hr.frame_field hc F2
  refine ⟨1, le_refl _, labelBlock L x q, _, fun fuel => ?_,
    (F.mono (GbW_scratch L)).mono (scratch_own L s) |>.trans (F2.mono (HdrFieldW_own L s)), ?_⟩
  · rw [run_step_succ, hstep, run]
  · have hinv := hf'.inv
    refine ⟨g, x, (ite_eq_right hne').symm, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact Inv.ofFields (by omega) (by omega) hinv.pos_le hinv.inEnd_le hinv.avail hinv.bsLive
        hinv.inUse16_size (hinv.level (by omega)) (hinv.arrays (by omega))
        (fun _ _ => by omega) (fun _ => by omega) (fun _ => by omega)
    · refine ⟨hc2.congr rfl rfl rfl rfl rfl, ?_, ?_⟩
      · exact ⟨hr2.buff, hr2.live, hr2.availIn, hr2.totalLo, hr2.totalHi, hr2.cursor,
          fun l => let i := hr2.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      · refine Body.ofCrc hq hq' ?_ (at_put (hc.dreg.sub (o' := L.d + 3176) (n' := 4)
          (by omega) (by omega)) (by rw [enc32_length]))
        refine F2.at_ (hf'.body.level (by omega)) fun k k1 k2 c => ?_
        rw [enc32_length] at k2
        unfold HdrFieldW Bytes at c
        omega

theorem armSpec_bcrc1 (E : Env) : ArmSpec E .bcrc1 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_bcrc (q := .bcrc2) L g x s m hi (by decide) (by decide) (by decide) (by decide)
    (bcrc1_bits E L g x s m hi hr) rfl (by simp only [armF, arm, blockCrcByte, map_bind]) (by decide)
    (by decide)

theorem armSpec_bcrc2 (E : Env) : ArmSpec E .bcrc2 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_bcrc (q := .bcrc3) L g x s m hi (by decide) (by decide) (by decide) (by decide)
    (bcrc2_bits E L g x s m hi hr) rfl (by simp only [armF, arm, blockCrcByte, map_bind]) (by decide)
    (by decide)

theorem armSpec_bcrc3 (E : Env) : ArmSpec E .bcrc3 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_bcrc (q := .bcrc4) L g x s m hi (by decide) (by decide) (by decide) (by decide)
    (bcrc3_bits E L g x s m hi hr) rfl (by simp only [armF, arm, blockCrcByte, map_bind]) (by decide)
    (by decide)

theorem armSpec_bcrc4 (E : Env) : ArmSpec E .bcrc4 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_bcrc (q := .randbit) L g x s m hi (by decide) (by decide) (by decide) (by decide)
    (bcrc4_bits E L g x s m hi hr) rfl (by simp only [armF, arm, blockCrcByte, map_bind]) (by decide)
    (by decide)

/-! ## The randomised bit -/

theorem armSpec_randbit (E : Env) : ArmSpec E .randbit 9 := by
  intro _ L g x s m _ hi hr _ _
  let f := fill { s with pc := .randbit } 1
  refine arm_take (nn := 1) (K := 8) (N := 1)
    (R := (.ok (.label .origptr1), { gbDrop f 1 with
      blockRandomised := gbValue f 1 == 1, origPtr := 0 }))
    (by decide) (randbit_bits E L g x s m hi hr)
    (by
      have e : armF .randbit = getBits .randbit 1 >>= fun b => Next.label <$>
          ((modify fun a : PState =>
            { a with blockRandomised := b == 1, origPtr := 0 } : OM Unit) >>=
            fun _ => pure Pc.origptr1) := by
        simp only [armF, arm, map_bind]
      rw [e, run_getBits_bind]; rfl)
    fun h m' hf => ?_
  have hbl : f.bsLive < 32 := hf.inv.bsLive
  obtain ⟨m₁, F, hc, hreader, htake⟩ := gbTake_run (L := L) (g := g) (nn := 1) (mask := 1)
    (fun v => do
      let a ← gep L.dp [20]
      store (v.setWidth 8) a 4
      let b ← gep L.dp [56]
      store (Bits.ofBitVec (0 : BitVec 32)) b 8
      pure (.jump (labelBlock L x .origptr1)))
    f m' hf.core hf.reader hbl h (by decide) (by decide)
  have hf' := hf.take F hc hreader
  have hlt := gbValue_lt f 1 (by omega) (by omega)
  have hbit : (gbValue f 1).toBitVec.setWidth 8 =
      (if gbValue f 1 == 1 then 1 else 0 : BitVec 8) := by
    generalize gbValue f 1 = u at hlt ⊢
    have : u = 0 ∨ u = 1 := by
      have h2 : u.toNat = 0 ∨ u.toNat = 1 := by omega
      rcases h2 with h2 | h2
      · exact Or.inl (UInt32.toNat_inj.mp h2)
      · exact Or.inr (UInt32.toNat_inj.mp h2)
    rcases this with rfl | rfl <;> rfl
  let m₂ := putBytes m₁ L.db (L.d + 20) [boolByte (gbValue f 1 == 1)]
  let m₃ := putBytes m₂ L.db (L.d + 56) (encode 32 (0 : BitVec 32))
  have hd := hc.dreg
  have hd2 : Reg m₂ L.db L.d 64144 := hd.put
  have ha := hc.dalign
  have g20 : (gep L.dp [20]).run m₁ = .ok (.mem L.db ((L.d : Int) + 20), m₁) :=
    run_gep1 hd 20 (by omega) (by omega) (by omega) (by omega)
  have s20 : (store (Bits.ofBitVec ((gbValue f 1).toBitVec.setWidth 8))
      (.mem L.db ((L.d : Int) + 20)) 4).run m₁ = .ok ((), m₂) := by
    rw [hbit]
    have e : encode 8 ((if gbValue f 1 == 1 then 1 else 0 : BitVec 8)) =
        [boolByte (gbValue f 1 == 1)] := by
      simp [encode, List.range_succ, boolByte]
    unfold store
    rw [bytes_ofBitVec, e]
    exact run_storeBytes' (z := (L.d : Int) + 20) (k := L.d + 20) (a := 4) hd (by omega)
      (by omega) (by simp only [List.length_singleton]; omega) (by omega)
  have g56 : (gep L.dp [56]).run m₂ = .ok (.mem L.db ((L.d : Int) + 56), m₂) :=
    run_gep1 hd2 56 (by omega) (by omega) (by omega) (by omega)
  have s56 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d : Int) + 56)) 8).run m₂ =
      .ok ((), m₃) :=
    run_store32 (z := (L.d : Int) + 56) (k := L.d + 56) (a := 8) hd2 (by omega) (by omega)
      (by omega) (by omega)
  have F2 : Frame (HdrFieldW L) m₁ m₂ := field_put 20 _ (by simp)
  have F3 : Frame (HdrFieldW L) m₂ m₃ := field_put 56 _ (by rw [enc32_length]; omega)
  have F23 := F2.trans F3
  have hc3 := hc.frame_field F23
  have hr3 := hreader.frame_field hc F23
  have hstep : step E (.g0 (.bb1557 L.dp L.pp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors
      x.EOB x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec
      x.zj x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) =
      gbTake L.dp (BitVec.ofNat 32 1) 1 (fun v => do
        let a ← gep L.dp [20]
        store (v.setWidth 8) a 4
        let b ← gep L.dp [56]
        store (Bits.ofBitVec (0 : BitVec 32)) b 8
        pure (.jump (labelBlock L x .origptr1))) := rfl
  refine ⟨1, le_refl _, labelBlock L x .origptr1, m₃, fun fuel => ?_,
    (F.mono (GbW_scratch L)).mono (scratch_own L s) |>.trans (F23.mono (HdrFieldW_own L s)), ?_⟩
  · rw [run_step_succ, hstep, htake]
    simp only [run_bind, Bits.setWidth_ofBitVec, g20, s20, g56, s56, ok_bind, run_pure]
  · have hinv := hf'.inv
    refine ⟨g, x, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact Inv.ofFields (by decide) (by decide) hinv.pos_le hinv.inEnd_le hinv.avail hinv.bsLive
        hinv.inUse16_size (hinv.level (by decide)) (hinv.arrays (by decide))
        (fun _ _ => by show 0 < 256 ^ 0; omega) (fun a => absurd a (by decide))
        (fun a => absurd a (by decide))
    · refine ⟨hc3.congr rfl rfl rfl rfl rfl, ?_, ?_⟩
      · exact ⟨hr3.buff, hr3.live, hr3.availIn, hr3.totalLo, hr3.totalHi, hr3.cursor,
          fun l => let i := hr3.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      have keep : ∀ (o : Nat) (v : BitVec 32), At m₁ L.db (L.d + o) (encode 32 v) →
          o = 40 ∨ o = 3176 → At m₃ L.db (L.d + o) (encode 32 v) := by
        intro o v hv ho
        refine (hv.put ?_).put ?_ <;>
          simp only [enc32_length, List.length_singleton, Disj] <;> omega
      refine Body.ofOrig (by decide) (by decide)
        (keep 40 _ (hf'.body.level (by decide)) (Or.inl rfl))
        (keep 3176 _ (hf'.body.blockCrc (by decide) (by decide)) (Or.inr rfl)) ?_
        (at_put (hd2.sub (o' := L.d + 56) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length]))
      refine (at_put (hd.sub (o' := L.d + 20) (n' := 1) (by omega) (by omega))
        (by simp)).put ?_
      simp only [enc32_length, List.length_singleton, Disj]
      omega

/-! ## `origPtr` -/

/-- The shift of a byte into `origPtr`, which stays below `2^24`. -/
theorem orig_shift (n : Nat) (u : UInt32) (hn : n < 2 ^ 16) (hu : u.toNat < 256) :
    (BitVec.ofNat 32 n <<< 8) ||| u.toBitVec = BitVec.ofNat 32 (n * 256 + u.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n * 2 ^ 8 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show n * 256 + u.toNat < 2 ^ 32 by omega),
    show n * 2 ^ 8 = 2 ^ 8 * n by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega : u.toNat < 2 ^ 8)]
  omega

theorem arm_orig {E : Env} {pc q : Pc} {T : Label} (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hi : Inv pc s)
    (hp : 15 ≤ idx pc) (hp' : idx pc ≤ 16) (hq : idx q = idx pc + 1)
    (bits : ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g pc x s (fill { s with pc := pc } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := pc } 8).bsLive then T else exitBlock L x 0)).run m')
    (hstep : step E T = gbTake L.dp (BitVec.ofNat 32 8) 255
      (shiftK L 56 8 (labelBlock L x q)))
    (harmF : armF pc = getBits pc 8 >>= fun uc => Next.label <$>
      ((modify fun a : PState =>
        { a with origPtr := a.origPtr * 256 + uc.toNat } : OM Unit) >>= fun _ => pure q))
    (hne : pc ≠ .magic4) (hne' : pc ≠ .blkhdr6) :
    ∃ k ≤ 9, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m' := by
  let f := fill { s with pc := pc } 8
  refine arm_take (nn := 8) (K := 8) (N := 1)
    (R := (.ok (.label q), { gbDrop f 8 with
      origPtr := f.origPtr * 256 + (gbValue f 8).toNat }))
    hne bits (by rw [harmF, run_getBits_bind]; rfl) fun h m' hf => ?_
  have hbl : f.bsLive < 32 := hf.inv.bsLive
  have hu : (gbValue f 8).toNat < 256 := gbValue_lt f 8 (by omega) (by omega)
  have hread := hf.inv.origPtrRead (by omega) (by omega)
  have hpow : f.origPtr < 2 ^ 8 ∧ idx pc = 16 ∨ f.origPtr = 0 ∧ idx pc = 15 := by
    have : idx pc = 15 ∨ idx pc = 16 := by omega
    rcases this with e | e
    · rw [e] at hread
      exact Or.inr ⟨Nat.lt_one_iff.mp hread, e⟩
    · rw [e] at hread
      exact Or.inl ⟨hread, e⟩
  have h16 : f.origPtr < 2 ^ 16 := by rcases hpow with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
  obtain ⟨m₁, F, hc, hr, run⟩ := shift_take hf.core hf.reader hbl h 56 8
    (BitVec.ofNat 32 f.origPtr) (by omega) (by omega)
    (hf.body.origPtr (by omega) (by omega)) (labelBlock L x q)
  have hf' := hf.take F hc hr
  rw [orig_shift _ _ h16 hu] at run
  have F2 : Frame (HdrFieldW L) m₁ (putBytes m₁ L.db (L.d + 56)
      (encode 32 (BitVec.ofNat 32 (f.origPtr * 256 + (gbValue f 8).toNat)))) :=
    field_put 56 _ (by rw [enc32_length]; omega)
  have hc2 := hc.frame_field F2
  have hr2 := hr.frame_field hc F2
  refine ⟨1, le_refl _, labelBlock L x q, _, fun fuel => ?_,
    (F.mono (GbW_scratch L)).mono (scratch_own L s) |>.trans (F2.mono (HdrFieldW_own L s)), ?_⟩
  · rw [run_step_succ, hstep, run]
  · have hinv := hf'.inv
    refine ⟨g, x, (ite_eq_right hne').symm, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · refine Inv.ofFields (by omega) (by omega) hinv.pos_le hinv.inEnd_le hinv.avail hinv.bsLive
        hinv.inUse16_size (hinv.level (by omega)) (hinv.arrays (by omega))
        (fun _ _ => ?_) (fun _ => by omega) (fun _ => by omega)
      show f.origPtr * 256 + (gbValue f 8).toNat < 256 ^ (idx q - 15)
      rcases hpow with ⟨a, e⟩ | ⟨a, e⟩
      · rw [show idx q - 15 = 2 by omega]
        omega
      · rw [show idx q - 15 = 1 by omega]
        omega
    · refine ⟨hc2.congr rfl rfl rfl rfl rfl, ?_, ?_⟩
      · exact ⟨hr2.buff, hr2.live, hr2.availIn, hr2.totalLo, hr2.totalHi, hr2.cursor,
          fun l => let i := hr2.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
      have keep : ∀ (o : Nat) (bs : List Byte), At m₁ L.db (L.d + o) bs →
          o + bs.length ≤ 56 ∨ 60 ≤ o → At (putBytes m₁ L.db (L.d + 56)
            (encode 32 (BitVec.ofNat 32 (f.origPtr * 256 + (gbValue f 8).toNat))))
            L.db (L.d + o) bs := by
        intro o bs hv ho
        refine hv.put ?_
        simp only [enc32_length, Disj]
        omega
      exact Body.ofOrig (by omega) (by omega)
        (keep 40 _ (hf'.body.level (by omega)) (by rw [enc32_length]; omega))
        (keep 3176 _ (hf'.body.blockCrc (by omega) (by omega)) (by omega))
        (keep 20 _ (hf'.body.randomised (by omega) (by omega)) (by simp))
        (at_put (hc.dreg.sub (o' := L.d + 56) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length]))

theorem armSpec_origptr1 (E : Env) : ArmSpec E .origptr1 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_orig (q := .origptr2) L g x s m hi (by decide) (by decide) (by decide)
    (origptr1_bits E L g x s m hi hr) rfl
    (by simp only [armF, arm, origPtrByte, bind_assoc, map_bind]) (by decide) (by decide)

theorem armSpec_origptr2 (E : Env) : ArmSpec E .origptr2 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_orig (q := .origptr3) L g x s m hi (by decide) (by decide) (by decide)
    (origptr2_bits E L g x s m hi hr) rfl
    (by simp only [armF, arm, origPtrByte, bind_assoc, map_bind]) (by decide) (by decide)

/-! ## The combined CRC -/

/-- The level and the combined CRC after a byte is shifted into the latter. -/
theorem crc_take {L : Layout} {g : Ghost} {x : Locals} {pc : Pc} {s f : PState} {m m' : Mem}
    (hf : Filled L g pc x s f m m') (h : 8 ≤ f.bsLive) (hp : 37 ≤ idx pc) (nxt : Label) :
    ∃ m'', Frame (Own L s) m' m'' ∧
      (gbTake L.dp (BitVec.ofNat 32 8) 255 (shiftK L 3180 4 nxt)).run m' =
        .ok (.jump nxt, m'') ∧
      Core L g { gbDrop f 8 with
        storedCombinedCRC := (f.storedCombinedCRC <<< 8) ||| gbValue f 8 } m'' ∧
      Reader L g { gbDrop f 8 with
        storedCombinedCRC := (f.storedCombinedCRC <<< 8) ||| gbValue f 8 } m'' ∧
      At m'' L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 f.blockSize100k)) ∧
      At m'' L.db (L.d + 3180)
        (encode 32 ((f.storedCombinedCRC <<< 8) ||| gbValue f 8).toBitVec) ∧
      At m'' L.db (L.d + 8) (encode 32 (pcCode pc)) := by
  obtain ⟨m₁, F, hc, hr, run⟩ := shift_take hf.core hf.reader hf.inv.bsLive h 3180 4
    f.storedCombinedCRC.toBitVec (by omega) (by omega) (hf.body.combinedCrc hp) nxt
  have hf' := hf.take F hc hr
  have hcrc : (f.storedCombinedCRC.toBitVec <<< 8) ||| (gbValue f 8).toBitVec =
      ((f.storedCombinedCRC <<< 8) ||| gbValue f 8).toBitVec := rfl
  rw [hcrc] at run
  have F2 : Frame (HdrFieldW L) m₁ (putBytes m₁ L.db (L.d + 3180)
      (encode 32 ((f.storedCombinedCRC <<< 8) ||| gbValue f 8).toBitVec)) :=
    field_put 3180 _ (by rw [enc32_length]; omega)
  have hc2 := hc.frame_field F2
  have hr2 := hr.frame_field hc F2
  refine ⟨_, (F.mono (GbW_scratch L)).mono (scratch_own L s) |>.trans
    (F2.mono (HdrFieldW_own L s)), run, hc2.congr rfl rfl rfl rfl rfl,
    ⟨hr2.buff, hr2.live, hr2.availIn, hr2.totalLo, hr2.totalHi, hr2.cursor,
      fun l => let i := hr2.input l; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩, ?_,
    at_put (hc.dreg.sub (o' := L.d + 3180) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length]), state_field hf'.state F2⟩
  refine F2.at_ (hf'.body.level (by omega)) fun k k1 k2 c => ?_
  rw [enc32_length] at k2
  unfold HdrFieldW Bytes at c
  omega

theorem arm_ccrc {E : Env} {pc q : Pc} {T : Label} (L : Layout) (g : Ghost) (x : Locals)
    (s : PState) (m : Mem) (hi : Inv pc s)
    (hp : 37 ≤ idx pc) (hq : 37 ≤ idx q)
    (bits : ∃ k, k ≤ 8 ∧ ∃ m',
      Filled L g pc x s (fill { s with pc := pc } 8) m m' ∧
      ∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel
          (if 8 ≤ (fill { s with pc := pc } 8).bsLive then T else exitBlock L x 0)).run m')
    (hstep : step E T = gbTake L.dp (BitVec.ofNat 32 8) 255
      (shiftK L 3180 4 (labelBlock L x q)))
    (harmF : armF pc = getBits pc 8 >>= fun uc => Next.label <$>
      ((modify fun a : PState =>
        { a with storedCombinedCRC := (a.storedCombinedCRC <<< 8) ||| uc } : OM Unit) >>=
        fun _ => pure q))
    (hne : pc ≠ .magic4) (hne' : pc ≠ .blkhdr6) :
    ∃ k ≤ 9, ∃ l m',
      (∀ fuel, (Step.run (step E) (fuel + k) (labelBlock L x pc)).run m =
        (Step.run (step E) fuel l).run m') ∧
      ArmPost E pc L g s m ((armF pc).run.run s).1 ((armF pc).run.run s).2 l m' := by
  let f := fill { s with pc := pc } 8
  refine arm_take (nn := 8) (K := 8) (N := 1)
    (R := (.ok (.label q), { gbDrop f 8 with
      storedCombinedCRC := (f.storedCombinedCRC <<< 8) ||| gbValue f 8 }))
    hne bits (by rw [harmF, run_getBits_bind]; rfl) fun h m' hf => ?_
  obtain ⟨m'', F, run, hc, hr, hlevel, hcrc, _⟩ := crc_take hf h hp (labelBlock L x q)
  refine ⟨1, le_refl _, labelBlock L x q, m'', fun fuel => ?_, F, ?_⟩
  · rw [run_step_succ, hstep, run]
  · have hinv := hf.inv
    have hbl : f.bsLive < 32 := hinv.bsLive
    refine ⟨g, x, (ite_eq_right hne').symm, rfl, rfl, rfl, rfl, ?_, hc, hr,
      Body.ofCombined hq hlevel hcrc⟩
    exact Inv.ofFields (by omega) (by omega) hinv.pos_le hinv.inEnd_le hinv.avail
      (show f.bsLive - 8 < 32 by omega)
      hinv.inUse16_size (hinv.level (by omega)) (hinv.arrays (by omega))
      (fun _ _ => by omega) (fun _ => by omega) (fun _ => by omega)

theorem armSpec_ccrc1 (E : Env) : ArmSpec E .ccrc1 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_ccrc (q := .ccrc2) L g x s m hi (by decide) (by decide)
    (ccrc1_bits E L g x s m hi hr) rfl (by simp only [armF, arm, combinedCrcByte, bind_assoc, map_bind]) (by decide)
    (by decide)

theorem armSpec_ccrc2 (E : Env) : ArmSpec E .ccrc2 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_ccrc (q := .ccrc3) L g x s m hi (by decide) (by decide)
    (ccrc2_bits E L g x s m hi hr) rfl (by simp only [armF, arm, combinedCrcByte, bind_assoc, map_bind]) (by decide)
    (by decide)

theorem armSpec_ccrc3 (E : Env) : ArmSpec E .ccrc3 9 := by
  intro _ L g x s m _ hi hr _ _
  exact arm_ccrc (q := .ccrc4) L g x s m hi (by decide) (by decide)
    (ccrc3_bits E L g x s m hi hr) rfl (by simp only [armF, arm, combinedCrcByte, bind_assoc, map_bind]) (by decide)
    (by decide)

/-- The last byte of the stream: `s->state = BZ_X_IDLE` and `BZ_STREAM_END`
(`decompress.c:609-612`). -/
theorem armSpec_ccrc4 (E : Env) : ArmSpec E .ccrc4 9 := by
  intro _ L g x s m _ hi hr _ _
  let f := fill { s with pc := .ccrc4 } 8
  let s' : PState := { gbDrop f 8 with
    storedCombinedCRC := (f.storedCombinedCRC <<< 8) ||| gbValue f 8 }
  refine arm_take (nn := 8) (K := 8) (N := 1) (R := (.error .streamEnd, s'))
    (by decide) (ccrc4_bits E L g x s m hi hr)
    (by
      have e : armF .ccrc4 = getBits .ccrc4 8 >>= fun uc => Next.label <$>
          ((modify fun a : PState =>
            { a with storedCombinedCRC := (a.storedCombinedCRC <<< 8) ||| uc } : OM Unit) >>=
            fun _ => (Machine.stop .streamEnd : OM Pc)) := by
        simp only [armF, arm, combinedCrcByte, bind_assoc, map_bind]
      rw [e, run_getBits_bind]; rfl)
    fun h m' hf => ?_
  -- the block shifts the byte in, then writes the idle state
  let nxt : Label := exitBlock L x (BitVec.ofInt 32 4)
  obtain ⟨m'', F, run, hc, hreader, hlevel, hcrc, _⟩ :=
    crc_take hf h (by decide) nxt
  let m₃ := putBytes m'' L.db (L.d + 8) (encode 32 (1 : BitVec 32))
  have hd := hc.dreg
  have ha := hc.dalign
  have g8 : (gep L.dp [8]).run m'' = .ok (.mem L.db ((L.d : Int) + 8), m'') :=
    run_gep1 hd 8 (by omega) (by omega) (by omega) (by omega)
  have s8 : (store (Bits.ofBitVec (1 : BitVec 32)) (.mem L.db ((L.d : Int) + 8)) 8).run m'' =
      .ok ((), m₃) :=
    run_store32 (z := (L.d : Int) + 8) (k := L.d + 8) (a := 8) hd (by omega) (by omega)
      (by omega) (by omega)
  have F3 : Frame (StateW L) m'' m₃ :=
    (frame_put m'' L.db (L.d + 8) (encode 32 (1 : BitVec 32))).mono fun b k ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, by rwa [enc32_length] at h3⟩
  have hblock : (step E (.g2 (.bb4711 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
      x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
      x.gSel x.gMinlen x.gLimit x.gBase x.gPerm))).run m' = .ok (.jump nxt, m₃) := by
    have e : step E (.g2 (.bb4711 L.dp x.i x.j x.t x.alphaSize x.nGroups x.nSelectors x.EOB
        x.groupNo x.groupPos x.nextSym x.nblockMAX x.nblock x.es x.N x.curr x.zt x.zn x.zvec x.zj
        x.gSel x.gMinlen x.gLimit x.gBase x.gPerm)) =
        gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
          let a ← gep L.dp [3180]
          let w ← load 32 a 4
          let sh ← shl false false w (Bits.ofBitVec (8 : BitVec 32))
          let b ← gep L.dp [3180]
          store (sh ||| (v.setWidth 8).setWidth 32) b 4
          let c ← gep L.dp [8]
          store (Bits.ofBitVec (1 : BitVec 32)) c 8
          pure (.jump nxt)) := rfl
    have seq : gbTake L.dp (BitVec.ofNat 32 8) 255 (fun v => do
          let a ← gep L.dp [3180]
          let w ← load 32 a 4
          let sh ← shl false false w (Bits.ofBitVec (8 : BitVec 32))
          let b ← gep L.dp [3180]
          store (sh ||| (v.setWidth 8).setWidth 32) b 4
          let c ← gep L.dp [8]
          store (Bits.ofBitVec (1 : BitVec 32)) c 8
          pure (.jump nxt)) =
        (gbTake L.dp (BitVec.ofNat 32 8) 255 (shiftK L 3180 4 nxt) >>= fun r => do
          let c ← gep L.dp [8]
          store (Bits.ofBitVec (1 : BitVec 32)) c 8
          pure r) := by
      simp only [gbTake, shiftK, bind_assoc, pure_bind, Nat.cast_ofNat]
    rw [e, seq]
    simp only [run_bind, run, g8, s8, ok_bind, run_pure]
  refine ⟨1, le_refl _, nxt, m₃, fun fuel => ?_, F.trans ((F3.mono (StateW_scratch L)).mono (scratch_own L s)), ?_⟩
  · rw [run_step_succ, hblock]
  · have hinv := hf.inv
    have hbl : f.bsLive < 32 := hinv.bsLive
    have hc3 := hc.frame (F3.mono (StateW_scratch L)) fun _ _ h => h
    have hr3 := hreader.frame hc F3 fun _ _ h => h
    have hi' : Inv .ccrc4 s' := Inv.ofFields (by decide) (by decide) hinv.pos_le hinv.inEnd_le
      hinv.avail (show f.bsLive - 8 < 32 by omega)
      hinv.inUse16_size (hinv.level (by decide)) (hinv.arrays (by decide))
      (fun _ a => absurd a (by decide)) (fun a => absurd a (by decide))
      (fun a => absurd a (by decide))
    have hb : Body L g .ccrc4 x s' m'' := Body.ofCombined (by decide) hlevel hcrc
    refine ⟨g, x, rfl, rfl, rfl, rfl, rfl, hi',
      ⟨hc3, hr3, hb.frame hc hi'.toInvCommon (F3.mono (StateW_scratch L)) fun _ _ h => h⟩,
      at_put (hd.sub (o' := L.d + 8) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])⟩

end Bzip2.Bridge.Fn.BZ2_decompress
