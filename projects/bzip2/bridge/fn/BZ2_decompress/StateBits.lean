import fn.BZ2_decompress.State

/-!
# `GET_BITS` (`decompress.c:43-65`) in the lifted code

Every use of `GET_BITS` is lifted to the same six blocks: the loop head (`bsLive >= nnn`), the
block that takes the bits, the test of `avail_in`, the refill, the increment of `total_in_hi32`
and the latch. The blocks of one use differ from those of another in the labels they jump to,
in `nnn`, and in what follows the bits. So this file states the blocks once, as `gbHead`,
`gbCheck`, `gbRefill`, `gbHi` and the two forms of the taking block, `gbTake` (`nnn` a constant)
and `gbTakeVar` (`nnn = zn`). A use shows that its blocks are these by `rfl` (`GbLoop`), and
`gb_const` or `gb_var` then give what both ways of ending leave, in terms of
`Machine.getBits`.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Oracle.Stream.Decompress
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes toInt_ofNat32 sle_ofNat32)
open Bzip2.Oracle.Stream.Decompress.Machine (Pc Ret getBits fill)

/-! ## The blocks -/

section Blocks

variable {L R : Type}

/-- `if (s->bsLive >= nnn)`. -/
def gbHead (d : Ptr) (n : Bits 32) (yes no : L) : M (Step L R) := do
  let a ← gep d [36]
  let v ← load 32 a 4
  if (← (Bits.sle n v).branch) then pure (.jump yes) else pure (.jump no)

/-- `if (s->strm->avail_in == 0) RETURN(BZ_OK)`. -/
def gbCheck (d : Ptr) (zero nonzero : L) : M (Step L R) := do
  let a ← gep d []
  let p ← loadPtr a 8
  let q ← gep p [8]
  let v ← load 32 q 8
  if (← (Bits.eq v (Bits.ofBitVec (0 : BitVec 32))).branch) then pure (.jump zero)
  else pure (.jump nonzero)

/-- One byte of input into `bsBuff`. -/
def gbRefill (d : Ptr) (hi latch : L) : M (Step L R) := do
  let a1 ← gep d [32]
  let buf ← load 32 a1 8
  let sh ← shl false false buf (Bits.ofBitVec (8 : BitVec 32))
  let a2 ← gep d []
  let p2 ← loadPtr a2 8
  let a3 ← gep p2 []
  let np ← loadPtr a3 8
  let c ← load 8 np 1
  let a4 ← gep d [32]
  store (sh ||| (c.setWidth 32)) a4 8
  let a5 ← gep d [36]
  let lv ← load 32 a5 4
  let lv' ← add true false lv (Bits.ofBitVec (8 : BitVec 32))
  store lv' a5 4
  let a6 ← gep d []
  let p6 ← loadPtr a6 8
  let a7 ← gep p6 []
  let np7 ← loadPtr a7 8
  let np' ← gep np7 [1]
  storePtr np' a7 8
  let a8 ← gep d []
  let p8 ← loadPtr a8 8
  let a9 ← gep p8 [8]
  let av ← load 32 a9 8
  let av' ← add false false av (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
  store av' a9 8
  let a10 ← gep d []
  let p10 ← loadPtr a10 8
  let a11 ← gep p10 [12]
  let lo ← load 32 a11 4
  let lo' ← add false false lo (Bits.ofBitVec (1 : BitVec 32))
  store lo' a11 4
  let a12 ← gep d []
  let p12 ← loadPtr a12 8
  let a13 ← gep p12 [12]
  let lo2 ← load 32 a13 4
  if (← (Bits.eq lo2 (Bits.ofBitVec (0 : BitVec 32))).branch) then pure (.jump hi)
  else pure (.jump latch)

/-- `s->strm->total_in_hi32++`. -/
def gbHi (d : Ptr) (latch : L) : M (Step L R) := do
  let a ← gep d []
  let p ← loadPtr a 8
  let q ← gep p [16]
  let v ← load 32 q 8
  let v' ← add false false v (Bits.ofBitVec (1 : BitVec 32))
  store v' q 8
  pure (.jump latch)

/-- The `n` bits, for a constant `nnn = n` with `mask = (1 << n) - 1`. -/
def gbTake (d : Ptr) (n mask : BitVec 32) (k : Bits 32 → M (Step L R)) : M (Step L R) := do
  let a ← gep d [32]
  let buf ← load 32 a 8
  let b ← gep d [36]
  let lv ← load 32 b 4
  let s ← sub true false lv (Bits.ofBitVec n)
  let sh ← lshr buf s
  let c ← gep d [36]
  let lv2 ← load 32 c 4
  let s2 ← sub true false lv2 (Bits.ofBitVec n)
  store s2 c 4
  k (sh &&& Bits.ofBitVec mask)

/-- The `n` bits, for `nnn` a variable (`zn`). -/
def gbTakeVar (d : Ptr) (n : BitVec 32) (k : Bits 32 → M (Step L R)) : M (Step L R) := do
  let a ← gep d [32]
  let buf ← load 32 a 8
  let b ← gep d [36]
  let lv ← load 32 b 4
  let s ← sub true false lv (Bits.ofBitVec n)
  let sh ← lshr buf s
  let one ← shl false false (Bits.ofBitVec (1 : BitVec 32)) (Bits.ofBitVec n)
  let mask ← sub true false one (Bits.ofBitVec (1 : BitVec 32))
  let c ← gep d [36]
  let lv2 ← load 32 c 4
  let s2 ← sub true false lv2 (Bits.ofBitVec n)
  store s2 c 4
  k (sh &&& mask)

/-- The blocks of one use of `GET_BITS` but the taking one. -/
structure GbLoop (step : L → M (Step L R)) (d : Ptr) (n : BitVec 32)
    (head take check refill hi latch zero : L) : Prop where
  headB : step head = gbHead d (Bits.ofBitVec n) take check
  checkB : step check = gbCheck d zero refill
  refillB : step refill = gbRefill d hi latch
  hiB : step hi = gbHi d latch
  latchB : step latch = pure (.jump head)

end Blocks

/-! ## The Oracle's side -/

/-- The bits `getBits` takes from a filled state. -/
def gbValue (s : PState) (n : Nat) : UInt32 :=
  (s.bsBuff >>> (s.bsLive - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)

/-- The state after `getBits` has taken `n` bits. -/
def gbDrop (s : PState) (n : Nat) : PState := { s with bsLive := s.bsLive - n }

theorem run_modifyGet_bind {α β : Type} (f : PState → α × PState) (k : α → OM β) (s : PState) :
    ((modifyGet f : OM α) >>= k).run.run s = (k (f s).1).run.run (f s).2 := rfl

theorem getBits_run (label : Pc) (n : Nat) (s : PState) :
    (getBits label n).run.run s =
      if n ≤ (fill { s with pc := label } n).bsLive then
        (.ok (gbValue (fill { s with pc := label } n) n),
          gbDrop (fill { s with pc := label } n) n)
      else (.error .needInput, fill { s with pc := label } n) := by
  unfold getBits
  rw [run_modifyGet_bind]
  by_cases h : n ≤ (fill { s with pc := label } n).bsLive
  · simp only [ge_iff_le, ite_eq_left h]
    rfl
  · simp only [ge_iff_le, ite_eq_right h]
    rfl

/-- `getBits` changes only the reader's fields. -/
structure SameButReader (s f : PState) : Prop where
  eq : f = { s with bsBuff := f.bsBuff, bsLive := f.bsLive, pos := f.pos }

/-- What `fill` does: only the reader's fields change, the position moves on within the input,
and fewer than `n + 8` bits are live unless none had to be read. -/
theorem fill_spec (n : Nat) (s : PState) (h : s.pos ≤ s.inEnd) :
    SameButReader s (fill s n) ∧ s.pos ≤ (fill s n).pos ∧ (fill s n).pos ≤ s.inEnd ∧
      ((fill s n).bsLive = s.bsLive ∨ (fill s n).bsLive < n + 8) := by
  induction hm : s.inEnd - s.pos using Nat.strong_induction_on generalizing s with
  | _ a ih =>
    rw [fill]
    split
    · exact ⟨⟨rfl⟩, le_refl _, h, Or.inl rfl⟩
    · next hc =>
      rw [not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      dsimp only
      set s' : PState := { s with
        bsBuff := (s.bsBuff <<< 8) ||| (s.inp.get! s.pos).toUInt32, bsLive := s.bsLive + 8,
        pos := s.pos + 1 } with hs'
      have hp : s'.pos = s.pos + 1 := rfl
      have he : s'.inEnd = s.inEnd := rfl
      have hl : s'.bsLive = s.bsLive + 8 := rfl
      obtain ⟨e, p1, p2, p3⟩ := ih (s'.inEnd - s'.pos) (by omega) s' (by omega) rfl
      refine ⟨⟨?_⟩, by omega, by omega, Or.inr (by omega)⟩
      have := e.eq
      rw [this]

/-! ## The loop -/

/-- The bytes `GET_BITS` writes: `bsBuff` and `bsLive`, and `next_in`, `avail_in` and
`total_in`. -/
def GbW (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 32) 8 b k ∨ Bytes L.sb L.s 20 b k

theorem total_lo (t : BitVec 64) :
    (t + 1).extractLsb' 0 32 = t.extractLsb' 0 32 + 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_zero, BitVec.ofNat_eq_ofNat,
    BitVec.toNat_ofNat]
  have := t.isLt
  omega

theorem total_hi (t : BitVec 64) :
    (t + 1).extractLsb' 32 32 =
      if t.extractLsb' 0 32 + 1 = 0 then t.extractLsb' 32 32 + 1 else t.extractLsb' 32 32 := by
  have ht := t.isLt
  have e : (t.extractLsb' 0 32 + 1 = 0) ↔ t.toNat % 2 ^ 32 = 2 ^ 32 - 1 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_zero,
      BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  split
  · next h =>
    rw [e] at h
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
      BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega
  · next h =>
    rw [e] at h
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, Nat.shiftRight_eq_div_pow,
      BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega

theorem sadd_small (a b : Nat) (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    ¬ BitVec.saddOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) := by
  rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp; omega

theorem ssub_small (a b : Nat) (ha : a < 2 ^ 30) (hb : b < 2 ^ 30) :
    ¬ BitVec.ssubOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) := by
  rw [BitVec.ssubOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp; omega

theorem ofNat32_sub (a b : Nat) (h : b ≤ a) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ofNat32_dec (a : Nat) (h : 0 < a) :
    BitVec.ofNat 32 a + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (a - 1) := by
  rw [show BitVec.ofInt 32 (-1) = -(BitVec.ofNat 32 1) by decide, ← BitVec.sub_eq_add_neg,
    ofNat32_sub a 1 h]

/-- The reader after one byte. -/
def byteIn (s : PState) : PState :=
  { s with bsBuff := (s.bsBuff <<< 8) ||| (s.inp.get! s.pos).toUInt32, bsLive := s.bsLive + 8,
           pos := s.pos + 1 }

/-- The refill (`decompress.c:56-62`): the two or three blocks from `refill` to the latch. -/
theorem refill_run {Λ R : Type} (step : Λ → M (Step Λ R)) (L : Layout) (g : Ghost) (s : PState)
    (m : Mem) (head take check refill hi latch zero : Λ) (n : BitVec 32)
    (sh : GbLoop step L.dp n head take check refill hi latch zero)
    (hc : Core L g s m) (hr : Reader L g s m) (hb : s.bsLive < 2 ^ 29)
    (hav : s.inEnd - s.pos < 2 ^ 32) (hlt : s.pos < s.inEnd) :
    ∃ k, k ≤ 2 ∧ ∃ m', Frame (GbW L) m m' ∧ Reader L g (byteIn s) m' ∧
      ∀ fuel, (Step.run step (fuel + k) refill).run m = (Step.run step fuel latch).run m' := by
  have hin := hr.input hlt
  have hnp := hr.nextIn hlt
  obtain ⟨o, ho, hol, hos⟩ := hin.obj
  have hbyte := hin.bytes s.pos (le_refl _) hlt
  obtain ⟨byte, hbytedef⟩ : ∃ z, z = s.inp.get! s.pos := ⟨_, rfl⟩
  have hD := hc.dreg
  have hS := hc.sreg
  have hds := hc.ds
  have hid := hin.d
  have his := hin.s_
  have halign := hc.dalign
  have hsalign := hc.salign
  obtain ⟨T, hT⟩ : ∃ z, z = g.totalIn + BitVec.ofNat 64 s.pos := ⟨_, rfl⟩
  have tlo := hr.totalLo
  have thi := hr.totalHi
  rw [← hT] at tlo thi
  rw [← hbytedef] at hbyte
  -- the memories after each store
  obtain ⟨buf', hbuf'⟩ : ∃ z, z = (s.bsBuff.toBitVec <<< 8) ||| byte.toBitVec.setWidth 32 := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ z, z = putBytes m L.db (L.d + 32) (encode 32 buf') := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ z, z = putBytes m1 L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive + 8))) := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ z, z = putBytes m2 L.sb L.s (encodePtr (.mem L.ib (L.io + s.pos + 1 : Nat))) := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ z, z = putBytes m3 L.sb (L.s + 8)
    (encode 32 (BitVec.ofNat 32 (s.inEnd - (s.pos + 1)))) := ⟨_, rfl⟩
  obtain ⟨m5, hm5⟩ : ∃ z, z = putBytes m4 L.sb (L.s + 12) (encode 32 (T.extractLsb' 0 32 + 1)) := ⟨_, rfl⟩
  have F1 : Frame (GbW L) m m1 := (Frame.refl _ _).put_eq hm1 fun k h1 h2 => by
    simp only [enc32_length] at h2
    exact Or.inl ⟨rfl, by omega, by omega⟩
  have F2 : Frame (GbW L) m m2 := F1.put_eq hm2 fun k h1 h2 => by
    simp only [enc32_length] at h2
    exact Or.inl ⟨rfl, by omega, by omega⟩
  have F3 : Frame (GbW L) m m3 := F2.put_eq hm3 fun k h1 h2 => by
    simp only [encodePtr_length] at h2
    exact Or.inr ⟨rfl, by omega, by omega⟩
  have F4 : Frame (GbW L) m m4 := F3.put_eq hm4 fun k h1 h2 => by
    simp only [enc32_length] at h2
    exact Or.inr ⟨rfl, by omega, by omega⟩
  have F5 : Frame (GbW L) m m5 := F4.put_eq hm5 fun k h1 h2 => by
    simp only [enc32_length] at h2
    exact Or.inr ⟨rfl, by omega, by omega⟩
  -- the input object is not written
  have hsize1 : ∀ m' : Mem, Frame (GbW L) m m' → ∃ o', m'[L.ib]? = some o' ∧ o'.live = true ∧
      L.io + s.inEnd ≤ o'.bytes.size := by
    intro m' F
    obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
    exact ⟨o', h1, h2.trans hol, by omega⟩
  -- facts kept up to where they are read
  have strm0 := hc.strm
  have strm1 : At m1 L.db L.d (encodePtr L.sp) := strm0.put_eq hm1 (by
    simp only [Disj, enc32_length, encodePtr_length]; omega)
  have strm2 : At m2 L.db L.d (encodePtr L.sp) := strm1.put_eq hm2 (by
    simp only [Disj, enc32_length, encodePtr_length]; omega)
  have strm3 : At m3 L.db L.d (encodePtr L.sp) := strm2.put_eq hm3 (by
    simp only [Disj, encodePtr_length] at hds ⊢; omega)
  have strm4 : At m4 L.db L.d (encodePtr L.sp) := strm3.put_eq hm4 (by
    simp only [Disj, encodePtr_length, enc32_length] at hds ⊢; omega)
  have strm5 : At m5 L.db L.d (encodePtr L.sp) := strm4.put_eq hm5 (by
    simp only [Disj, encodePtr_length, enc32_length] at hds ⊢; omega)
  have live1 : At m1 L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 s.bsLive)) :=
    hr.live.put_eq hm1 (by simp only [Disj, enc32_length]; omega)
  have np2 : At m2 L.sb L.s (encodePtr (.mem L.ib (L.io + s.pos : Nat))) :=
    (hnp.put_eq hm1 (by simp only [Disj, encodePtr_length, enc32_length] at hds ⊢; omega)).put_eq hm2
      (by simp only [Disj, encodePtr_length, enc32_length] at hds ⊢; omega)
  have av3 : At m3 L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (s.inEnd - s.pos))) :=
    ((hr.availIn.put_eq hm1 (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm2
      (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm3
      (by simp only [Disj, encodePtr_length, enc32_length]; omega)
  have lo4 : At m4 L.sb (L.s + 12) (encode 32 (T.extractLsb' 0 32)) :=
    (((tlo.put_eq hm1 (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm2
      (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm3
      (by simp only [Disj, encodePtr_length, enc32_length]; omega)).put_eq hm4
      (by simp only [Disj, enc32_length]; omega)
  have lo5 : At m5 L.sb (L.s + 12) (encode 32 (T.extractLsb' 0 32 + 1)) :=
    at_put_eq hm5 (F4.reg hS |>.sub (o' := L.s + 12) (n' := 4) (by omega) (by omega))
      (by simp [enc32_length])
  -- the operations
  have g32 : ∀ m' : Mem, Frame (GbW L) m m' →
      (gep L.dp [32]).run m' = .ok (.mem L.db ((L.d : Int) + 32), m') := fun m' F =>
    run_gep1 (F.reg hD) 32 (by omega) (by omega) (by omega) (by omega)
  have g36 : ∀ m' : Mem, Frame (GbW L) m m' →
      (gep L.dp [36]).run m' = .ok (.mem L.db ((L.d : Int) + 36), m') := fun m' F =>
    run_gep1 (F.reg hD) 36 (by omega) (by omega) (by omega) (by omega)
  have g0 : ∀ m' : Mem, Frame (GbW L) m m' → (gep L.dp []).run m' = .ok (L.dp, m') := fun m' F =>
    run_gep0 (F.reg hD) (by omega) (by omega)
  have s0 : ∀ m' : Mem, Frame (GbW L) m m' → (gep L.sp []).run m' = .ok (L.sp, m') := fun m' F =>
    run_gep0 (F.reg hS) (by omega) (by omega)
  have s8 : ∀ m' : Mem, Frame (GbW L) m m' →
      (gep L.sp [8]).run m' = .ok (.mem L.sb ((L.s : Int) + 8), m') := fun m' F =>
    run_gep1 (F.reg hS) 8 (by omega) (by omega) (by omega) (by omega)
  have s12 : ∀ m' : Mem, Frame (GbW L) m m' →
      (gep L.sp [12]).run m' = .ok (.mem L.sb ((L.s : Int) + 12), m') := fun m' F =>
    run_gep1 (F.reg hS) 12 (by omega) (by omega) (by omega) (by omega)
  have ld : ∀ m' : Mem, Frame (GbW L) m m' → At m' L.db L.d (encodePtr L.sp) →
      (loadPtr L.dp 8).run m' = .ok (L.sp, m') := fun m' F h =>
    run_loadPtr' (F.reg hD) rfl h halign
  have lbuf : (load 32 (.mem L.db ((L.d : Int) + 32)) 8).run m =
      .ok (Bits.ofBitVec s.bsBuff.toBitVec, m) :=
    run_load32 hD (k := L.d + 32) (by omega) hr.buff (by omega)
  have shl8 : (shl false false (Bits.ofBitVec s.bsBuff.toBitVec)
      (Bits.ofBitVec (8 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (s.bsBuff.toBitVec <<< 8), m) := by
    rw [run_shl (by decide)]; rfl
  have lnp : (loadPtr L.sp 8).run m = .ok (.mem L.ib (L.io + s.pos : Nat), m) :=
    run_loadPtr' hS rfl hnp hsalign
  have lbyte : (load 8 (.mem L.ib (L.io + s.pos : Nat)) 1).run m =
      .ok (Bits.ofBitVec byte.toBitVec, m) := by
    obtain ⟨obj', hb', hs', hr'⟩ := hbyte.bytes
    rw [ho, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hs' hr'
    refine run_load ho hol (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hr']
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  have st1 : (store (Bits.ofBitVec buf') (.mem L.db ((L.d : Int) + 32)) 8).run m = .ok ((), m1) := by
    rw [hm1]
    exact run_store32 (z := (L.d : Int) + 32) (k := L.d + 32) (a := 8) hD (by omega) (by omega) (by omega) (by omega)
  have llive : (load 32 (.mem L.db ((L.d : Int) + 36)) 4).run m1 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.bsLive), m1) :=
    run_load32 (F1.reg hD) (k := L.d + 36) (by omega) live1 (by omega)
  have add8 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 s.bsLive))
      (Bits.ofBitVec (8 : BitVec 32))).run m1 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.bsLive + 8)), m1) := by
    exact (run_add_nsw (sadd_small s.bsLive 8 (by omega) (by omega))).trans
      (by rw [BitVec.ofNat_add])
  have st2 : (store (Bits.ofBitVec (BitVec.ofNat 32 (s.bsLive + 8)))
      (.mem L.db ((L.d : Int) + 36)) 4).run m1 = .ok ((), m2) := by
    rw [hm2]
    exact run_store32 (z := (L.d : Int) + 36) (k := L.d + 36) (a := 4) (F1.reg hD) (by omega) (by omega) (by omega) (by omega)
  have lnp2 : (loadPtr L.sp 8).run m2 = .ok (.mem L.ib (L.io + s.pos : Nat), m2) :=
    run_loadPtr' (F2.reg hS) rfl np2 hsalign
  have gnp : (gep (.mem L.ib (L.io + s.pos : Nat)) [1]).run m2 =
      .ok (.mem L.ib (L.io + s.pos + 1 : Nat), m2) := by
    obtain ⟨o', h1, h2, h3⟩ := hsize1 m2 F2
    have := run_gep (o := ((L.io + s.pos : Nat) : Int)) (ds := [1]) h1 h2 (by
      simp only [inbounds, decide_eq_true_eq, Bool.and_eq_true]
      omega)
    simpa using this
  have st3 : (storePtr (.mem L.ib (L.io + s.pos + 1 : Nat)) L.sp 8).run m2 = .ok ((), m3) := by
    rw [hm3]
    exact run_storePtr' (F2.reg hS) rfl (le_refl _) (by omega) hsalign
  have lav : (load 32 (.mem L.sb ((L.s : Int) + 8)) 8).run m3 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.inEnd - s.pos)), m3) :=
    run_load32 (F3.reg hS) (k := L.s + 8) (by omega) av3 (by omega)
  have addm1 : (add false false (Bits.ofBitVec (BitVec.ofNat 32 (s.inEnd - s.pos)))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m3 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.inEnd - (s.pos + 1))), m3) := by
    rw [run_add (by simp) (by simp), ofNat32_dec _ (by omega)]
    rfl
  have st4 : (store (Bits.ofBitVec (BitVec.ofNat 32 (s.inEnd - (s.pos + 1))))
      (.mem L.sb ((L.s : Int) + 8)) 8).run m3 = .ok ((), m4) := by
    rw [hm4]
    exact run_store32 (z := (L.s : Int) + 8) (k := L.s + 8) (a := 8) (F3.reg hS) (by omega) (by omega) (by omega) (by omega)
  have llo : (load 32 (.mem L.sb ((L.s : Int) + 12)) 4).run m4 =
      .ok (Bits.ofBitVec (T.extractLsb' 0 32), m4) :=
    run_load32 (F4.reg hS) (k := L.s + 12) (by omega) lo4 (by omega)
  have add1 : (add false false (Bits.ofBitVec (T.extractLsb' 0 32))
      (Bits.ofBitVec (1 : BitVec 32))).run m4 =
      .ok (Bits.ofBitVec (T.extractLsb' 0 32 + 1), m4) := by
    rw [run_add (by simp) (by simp)]
  have st5 : (store (Bits.ofBitVec (T.extractLsb' 0 32 + 1))
      (.mem L.sb ((L.s : Int) + 12)) 4).run m4 = .ok ((), m5) := by
    rw [hm5]
    exact run_store32 (z := (L.s : Int) + 12) (k := L.s + 12) (a := 4) (F4.reg hS) (by omega) (by omega) (by omega) (by omega)
  have llo2 : (load 32 (.mem L.sb ((L.s : Int) + 12)) 4).run m5 =
      .ok (Bits.ofBitVec (T.extractLsb' 0 32 + 1), m5) :=
    run_load32 (F5.reg hS) (k := L.s + 12) (by omega) lo5 (by omega)
  have hrun : (step refill).run m =
      .ok (.jump (if T.extractLsb' 0 32 + 1 = 0 then hi else latch), m5) := by
    rw [sh.refillB]
    unfold gbRefill
    simp only [run_bind, g32 m (Frame.refl _ _), lbuf, shl8, g0 m (Frame.refl _ _),
      ld m (Frame.refl _ _) strm0, s0 m (Frame.refl _ _), lnp, lbyte, Bits.setWidth_ofBitVec,
      Bits.or_ofBitVec, ← hbuf', ok_bind, st1, g36 m1 F1, llive, add8, st2, g0 m2 F2,
      ld m2 F2 strm2, s0 m2 F2, lnp2, gnp, st3, g0 m3 F3, ld m3 F3 strm3, s8 m3 F3, lav, addm1,
      st4, g0 m4 F4, ld m4 F4 strm4, s12 m4 F4, llo, add1, st5, g0 m5 F5, ld m5 F5 strm5,
      s12 m5 F5, llo2, Bits.eq_ofBitVec, Bits.run_branch]
    by_cases h : T.extractLsb' 0 32 + 1 = 0
    · simp only [beq_iff_eq, h, ↓reduceIte]
      rfl
    · simp only [beq_iff_eq, h, ↓reduceIte]
      rfl
  -- the reader after the refill, but for `total_in_hi32`
  have hT1 : g.totalIn + BitVec.ofNat 64 (s.pos + 1) = T + 1 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hT]
    rfl
  have rbuf : At m5 L.db (L.d + 32) (encode 32 buf') :=
    ((((at_put_eq hm1 (hD.sub (o' := L.d + 32) (n' := 4) (by omega) (by omega))
        (by simp [enc32_length])).put_eq hm2
      (by simp only [Disj, enc32_length]; omega)).put_eq hm3
      (by simp only [Disj, enc32_length, encodePtr_length] at hds ⊢; omega)).put_eq hm4
      (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm5
      (by simp only [Disj, enc32_length] at hds ⊢; omega)
  have rlive : At m5 L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive + 8))) :=
    (((at_put_eq hm2 (F1.reg hD |>.sub (o' := L.d + 36) (n' := 4) (by omega) (by omega))
        (by simp [enc32_length])).put_eq hm3
      (by simp only [Disj, enc32_length, encodePtr_length] at hds ⊢; omega)).put_eq hm4
      (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm5
      (by simp only [Disj, enc32_length] at hds ⊢; omega)
  have rnp : At m5 L.sb L.s (encodePtr (.mem L.ib (L.io + (s.pos + 1) : Nat))) :=
    ((at_put_eq hm3 (F2.reg hS |>.sub (o' := L.s) (n' := 8) (by omega) (by omega))
        (by simp [encodePtr_length])).put_eq hm4
      (by simp only [Disj, enc32_length, encodePtr_length]; omega)).put_eq hm5
      (by simp only [Disj, enc32_length, encodePtr_length]; omega)
  have rav : At m5 L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (s.inEnd - (s.pos + 1)))) :=
    (at_put_eq hm4 (F3.reg hS |>.sub (o' := L.s + 8) (n' := 4) (by omega) (by omega))
        (by simp [enc32_length])).put_eq hm5
      (by simp only [Disj, enc32_length]; omega)
  have rlo : At m5 L.sb (L.s + 12) (encode 32 ((T + 1).extractLsb' 0 32)) := by
    rw [total_lo]; exact lo5
  have rhi0 : At m5 L.sb (L.s + 16) (encode 32 (T.extractLsb' 32 32)) :=
    ((((thi.put_eq hm1 (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm2
      (by simp only [Disj, enc32_length] at hds ⊢; omega)).put_eq hm3
      (by simp only [Disj, encodePtr_length, enc32_length]; omega)).put_eq hm4
      (by simp only [Disj, enc32_length]; omega)).put_eq hm5
      (by simp only [Disj, enc32_length]; omega)
  have hbuf : (byteIn s).bsBuff.toBitVec = buf' := by
    rw [hbuf', hbytedef]
    rfl
  have mk : ∀ m' : Mem, Frame (GbW L) m m' → At m' L.db (L.d + 32) (encode 32 buf') →
      At m' L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive + 8))) →
      At m' L.sb L.s (encodePtr (.mem L.ib (L.io + (s.pos + 1) : Nat))) →
      At m' L.sb (L.s + 8) (encode 32 (BitVec.ofNat 32 (s.inEnd - (s.pos + 1)))) →
      At m' L.sb (L.s + 12) (encode 32 ((T + 1).extractLsb' 0 32)) →
      At m' L.sb (L.s + 16) (encode 32 ((T + 1).extractLsb' 32 32)) →
      Reader L g (byteIn s) m' := by
    intro m' F h1 h2 h3 h4 h5 h6
    have hp : (byteIn s).pos = s.pos + 1 := rfl
    have he : (byteIn s).inEnd = s.inEnd := rfl
    have hinp : (byteIn s).inp = s.inp := rfl
    refine ⟨by rw [hbuf]; exact h1, h2, h4, by rw [hp, hT1]; exact h5,
      by rw [hp, hT1]; exact h6, hr.cursor.refill h3, fun hl => ?_⟩
    rw [hp, he] at hl
    refine ⟨hsize1 m' F, fun k hk1 hk2 => ?_, ?_, ?_, fun k hk1 hk2 =>
      hin.work k (le_trans (Nat.le_succ _) hk1) hk2⟩
    · rw [hp] at hk1
      rw [he] at hk2
      rw [hinp]
      refine F.at_ (hin.bytes k (by omega) hk2) fun j j1 j2 c => ?_
      simp only [List.length_singleton] at j2
      rcases c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> simp only [Disj] at hid his <;> omega
    · rw [hp, he]
      simp only [Disj] at hid ⊢
      omega
    · rw [hp, he]
      simp only [Disj] at his ⊢
      omega
  by_cases h0 : T.extractLsb' 0 32 + 1 = 0
  · obtain ⟨m6, hm6⟩ : ∃ z, z = putBytes m5 L.sb (L.s + 16) (encode 32 (T.extractLsb' 32 32 + 1)) := ⟨_, rfl⟩
    have F6 : Frame (GbW L) m m6 := F5.put_eq hm6 fun k h1 h2 => by
      simp only [enc32_length] at h2
      exact Or.inr ⟨rfl, by omega, by omega⟩
    have s16 : (gep L.sp [16]).run m5 = .ok (.mem L.sb ((L.s : Int) + 16), m5) :=
      run_gep1 (F5.reg hS) 16 (by omega) (by omega) (by omega) (by omega)
    have lhi : (load 32 (.mem L.sb ((L.s : Int) + 16)) 8).run m5 =
        .ok (Bits.ofBitVec (T.extractLsb' 32 32), m5) :=
      run_load32 (F5.reg hS) (k := L.s + 16) (by omega) rhi0 (by omega)
    have addhi : (add false false (Bits.ofBitVec (T.extractLsb' 32 32))
        (Bits.ofBitVec (1 : BitVec 32))).run m5 =
        .ok (Bits.ofBitVec (T.extractLsb' 32 32 + 1), m5) := by
      rw [run_add (by simp) (by simp)]
    have st6 : (store (Bits.ofBitVec (T.extractLsb' 32 32 + 1))
        (.mem L.sb ((L.s : Int) + 16)) 8).run m5 = .ok ((), m6) := by
      rw [hm6]
      exact run_store32 (z := (L.s : Int) + 16) (k := L.s + 16) (a := 8) (F5.reg hS) (by omega) (by omega) (by omega) (by omega)
    have hhi : (step hi).run m5 = .ok (.jump latch, m6) := by
      rw [sh.hiB]
      unfold gbHi
      simp only [run_bind, g0 m5 F5, ld m5 F5 strm5, s16, lhi, addhi, st6, ok_bind, run_pure]
    refine ⟨2, le_refl _, m6, F6, mk m6 F6 ?_ ?_ ?_ ?_ ?_ ?_, fun fuel => ?_⟩
    · exact rbuf.put_eq hm6 (by simp only [Disj, enc32_length] at hds ⊢; omega)
    · exact rlive.put_eq hm6 (by simp only [Disj, enc32_length] at hds ⊢; omega)
    · exact rnp.put_eq hm6 (by simp only [Disj, enc32_length, encodePtr_length]; omega)
    · exact rav.put_eq hm6 (by simp only [Disj, enc32_length]; omega)
    · exact rlo.put_eq hm6 (by simp only [Disj, enc32_length]; omega)
    · rw [total_hi, ite_eq_left h0]
      exact at_put_eq hm6 (F5.reg hS |>.sub (o' := L.s + 16) (n' := 4) (by omega) (by omega))
        (by simp [enc32_length])
    · rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, hrun]
      simp only [ok_bind, ite_eq_left h0]
      rw [run_step_succ, hhi]
  · refine ⟨1, by omega, m5, F5, mk m5 F5 rbuf rlive rnp rav rlo ?_, fun fuel => ?_⟩
    · rw [total_hi, ite_eq_right h0]
      exact rhi0
    · rw [run_step_succ, hrun]
      simp only [ok_bind, ite_eq_right h0]

/-! ## What the frames keep -/

/-- The bytes no clause of `Core` or `Body` reads: `s->state`, `bsBuff` and `bsLive`, the
stream's input fields, and the save area. -/
def Scratch (L : Layout) : Nat → Nat → Prop := fun b k =>
  Bytes L.db (L.d + 8) 4 b k ∨ Bytes L.db (L.d + 32) 8 b k ∨ Bytes L.sb L.s 20 b k ∨
    Bytes L.db (L.d + 64036) 108 b k

theorem GbW_scratch (L : Layout) : ∀ b k, GbW L b k → Scratch L b k := fun _ _ h => by
  rcases h with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- `Core` reads none of the fields that change while a label's bits are read. -/
theorem Core.congr {L g s f m} (h : Core L g s m) (h1 : f.small = s.small)
    (h2 : f.hasTt = s.hasTt) (h3 : f.hasLl16 = s.hasLl16) (h4 : f.hasLl4 = s.hasLl4)
    (h5 : f.blockSize100k = s.blockSize100k) : Core L g f m := by
  have e : cap f = cap s := by simp [cap, h5]
  exact ⟨h.dreg, h.sreg, h.preg, h.dalign, h.salign, h.talign, h.ds, h.pd, h.ps,
    by rw [h2, e]; exact h.ttReg, by rw [h3, e]; exact h.llReg, by rw [h4, e]; exact h.ll4Reg,
    by rw [h4, e]; exact h.ll4Bits, h.strm, h.currBlockNo, h.verbosity, h.combinedCRC,
    by rw [h1]; exact h.small, by rw [h2]; exact h.tt,
    by rw [h3]; exact h.ll16, by rw [h4]; exact h.ll4⟩

theorem Core.frame {L g s m m' W} (h : Core L g s m) (F : Frame W m m')
    (hW : ∀ b k, W b k → Scratch L b k) : Core L g s m' := by
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o →
      (o + bs.length ≤ L.d + 8 ∨ (L.d + 12 ≤ o ∧ o + bs.length ≤ L.d + 32) ∨ L.d + 40 ≤ o) →
      o + bs.length ≤ L.d + 64036 → At m' L.db o bs := by
    intro o bs ha h0 h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    have hds := h.ds
    unfold Disj at hds
    rcases hW _ _ c with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> omega
  exact
    { dreg := F.reg h.dreg, sreg := F.reg h.sreg, preg := F.reg h.preg, dalign := h.dalign,
      salign := h.salign, talign := h.talign, ds := h.ds, pd := h.pd, ps := h.ps,
      ttReg := fun e => ⟨F.reg (h.ttReg e).1, (h.ttReg e).2⟩,
      llReg := fun e => ⟨F.reg (h.llReg e).1, (h.llReg e).2⟩,
      ll4Reg := fun e => ⟨F.reg (h.ll4Reg e).1, (h.ll4Reg e).2⟩,
      ll4Bits := h.frame_ll4 F (by
        intro b k hw
        have hit := hW _ _ hw
        unfold Scratch Bytes at hit
        unfold Bytes
        omega),
      strm := keep _ _ h.strm (by omega) (by simp only [encodePtr_length]; omega)
        (by simp only [encodePtr_length]; omega),
      currBlockNo := keep _ _ h.currBlockNo (by omega) (by simp only [enc32_length]; omega)
        (by simp only [enc32_length]; omega),
      verbosity := keep _ _ h.verbosity (by omega) (by simp only [enc32_length]; omega)
        (by simp only [enc32_length]; omega),
      combinedCRC := keep _ _ h.combinedCRC (by omega) (by simp only [enc32_length]; omega)
        (by simp only [enc32_length]; omega),
      small := keep _ _ h.small (by omega) (by simp only [List.length_singleton]; omega)
        (by simp only [List.length_singleton]; omega),
      tt := keep _ _ h.tt (by omega) (by simp only [encodePtr_length]; omega)
        (by simp only [encodePtr_length]; omega),
      ll16 := keep _ _ h.ll16 (by omega) (by simp only [encodePtr_length]; omega)
        (by simp only [encodePtr_length]; omega),
      ll4 := keep _ _ h.ll4 (by omega) (by simp only [encodePtr_length]; omega)
        (by simp only [encodePtr_length]; omega) }

/-- The reader is kept by a write of `s->state`. -/
theorem Reader.frame {L g s m m' W} (h : Reader L g s m) (hc : Core L g s m) (F : Frame W m m')
    (hW : ∀ b k, W b k → Bytes L.db (L.d + 8) 4 b k) : Reader L g s m' := by
  have hds := hc.ds
  unfold Disj at hds
  have keepD : ∀ o bs, At m L.db o bs → (o + bs.length ≤ L.d + 8 ∨ L.d + 12 ≤ o) →
      At m' L.db o bs := by
    intro o bs ha h1
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := hW _ _ c
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 → At m' L.sb o bs := by
    intro o bs ha h1 h2
    refine F.at_ ha fun k k1 k2 c => ?_
    obtain ⟨c1, c2, c3⟩ := hW _ _ c
    omega
  refine
    { buff := keepD _ _ h.buff (by omega), live := keepD _ _ h.live (by omega),
      availIn := keepS _ _ h.availIn (by omega) (by simp only [enc32_length]; omega),
      totalLo := keepS _ _ h.totalLo (by omega) (by simp only [enc32_length]; omega),
      totalHi := keepS _ _ h.totalHi (by omega) (by simp only [enc32_length]; omega),
      cursor := h.cursor.keep keepS,
      input := fun l => ?_ }
  have hi := h.input l
  obtain ⟨o, ho, hl, hs⟩ := hi.obj
  obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
  refine ⟨⟨o', h1, h2.trans hl, by omega⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
  refine F.at_ (hi.bytes k k1 k2) fun j j1 j2 c => ?_
  obtain ⟨c1, c2, c3⟩ := hW _ _ c
  have := hi.d
  simp only [Disj, List.length_singleton] at this j2
  omega

/-! ## The loop, and the taking of the bits -/

section

variable {Λ R : Type} {step : Λ → M (Step Λ R)} {L : Layout} {g : Ghost}
  {head take check refill hi latch zero : Λ}

/-- **The loop of `GET_BITS`** is `Machine.fill`: from its head, at most `5` blocks a byte and
`2` more, to the taking block if the bits are there, and to the block of `RETURN(BZ_OK)` if the
input has run out. -/
theorem gb_loop {nn : Nat}
    (sh : GbLoop step L.dp (BitVec.ofNat 32 nn) head take check refill hi latch zero)
    (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m) (hb : s.bsLive < 32)
    (hpos : s.pos ≤ s.inEnd) (hav : s.inEnd - s.pos < 2 ^ 32) (hn : nn ≤ 24) :
    ∃ k, k ≤ 5 * ((nn + 7 - s.bsLive) / 8) + 2 ∧ ∃ m', Frame (GbW L) m m' ∧
      Core L g (fill s nn) m' ∧ Reader L g (fill s nn) m' ∧
      ∀ fuel, (Step.run step (fuel + k) head).run m =
        (Step.run step fuel (if nn ≤ (fill s nn).bsLive then take else zero)).run m' := by
  induction ha : s.inEnd - s.pos using Nat.strong_induction_on generalizing s m with
  | _ a ih =>
    have g36 : (gep L.dp [36]).run m = .ok (.mem L.db ((L.d : Int) + 36), m) :=
      run_gep1 hc.dreg 36 (by omega) (by omega) (by omega) (by omega)
    have llive : (load 32 (.mem L.db ((L.d : Int) + 36)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 s.bsLive), m) :=
      run_load32 hc.dreg (k := L.d + 36) (by omega) hr.live (by have := hc.dalign; omega)
    have hhead : (step head).run m =
        .ok (.jump (if nn ≤ s.bsLive then take else check), m) := by
      rw [sh.headB]
      unfold gbHead
      simp only [run_bind, g36, llive, ok_bind, Bits.sle_ofBitVec, Bits.run_branch,
        sle_ofNat32 nn s.bsLive (by omega) (by omega)]
      by_cases h : nn ≤ s.bsLive <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
    by_cases h : nn ≤ s.bsLive
    · have hf : fill s nn = s := by
        rw [fill, ite_eq_left (Or.inl h)]
      refine ⟨1, by omega, m, Frame.refl _ _, by rwa [hf], by rwa [hf], fun fuel => ?_⟩
      rw [run_step_succ, hhead]
      simp only [ok_bind, hf, h, ↓reduceIte]
    · have g0 : (gep L.dp []).run m = .ok (L.dp, m) :=
        run_gep0 hc.dreg (by omega) (by omega)
      have ld : (loadPtr L.dp 8).run m = .ok (L.sp, m) :=
        run_loadPtr' hc.dreg rfl hc.strm hc.dalign
      have s8 : (gep L.sp [8]).run m = .ok (.mem L.sb ((L.s : Int) + 8), m) :=
        run_gep1 hc.sreg 8 (by omega) (by omega) (by omega) (by omega)
      have lav : (load 32 (.mem L.sb ((L.s : Int) + 8)) 8).run m =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.inEnd - s.pos)), m) :=
        run_load32 hc.sreg (k := L.s + 8) (by omega) hr.availIn (by have := hc.salign; omega)
      have hzero : (BitVec.ofNat 32 (s.inEnd - s.pos) == 0) = decide (s.inEnd - s.pos = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav]
        rfl
      have hcheck : (step check).run m =
          .ok (.jump (if s.inEnd - s.pos = 0 then zero else refill), m) := by
        rw [sh.checkB]
        unfold gbCheck
        simp only [run_bind, g0, ld, s8, lav, ok_bind, Bits.eq_ofBitVec, Bits.run_branch, hzero]
        by_cases e : s.inEnd - s.pos = 0 <;>
          simp only [e, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
      by_cases e : s.inEnd - s.pos = 0
      · have hf : fill s nn = s := by
          rw [fill, ite_eq_left (Or.inr (by omega))]
        refine ⟨2, by omega, m, Frame.refl _ _, by rwa [hf], by rwa [hf], fun fuel => ?_⟩
        rw [show fuel + 2 = fuel + 1 + 1 from rfl, run_step_succ, hhead]
        simp only [ok_bind, ite_eq_right h]
        rw [run_step_succ, hcheck]
        simp only [ok_bind, ite_eq_left e, hf, h, ↓reduceIte]
      · obtain ⟨j, hj, m1, F1, hr1, run1⟩ := refill_run step L g s m head take check refill hi
          latch zero _ sh hc hr (by omega) hav (by omega)
        have hc1 : Core L g (byteIn s) m1 :=
          (hc.frame F1 (GbW_scratch L)).congr rfl rfl rfl rfl rfl
        have hf : fill s nn = fill (byteIn s) nn := by
          rw [fill, ite_eq_right (by omega)]
          rfl
        have hlive : (byteIn s).bsLive = s.bsLive + 8 := rfl
        have hp : (byteIn s).pos = s.pos + 1 := rfl
        have he : (byteIn s).inEnd = s.inEnd := rfl
        obtain ⟨k, hk, m2, F2, hc2, hr2, run2⟩ := ih ((byteIn s).inEnd - (byteIn s).pos)
          (by omega) (byteIn s) m1 hc1 hr1 (by omega) (by omega) (by omega) rfl
        refine ⟨k + 1 + j + 1 + 1, by omega, m2, F1.trans F2, by rwa [hf], by rwa [hf],
          fun fuel => ?_⟩
        have hlatch : (step latch).run m1 = .ok (.jump head, m1) := by
          rw [sh.latchB]
          rfl
        rw [show fuel + (k + 1 + j + 1 + 1) = fuel + k + 1 + j + 1 + 1 by omega, run_step_succ,
          hhead]
        simp only [ok_bind, ite_eq_right h]
        rw [run_step_succ, hcheck]
        simp only [ok_bind, ite_eq_right e]
        rw [run1, run_step_succ, hlatch]
        simp only [ok_bind]
        rw [run2, hf]

theorem one_shl (n : Nat) (h : n ≤ 24) : (1 : BitVec 32) <<< n = BitVec.ofNat 32 (2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem gbValue_toBitVec (s : PState) (n : Nat) (hn : n ≤ 24) (hl : s.bsLive - n < 32) :
    (gbValue s n).toBitVec =
      (s.bsBuff.toBitVec >>> (s.bsLive - n)) &&& (((1 : BitVec 32) <<< n) - 1) := by
  have h1 : (s.bsLive - n).toUInt32.toBitVec % 32 = BitVec.ofNat 32 (s.bsLive - n) := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  have h2 : n.toUInt32.toBitVec % 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  have h3 : (BitVec.ofNat 32 (s.bsLive - n)).toNat = s.bsLive - n := by simp; omega
  have h4 : (BitVec.ofNat 32 n).toNat = n := by simp; omega
  simp only [gbValue, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub,
    UInt32.toBitVec_shiftLeft, h1, h2, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', h3, h4]
  rfl

theorem gbValue_lt (s : PState) (n : Nat) (hn : n ≤ 24) (hl : s.bsLive - n < 32) :
    (gbValue s n).toNat < 2 ^ n := by
  have h1 : (((1 : BitVec 32) <<< n) - 1).toNat = 2 ^ n - 1 := by
    have h2 : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hn
    have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [one_shl n hn, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : (1 : BitVec 32).toNat = 1 := rfl
    omega
  show (gbValue s n).toBitVec.toNat < 2 ^ n
  rw [gbValue_toBitVec s n hn hl, BitVec.toNat_and, h1]
  have := Nat.and_le_right (n := (s.bsBuff.toBitVec >>> (s.bsLive - n)).toNat) (m := 2 ^ n - 1)
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- What both forms of the taking block do with `bsBuff` and `bsLive`, and what they leave. -/
theorem take_ops {nn : Nat} (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hl : nn ≤ s.bsLive) (hn : nn ≤ 24) :
    (gep L.dp [32]).run m = .ok (.mem L.db ((L.d : Int) + 32), m) ∧
    (load 32 (.mem L.db ((L.d : Int) + 32)) 8).run m =
      .ok (Bits.ofBitVec s.bsBuff.toBitVec, m) ∧
    (gep L.dp [36]).run m = .ok (.mem L.db ((L.d : Int) + 36), m) ∧
    (load 32 (.mem L.db ((L.d : Int) + 36)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.bsLive), m) ∧
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 s.bsLive))
      (Bits.ofBitVec (BitVec.ofNat 32 nn))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (s.bsLive - nn)), m) ∧
    (lshr (Bits.ofBitVec s.bsBuff.toBitVec)
      (Bits.ofBitVec (BitVec.ofNat 32 (s.bsLive - nn)))).run m =
      .ok (Bits.ofBitVec (s.bsBuff.toBitVec >>> (s.bsLive - nn)), m) ∧
    (store (Bits.ofBitVec (BitVec.ofNat 32 (s.bsLive - nn))) (.mem L.db ((L.d : Int) + 36)) 4).run
      m = .ok ((), putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) ∧
    Frame (GbW L) m (putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) ∧
    Core L g (gbDrop s nn)
      (putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) ∧
    Reader L g (gbDrop s nn)
      (putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) := by
  have hD := hc.dreg
  have halign := hc.dalign
  have F : Frame (GbW L) m
      (putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) :=
    (Frame.refl _ _).put fun k h1 h2 => by
      simp only [enc32_length] at h2
      exact Or.inl ⟨rfl, by omega, by omega⟩
  refine ⟨run_gep1 hD 32 (by omega) (by omega) (by omega) (by omega),
    run_load32 hD (k := L.d + 32) (by omega) hr.buff (by omega),
    run_gep1 hD 36 (by omega) (by omega) (by omega) (by omega),
    run_load32 hD (k := L.d + 36) (by omega) hr.live (by omega), ?_, ?_, ?_, F,
    (hc.frame F (GbW_scratch L)).congr rfl rfl rfl rfl rfl, ?_⟩
  · rw [run_sub_nsw (ssub_small _ _ (by omega) (by omega)), ofNat32_sub _ _ hl]
  · have e : (BitVec.ofNat 32 (s.bsLive - nn)).toNat = s.bsLive - nn := by simp; omega
    rw [run_lshr (by omega), e]
  · exact run_store32 (k := L.d + 36) hD (by omega) (by omega) (by omega) (by omega)
  · have hds := hc.ds
    have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
        At (putBytes m L.db (L.d + 36) (encode 32 (BitVec.ofNat 32 (s.bsLive - nn)))) L.sb o bs :=
      fun o bs ha h1 h2 => ha.put (by simp only [Disj, enc32_length] at hds ⊢; omega)
    refine
      { buff := hr.buff.put (by simp only [Disj, enc32_length]; omega),
        live := at_put (hD.sub (o' := L.d + 36) (n' := 4) (by omega) (by omega))
          (by simp [enc32_length]),
        availIn := keepS _ _ hr.availIn (by omega) (by simp only [enc32_length]; omega),
        totalLo := keepS _ _ hr.totalLo (by omega) (by simp only [enc32_length]; omega),
        totalHi := keepS _ _ hr.totalHi (by omega) (by simp only [enc32_length]; omega),
        cursor := hr.cursor.keep keepS,
        input := fun l => ?_ }
    have hi := hr.input l
    obtain ⟨o, ho, hlv, hs⟩ := hi.obj
    obtain ⟨o', h1, h2, _, _, h3, _⟩ := F.obj _ _ ho
    refine ⟨⟨o', h1, h2.trans hlv, ?_⟩, fun k k1 k2 => ?_, hi.d, hi.s_, hi.work⟩
    · show L.io + s.inEnd ≤ o'.bytes.size
      omega
    · have := hi.d
      have k1' : s.pos ≤ k := k1
      have k2' : k < s.inEnd := k2
      refine (hi.bytes k k1 k2).put ?_
      simp only [Disj, List.length_singleton, enc32_length] at this ⊢
      omega

/-- The taking block of a `GET_BITS` with a constant `nnn`. -/
theorem gbTake_run {nn : Nat} {mask : BitVec 32} (k : Bits 32 → M (Step Λ R)) (s : PState)
    (m : Mem) (hc : Core L g s m) (hr : Reader L g s m) (hb : s.bsLive < 32) (hl : nn ≤ s.bsLive)
    (hn : nn ≤ 24) (hmask : mask = ((1 : BitVec 32) <<< nn) - 1) :
    ∃ m', Frame (GbW L) m m' ∧ Core L g (gbDrop s nn) m' ∧ Reader L g (gbDrop s nn) m' ∧
      (gbTake L.dp (BitVec.ofNat 32 nn) mask k).run m =
        (k (Bits.ofBitVec (gbValue s nn).toBitVec)).run m' := by
  obtain ⟨g32, lbuf, g36, llive, hsub, hshr, hst, F, hc', hr'⟩ :=
    take_ops (L := L) (g := g) s m hc hr hb hl hn
  refine ⟨_, F, hc', hr', ?_⟩
  unfold gbTake
  simp only [run_bind, g32, lbuf, g36, llive, hsub, hshr, hst, ok_bind, Bits.and_ofBitVec]
  rw [gbValue_toBitVec s nn hn (by omega), hmask]

/-- The taking block of a `GET_BITS` whose `nnn` is `zn`. -/
theorem gbTakeVar_run {nn : Nat} (k : Bits 32 → M (Step Λ R)) (s : PState) (m : Mem)
    (hc : Core L g s m) (hr : Reader L g s m) (hb : s.bsLive < 32) (hl : nn ≤ s.bsLive)
    (hn : nn ≤ 24) :
    ∃ m', Frame (GbW L) m m' ∧ Core L g (gbDrop s nn) m' ∧ Reader L g (gbDrop s nn) m' ∧
      (gbTakeVar L.dp (BitVec.ofNat 32 nn) k).run m =
        (k (Bits.ofBitVec (gbValue s nn).toBitVec)).run m' := by
  obtain ⟨g32, lbuf, g36, llive, hsub, hshr, hst, F, hc', hr'⟩ :=
    take_ops (L := L) (g := g) s m hc hr hb hl hn
  refine ⟨_, F, hc', hr', ?_⟩
  have e : (BitVec.ofNat 32 nn).toNat = nn := by simp; omega
  have hshl : (shl false false (Bits.ofBitVec (1 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 nn))).run m =
      .ok (Bits.ofBitVec ((1 : BitVec 32) <<< nn), m) := by
    rw [run_shl (by omega), e]
  have hm1 : (sub true false (Bits.ofBitVec ((1 : BitVec 32) <<< nn))
      (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (((1 : BitVec 32) <<< nn) - 1), m) := by
    refine run_sub_nsw ?_
    have h2 : 2 ^ nn ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hn
    rw [one_shl nn hn, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
    exact ssub_small _ _ (by omega) (by omega)
  unfold gbTakeVar
  simp only [run_bind, g32, lbuf, g36, llive, hsub, hshr, hshl, hm1, hst, ok_bind,
    Bits.and_ofBitVec]
  rw [gbValue_toBitVec s nn hn (by omega)]

end

/-! ## `GET_BITS` as `Machine.getBits`

One lemma for each shape of a use: `gb_const` where `nnn` is a constant, `gb_var` where it is
`zn`. Each runs from the loop's head and says what both ways of ending leave. -/

section

variable {Λ R : Type} {step : Λ → M (Step Λ R)} {L : Layout} {g : Ghost}
  {head take check refill hi latch zero : Λ}

/-- Where a run of `GET_BITS` from `head` ends, by what `getBits` gives: `r`, and the state `s'`.
With `n` bits `v`, the run is at `take` within `j` blocks, and `take` goes on as `k v`, on a
memory that holds `s'`. Without them it is at `zero`, the block of `RETURN(BZ_OK)`. -/
def GbEnds (step : Λ → M (Step Λ R)) (L : Layout) (g : Ghost) (n : Nat) (head take zero : Λ)
    (k : Bits 32 → M (Step Λ R)) (j : Nat) (m : Mem) (r : Except Ret UInt32) (s' : PState) : Prop :=
  match r with
  | .ok v => v.toNat < 2 ^ n ∧ ∃ m1 m',
      (∀ fuel, (Step.run step (fuel + j) head).run m = (Step.run step fuel take).run m1) ∧
      (step take).run m1 = (k (Bits.ofBitVec v.toBitVec)).run m' ∧
      Frame (GbW L) m m' ∧ Core L g s' m' ∧ Reader L g s' m'
  | .error e => e = .needInput ∧ ∃ m',
      (∀ fuel, (Step.run step (fuel + j) head).run m = (Step.run step fuel zero).run m') ∧
      Frame (GbW L) m m' ∧ Core L g s' m' ∧ Reader L g s' m'

/-- The loop and a taking block that does what `gbDrop` says, as `getBits`. -/
theorem gb_ends {nn : Nat} {k : Bits 32 → M (Step Λ R)}
    (sh : GbLoop step L.dp (BitVec.ofNat 32 nn) head take check refill hi latch zero)
    (htake : ∀ (f : PState) (m1 : Mem), Core L g f m1 → Reader L g f m1 → f.bsLive < 32 →
      nn ≤ f.bsLive → ∃ m', Frame (GbW L) m1 m' ∧ Core L g (gbDrop f nn) m' ∧
        Reader L g (gbDrop f nn) m' ∧
        (step take).run m1 = (k (Bits.ofBitVec (gbValue f nn).toBitVec)).run m')
    (pc : Pc) (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hpos : s.pos ≤ s.inEnd) (hav : s.inEnd - s.pos < 2 ^ 32)
    (hn : nn ≤ 24) :
    ∃ j ≤ 5 * ((nn + 7 - s.bsLive) / 8) + 2,
      GbEnds step L g nn head take zero k j m ((getBits pc nn).run.run s).1
        ((getBits pc nn).run.run s).2 := by
  have hc0 : Core L g { s with pc := pc } m := hc.congr rfl rfl rfl rfl rfl
  have hr0 : Reader L g { s with pc := pc } m :=
    ⟨hr.buff, hr.live, hr.availIn, hr.totalLo, hr.totalHi, hr.cursor,
      fun c => let i := hr.input c; ⟨i.obj, i.bytes, i.d, i.s_, i.work⟩⟩
  obtain ⟨j, hj, m1, F, hc1, hr1, run⟩ :=
    gb_loop sh { s with pc := pc } m hc0 hr0 hb hpos hav hn
  have hbl : (fill { s with pc := pc } nn).bsLive < 32 := by
    rcases (fill_spec nn { s with pc := pc } hpos).2.2.2 with e | e
    · rw [e]
      exact hb
    · omega
  refine ⟨j, hj, ?_⟩
  rw [getBits_run]
  by_cases h : nn ≤ (fill { s with pc := pc } nn).bsLive
  · rw [ite_eq_left h]
    obtain ⟨m', F', hc', hr', ht⟩ := htake _ m1 hc1 hr1 hbl h
    exact ⟨gbValue_lt _ nn hn (by omega), m1, m', fun fuel => by rw [run, ite_eq_left h], ht,
      F.trans F', hc', hr'⟩
  · rw [ite_eq_right h]
    exact ⟨rfl, m1, fun fuel => by rw [run, ite_eq_right h], F, hc1, hr1⟩

/-- **`GET_BITS` with a constant `nnn`** (`decompress.c:43-65`) is `Machine.getBits`. -/
theorem gb_const {nn : Nat} {mask : BitVec 32} {k : Bits 32 → M (Step Λ R)}
    (sh : GbLoop step L.dp (BitVec.ofNat 32 nn) head take check refill hi latch zero)
    (htake : step take = gbTake L.dp (BitVec.ofNat 32 nn) mask k)
    (hmask : mask = ((1 : BitVec 32) <<< nn) - 1)
    (pc : Pc) (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hpos : s.pos ≤ s.inEnd) (hav : s.inEnd - s.pos < 2 ^ 32)
    (hn : nn ≤ 24) :
    ∃ j ≤ 5 * ((nn + 7 - s.bsLive) / 8) + 2,
      GbEnds step L g nn head take zero k j m ((getBits pc nn).run.run s).1
        ((getBits pc nn).run.run s).2 := by
  refine gb_ends sh (fun f m1 hc1 hr1 hb1 hl => ?_) pc s m hc hr hb hpos hav hn
  rw [htake]
  exact gbTake_run k f m1 hc1 hr1 hb1 hl hn hmask

/-- **`GET_BITS(.., zvec, zn)`** (`decompress.c:43-65`, used at `decompress.c:89`) is
`Machine.getBits`. -/
theorem gb_var {nn : Nat} {k : Bits 32 → M (Step Λ R)}
    (sh : GbLoop step L.dp (BitVec.ofNat 32 nn) head take check refill hi latch zero)
    (htake : step take = gbTakeVar L.dp (BitVec.ofNat 32 nn) k)
    (pc : Pc) (s : PState) (m : Mem) (hc : Core L g s m) (hr : Reader L g s m)
    (hb : s.bsLive < 32) (hpos : s.pos ≤ s.inEnd) (hav : s.inEnd - s.pos < 2 ^ 32)
    (hn : nn ≤ 24) :
    ∃ j ≤ 5 * ((nn + 7 - s.bsLive) / 8) + 2,
      GbEnds step L g nn head take zero k j m ((getBits pc nn).run.run s).1
        ((getBits pc nn).run.run s).2 := by
  refine gb_ends sh (fun f m1 hc1 hr1 hb1 hl => ?_) pc s m hc hr hb hpos hav hn
  rw [htake]
  exact gbTakeVar_run k f m1 hc1 hr1 hb1 hl hn

end

end Bzip2.Bridge.Fn.BZ2_decompress
