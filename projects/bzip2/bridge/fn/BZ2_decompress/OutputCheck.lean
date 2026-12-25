import fn.BZ2_decompress.OutputMem
import Bzip2.Proofs.Bwt.Links

/-!
# `BZ2_decompress`, the end of a block: the checks and `cftab`

`decompress.c:494-528`: from the block `bb3567` through the checks of `origPtr` and of
`unzftab`, the three loops that make `cftab` and the two that check it, to the test of
`s->smallDecompress` (`bb3680` or `bb3986`).

`blk` is the block's bytes; `unzftab` holds their counts, so every check passes and `cftab` is
`cum blk` (`Bzip2.Proofs.Bwt.Links.cftab_blockOf` is the same for the Oracle's `cftab`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge Bzip2.Proofs.Bwt.Links
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
  (putBytes toInt_ofNat32 slt_ofNat32 sle_ofNat32 ofNat_add_one32 saddOverflow_one
   ssubOverflow_one ofNat_sub_one32 zero32 one32)

/-- The bytes of the `DState` that the code after the end-of-block symbol writes: `state`,
`state_out_ch`, `state_out_len`, `rNToGo`, `rTPos`, `tPos`, `k0`, `nblock_used`, `cftab`,
`cftabCopy` and `calculatedBlockCRC`. -/
def DSw (L : Layout) : Nat → Nat → Prop := fun b k =>
  b = L.db ∧ (L.d + 8 ≤ k ∧ k < L.d + 13 ∨ L.d + 16 ≤ k ∧ k < L.d + 20 ∨
    L.d + 24 ≤ k ∧ k < L.d + 32 ∨ L.d + 60 ≤ k ∧ k < L.d + 68 ∨
    L.d + 1092 ≤ k ∧ k < L.d + 3152 ∨ L.d + 3184 ≤ k ∧ k < L.d + 3188)

/-- A write of bytes inside `DSw`, as a step of a frame. -/
theorem dsw_put {L : Layout} {W : Nat → Nat → Prop} {m₀ m : Mem} {o : Nat} {bs : List Byte}
    (h : Frame W m₀ m) (hW : ∀ b k, DSw L b k → W b k)
    (hr : ∀ k, o ≤ k → k < o + bs.length → DSw L L.db k) : Frame W m₀ (putBytes m L.db o bs) :=
  h.put fun k h1 h2 => hW _ _ (hr k h1 h2)

/-- The counts `unzftab` of a block (`decompress.c:406`, `decompress.c:483`). -/
abbrev cnt (blk : List UInt8) (k : Nat) : Nat := blk.count (UInt8.ofNat k)

theorem cnt_le_length (blk : List UInt8) (k : Nat) : cnt blk k ≤ blk.length := List.count_le_length

theorem cum_step (blk : List UInt8) (i : Nat) (hi : i < 256) :
    cum blk (i + 1) = cum blk i + cnt blk i := cum_succ blk i hi

/-- Every access of `decompress.c:503-522` is to `unzftab` (at `d + 68`) or `cftab`
(at `d + 1096`). -/
structure CheckIn (L : Layout) (blk : List UInt8) (p : Nat) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  dalign : L.d % 8 = 0
  origPtr : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p))
  unzftab : Arr32 m L.db (L.d + 68) 256 (fun k => BitVec.ofNat 32 (cnt blk k))

theorem CheckIn.frame {L blk p m m'} (h : CheckIn L blk p m) (F : Frame (DSw L) m m') :
    CheckIn L blk p m' := by
  refine ⟨F.reg h.dreg, h.dalign, F.at_ h.origPtr fun k h1 h2 c => ?_,
    h.unzftab.frame F fun k h1 h2 c => ?_⟩
  · rw [enc32_length] at h2
    obtain ⟨-, c⟩ := c
    omega
  · obtain ⟨-, c⟩ := c
    omega

/-! ## `origPtr` (`decompress.c:497-498`) -/

theorem run_origPtr_ok (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8) (p : Nat)
    (h : CheckIn L blk p m) (hx : x.nblock = BitVec.ofNat 32 blk.length) (hp : p < blk.length)
    (hn : blk.length < 2 ^ 31) : Goes E 2 (l3567 L x) m (l3577 L x (0 : BitVec 32)) m := by
  have hd := h.dalign
  have g : (gep L.dp [56]).run m = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m) :=
    gep_field h.dreg 56 (by omega)
  have l : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) := run_load32 h.dreg rfl h.origPtr (by omega)
  have c0 : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 p)) (Bits.ofBitVec (0 : BitVec 32)) =
      Bits.ofBool false := by
    rw [zero32, bits_slt _ _ (by omega) (by omega)]
    simp
  have c1 : Bits.sle x.nblock (Bits.ofBitVec (BitVec.ofNat 32 p)) = Bits.ofBool false := by
    rw [hx, bits_sle _ _ (by omega) (by omega)]
    exact congrArg _ (decide_eq_false (by omega))
  refine Goes.head (m' := m) (l' := l3571 L x) ?_ (Goes.step ?_)
  · rw [step_l3567]
    simp only [bb3567, run_bind, g, l, ok_bind, c0, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  · rw [step_l3571]
    simp only [bb3571, run_bind, g, l, ok_bind, c1, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]

/-- `origPtr >= nblock`: `BZ_DATA_ERROR`, with the memory as it was. -/
theorem run_origPtr_error (E : Env) (L : Layout) (x : Locals) (m : Mem) (p nb : Nat)
    (hD : Reg m L.db L.d 64144) (hd : L.d % 8 = 0)
    (ho : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p)))
    (hx : x.nblock = BitVec.ofNat 32 nb) (hp : nb ≤ p) (hp31 : p < 2 ^ 31) :
    Goes E 2 (l3567 L x) m (exitBlock L x (BitVec.ofInt 32 (-4))) m := by
  have g : (gep L.dp [56]).run m = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m) :=
    gep_field hD 56 (by omega)
  have l : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) := run_load32 hD rfl ho (by omega)
  have c0 : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 p)) (Bits.ofBitVec (0 : BitVec 32)) =
      Bits.ofBool false := by
    rw [zero32, bits_slt _ _ (by omega) (by omega)]
    simp
  have c1 : Bits.sle x.nblock (Bits.ofBitVec (BitVec.ofNat 32 p)) = Bits.ofBool true := by
    rw [hx, bits_sle _ _ (by omega) (by omega)]
    exact congrArg _ (decide_eq_true hp)
  refine Goes.head (m' := m) (l' := l3571 L x) ?_ (Goes.step ?_)
  · rw [step_l3567]
    simp only [bb3567, run_bind, g, l, ok_bind, c0, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  · rw [step_l3571]
    simp only [bb3571, run_bind, g, l, ok_bind, c1, Bits.run_branch, ↓reduceIte, run_pure, Bits.phi]
    rfl

/-! ## `unzftab` in range (`decompress.c:502-505`) -/

theorem run_unzftab_check (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (p : Nat) (h : CheckIn L blk p m) (hx : x.nblock = BitVec.ofNat 32 blk.length)
    (hn : blk.length < 2 ^ 31) :
    Goes E 1025 (l3577 L x (0 : BitVec 32)) m (l3595 L x) m := by
  have body : ∀ i m₁, i < 256 → m₁ = m →
      ∃ m', Goes E 4 (l3577 L x (BitVec.ofNat 32 i)) m₁ (l3577 L x (BitVec.ofNat 32 (i + 1))) m' ∧
        m' = m := by
    intro i m₁ hi e
    subst m₁
    refine ⟨m, ?_, rfl⟩
    have hu := cnt_le_length blk i
    have c0 : BitVec.sle (BitVec.ofNat 32 i) (255 : BitVec 32) = true := by
      rw [show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simpa using (show i ≤ 255 by omega)
    have g : (gep L.dp [68]).run m = .ok (.mem L.db ((L.d + 68 : Nat) : Int), m) :=
      gep_field h.dreg 68 (by omega)
    have gi : (gep (.mem L.db ((L.d + 68 : Nat) : Int)) [(i : Int) * 4]).run m =
        .ok (.mem L.db ((L.d + 68 + 4 * i : Nat) : Int), m) :=
      gep_elem (w := 4) h.dreg (by omega) (by omega) (by omega)
    have l : (load 32 (.mem L.db ((L.d + 68 + 4 * i : Nat) : Int)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)), m) :=
      run_load32 h.dreg rfl (h.unzftab i hi) (by have := h.dalign; omega)
    have ix := index_sext (m := m) i (by omega)
    refine Goes.head (m' := m) (l' := l3579 L x (BitVec.ofNat 32 i)) ?_
      (Goes.head (m' := m) (l' := l3585 L x (BitVec.ofNat 32 i)) ?_
      (Goes.head (m' := m) (l' := l3593 L x (BitVec.ofNat 32 i)) ?_ (Goes.step ?_)))
    · rw [step_l3577]
      simp only [bb3577, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3579]
      have c : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)))
          (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool false := by
        rw [zero32, bits_slt _ _ (by omega) (by omega)]
        simp
      simp only [bb3579, run_bind, g, ix, gi, l, ok_bind, c, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3585]
      have c : Bits.slt x.nblock (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i))) =
          Bits.ofBool false := by
        rw [hx, bits_slt _ _ (by omega) (by omega)]
        exact congrArg _ (decide_eq_false (by omega))
      simp only [bb3585, run_bind, g, ix, gi, l, ok_bind, c, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3593]
      simp only [bb3593, run_bind, run_inc i (by omega), ok_bind, run_pure, Bits.phi]
  obtain ⟨m', g, e⟩ := Goes.loop (fun i => l3577 L x (BitVec.ofNat 32 i)) (fun _ m' => m' = m)
    body m rfl
  subst m'
  refine g.trans (Goes.step ?_)
  rw [step_l3577]
  have c0 : BitVec.sle (BitVec.ofNat 32 256) (255 : BitVec 32) = false := by decide
  simp only [bb3577, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]

/-! ## `cftab` (`decompress.c:507-509`) -/

/-- `cftab[0] = 0; for (i = 1; i <= 256; i++) cftab[i] = unzftab[i-1];` -/
theorem run_cftab_copy (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (p : Nat) (h : CheckIn L blk p m) :
    ∃ m', Goes E 514 (l3595 L x) m (l3612 L x (1 : BitVec 32)) m' ∧ Frame (DSw L) m m' ∧
      Arr32 m' L.db (L.d + 1096) 257
        (fun j => BitVec.ofNat 32 (if j = 0 then 0 else cnt blk (j - 1))) := by
  have hd := h.dalign
  have g0 : (gep L.dp [1096]).run m = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) :=
    gep_field h.dreg 1096 (by omega)
  have g1 : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) []).run m =
      .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) :=
    run_gep0 h.dreg (by omega) (by omega)
  have s : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 1096 : Nat) : Int)) 8).run m =
      .ok ((), putBytes m L.db (L.d + 1096) (encode 32 (0 : BitVec 32))) :=
    run_store32 h.dreg rfl (by omega) (by omega) (by omega)
  have first : Goes E 1 (l3595 L x) m (l3598 L x (1 : BitVec 32))
      (putBytes m L.db (L.d + 1096) (encode 32 (0 : BitVec 32))) := by
    refine Goes.step ?_
    rw [step_l3595]
    simp only [bb3595, run_bind, g0, g1, s, ok_bind, run_pure, Bits.phi]
  have F1 : Frame (DSw L) m (putBytes m L.db (L.d + 1096) (encode 32 (0 : BitVec 32))) :=
    dsw_put (Frame.refl _ _) (fun _ _ h => h) fun k h1 h2 => by
      rw [enc32_length] at h2
      exact ⟨rfl, by omega⟩
  have A1 : Arr32 (putBytes m L.db (L.d + 1096) (encode 32 (0 : BitVec 32))) L.db (L.d + 1096)
      (0 + 1) (fun j => BitVec.ofNat 32 (if j = 0 then 0 else cnt blk (j - 1))) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    exact at_put (h.dreg.sub (o' := L.d + 1096) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  let P := fun (i : Nat) (m' : Mem) => Frame (DSw L) m m' ∧ Arr32 m' L.db (L.d + 1096) (i + 1)
    (fun j => BitVec.ofNat 32 (if j = 0 then 0 else cnt blk (j - 1)))
  have body : ∀ i m₁, i < 256 → P i m₁ →
      ∃ m', Goes E 2 (l3598 L x (BitVec.ofNat 32 (i + 1))) m₁
        (l3598 L x (BitVec.ofNat 32 (i + 1 + 1))) m' ∧ P (i + 1) m' := by
    intro i m₁ hi ⟨F, A⟩
    have h₁ := h.frame F
    have c0 : BitVec.sle (BitVec.ofNat 32 (i + 1)) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simpa using (show i + 1 ≤ 256 by omega)
    have g : (gep L.dp [68]).run m₁ = .ok (.mem L.db ((L.d + 68 : Nat) : Int), m₁) :=
      gep_field h₁.dreg 68 (by omega)
    have su := run_dec (i + 1) (by omega) (by omega) m₁
    rw [Nat.add_sub_cancel] at su
    have gi : (gep (.mem L.db ((L.d + 68 : Nat) : Int)) [(i : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 68 + 4 * i : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁.dreg (by omega) (by omega) (by omega)
    have l : (load 32 (.mem L.db ((L.d + 68 + 4 * i : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)), m₁) :=
      run_load32 h₁.dreg rfl (h₁.unzftab i hi) (by omega)
    have gc : (gep L.dp [1096]).run m₁ = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m₁) :=
      gep_field h₁.dreg 1096 (by omega)
    have gci : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [((i + 1 : Nat) : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁.dreg (by omega) (by omega) (by omega)
    have st : (store (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)))
        (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int)) 4).run m₁ =
        .ok ((), putBytes m₁ L.db (L.d + 1096 + 4 * (i + 1))
          (encode 32 (BitVec.ofNat 32 (cnt blk i)))) :=
      run_store32 h₁.dreg rfl (by omega) (by omega) (by omega)
    have ix := index_sext (m := m₁) i (by omega)
    have ix1 := index_sext (m := m₁) (i + 1) (by omega)
    refine ⟨putBytes m₁ L.db (L.d + 1096 + 4 * (i + 1)) (encode 32 (BitVec.ofNat 32 (cnt blk i))),
      Goes.head (m' := m₁) (l' := l3600 L x (BitVec.ofNat 32 (i + 1))) ?_ (Goes.step ?_),
      dsw_put F (fun _ _ h => h) fun k h1 h2 => by
        rw [enc32_length] at h2
        exact ⟨rfl, by omega⟩, ?_⟩
    · rw [step_l3598]
      simp only [bb3598, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3600]
      simp only [bb3600, run_bind, g, su, ix, gi, l, gc, ix1, gci, st,
        run_inc (i + 1) (by omega), ok_bind, run_pure, Bits.phi]
    · have := (A.put (i := i + 1) (v := BitVec.ofNat 32 (cnt blk i)) h₁.dreg (by omega) (by omega))
      intro k hk
      by_cases e : k = i + 1
      · subst e
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact at_put (h₁.dreg.sub (o' := L.d + 1096 + 4 * (i + 1)) (n' := 4) (by omega)
          (by omega)) (by rw [enc32_length])
      · have := this k (by omega)
        simpa only [e, ↓reduceIte] using this
  obtain ⟨m', g, F, A⟩ := Goes.loop (fun i => l3598 L x (BitVec.ofNat 32 (i + 1))) P body _
    ⟨F1, A1⟩
  refine ⟨m', (first.trans (g.trans (Goes.step ?_))).mono (by omega), F, A⟩
  rw [step_l3598]
  have c0 : BitVec.sle (BitVec.ofNat 32 (256 + 1)) (256 : BitVec 32) = false := by decide
  simp only [bb3598, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]

/-- `for (i = 1; i <= 256; i++) cftab[i] += cftab[i-1];` -/
theorem run_cftab_sum (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (hD : Reg m L.db L.d 64144) (hd : L.d % 8 = 0) (hn : blk.length < 2 ^ 31)
    (A0 : Arr32 m L.db (L.d + 1096) 257
      (fun j => BitVec.ofNat 32 (if j = 0 then 0 else cnt blk (j - 1)))) :
    ∃ m', Goes E 513 (l3612 L x (1 : BitVec 32)) m (l3628 L x (0 : BitVec 32)) m' ∧
      Frame (DSw L) m m' ∧
      Arr32 m' L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j)) := by
  let P := fun (i : Nat) (m' : Mem) => Frame (DSw L) m m' ∧ Arr32 m' L.db (L.d + 1096) 257
    (fun j => BitVec.ofNat 32 (if j ≤ i then cum blk j else cnt blk (j - 1)))
  have P0 : P 0 m := by
    refine ⟨Frame.refl _ _, A0.congr fun k _ => ?_⟩
    by_cases h : k = 0
    · subst h
      simp [cum]
    · simp [h, show ¬ k ≤ 0 by omega]
  have body : ∀ i m₁, i < 256 → P i m₁ →
      ∃ m', Goes E 2 (l3612 L x (BitVec.ofNat 32 (i + 1))) m₁
        (l3612 L x (BitVec.ofNat 32 (i + 1 + 1))) m' ∧ P (i + 1) m' := by
    intro i m₁ hi ⟨F, A⟩
    have h₁ := F.reg hD
    have c0 : BitVec.sle (BitVec.ofNat 32 (i + 1)) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simpa using (show i + 1 ≤ 256 by omega)
    have gc : (gep L.dp [1096]).run m₁ = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m₁) :=
      gep_field h₁ 1096 (by omega)
    have su := run_dec (i + 1) (by omega) (by omega) m₁
    rw [Nat.add_sub_cancel] at su
    have gi : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(i : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁ (by omega) (by omega) (by omega)
    have gi1 : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [((i + 1 : Nat) : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁ (by omega) (by omega) (by omega)
    have l0 : (load 32 (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)), m₁) := by
      have a := A i (by omega)
      simp only [le_refl, ↓reduceIte] at a
      exact run_load32 h₁ rfl a (by omega)
    have l1 : (load 32 (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)), m₁) := by
      have a := A (i + 1) (by omega)
      simp only [show ¬ i + 1 ≤ i by omega, ↓reduceIte, Nat.add_sub_cancel] at a
      exact run_load32 h₁ rfl a (by omega)
    have hs := cum_step blk i hi
    have hle := cum_le blk (i + 1)
    have a1 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 (cnt blk i)))
        (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)))).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk (i + 1))), m₁) := by
      have hu := cnt_le_length blk i
      have hc := cum_le blk i
      have no : ¬ BitVec.saddOverflow (BitVec.ofNat 32 (cnt blk i))
          (BitVec.ofNat 32 (cum blk i)) = true := by
        rw [BitVec.saddOverflow, toInt_ofNat32 _ (by omega), toInt_ofNat32 _ (by omega)]
        simp
        omega
      rw [run_add (fun _ => no) (by simp), ← BitVec.ofNat_add, Nat.add_comm, ← hs]
    have st : (store (Bits.ofBitVec (BitVec.ofNat 32 (cum blk (i + 1))))
        (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int)) 4).run m₁ =
        .ok ((), putBytes m₁ L.db (L.d + 1096 + 4 * (i + 1))
          (encode 32 (BitVec.ofNat 32 (cum blk (i + 1))))) :=
      run_store32 h₁ rfl (by omega) (by omega) (by omega)
    have ix := index_sext (m := m₁) i (by omega)
    have ix1 := index_sext (m := m₁) (i + 1) (by omega)
    refine ⟨putBytes m₁ L.db (L.d + 1096 + 4 * (i + 1))
        (encode 32 (BitVec.ofNat 32 (cum blk (i + 1)))),
      Goes.head (m' := m₁) (l' := l3614 L x (BitVec.ofNat 32 (i + 1))) ?_ (Goes.step ?_),
      dsw_put F (fun _ _ h => h) fun k h1 h2 => by
        rw [enc32_length] at h2
        exact ⟨rfl, by omega⟩, ?_⟩
    · rw [step_l3612]
      simp only [bb3612, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3614]
      simp only [bb3614, run_bind, gc, su, ix, gi, l0, ix1, gi1, l1, a1, st,
        run_inc (i + 1) (by omega), ok_bind, run_pure, Bits.phi]
    · refine (A.put (i := i + 1) h₁ (by omega) (by omega)).congr fun k _ => ?_
      by_cases e : k = i + 1
      · subst e
        simp
      · have : (k ≤ i + 1) = (k ≤ i) := propext (by omega)
        simp only [e, ↓reduceIte, this]
  obtain ⟨m', g, F, A⟩ := Goes.loop (fun i => l3612 L x (BitVec.ofNat 32 (i + 1))) P body m P0
  refine ⟨m', (g.trans (Goes.step ?_)).mono (by omega), F, A.congr fun k hk => ?_⟩
  · rw [step_l3612]
    have c0 : BitVec.sle (BitVec.ofNat 32 (256 + 1)) (256 : BitVec 32) = false := by decide
    simp only [bb3612, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  · simp [show k ≤ 256 by omega]

/-! ## `cftab` in range and non-descending (`decompress.c:511-522`) -/

theorem run_cftab_range (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (hD : Reg m L.db L.d 64144) (hd : L.d % 8 = 0) (hn : blk.length < 2 ^ 31)
    (hx : x.nblock = BitVec.ofNat 32 blk.length)
    (A : Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j))) :
    Goes E 1029 (l3628 L x (0 : BitVec 32)) m (l3647 L x (1 : BitVec 32)) m := by
  have body : ∀ i m₁, i < 257 → m₁ = m →
      ∃ m', Goes E 4 (l3628 L x (BitVec.ofNat 32 i)) m₁ (l3628 L x (BitVec.ofNat 32 (i + 1))) m' ∧
        m' = m := by
    intro i m₁ hi e
    subst m₁
    refine ⟨m, ?_, rfl⟩
    have hc := cum_le blk i
    have c0 : BitVec.sle (BitVec.ofNat 32 i) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simpa using (show i ≤ 256 by omega)
    have g : (gep L.dp [1096]).run m = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) :=
      gep_field hD 1096 (by omega)
    have gi : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(i : Int) * 4]).run m =
        .ok (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int), m) :=
      gep_elem (w := 4) hD (by omega) (by omega) (by omega)
    have l : (load 32 (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)), m) :=
      run_load32 hD rfl (A i hi) (by omega)
    have ix := index_sext (m := m) i (by omega)
    refine Goes.head (m' := m) (l' := l3630 L x (BitVec.ofNat 32 i)) ?_
      (Goes.head (m' := m) (l' := l3636 L x (BitVec.ofNat 32 i)) ?_
      (Goes.head (m' := m) (l' := l3644 L x (BitVec.ofNat 32 i)) ?_ (Goes.step ?_)))
    · rw [step_l3628]
      simp only [bb3628, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3630]
      have c : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)))
          (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool false := by
        rw [zero32, bits_slt _ _ (by omega) (by omega)]
        simp
      simp only [bb3630, run_bind, g, ix, gi, l, ok_bind, c, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3636]
      have c : Bits.slt x.nblock (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i))) =
          Bits.ofBool false := by
        rw [hx, bits_slt _ _ (by omega) (by omega)]
        exact congrArg _ (decide_eq_false (by omega))
      simp only [bb3636, run_bind, g, ix, gi, l, ok_bind, c, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3644]
      simp only [bb3644, run_bind, run_inc i (by omega), ok_bind, run_pure, Bits.phi]
  obtain ⟨m', g, e⟩ := Goes.loop (fun i => l3628 L x (BitVec.ofNat 32 i)) (fun _ m' => m' = m)
    body m rfl
  subst m'
  refine (g.trans (Goes.step ?_)).mono (by omega)
  rw [step_l3628]
  have c0 : BitVec.sle (BitVec.ofNat 32 257) (256 : BitVec 32) = false := by decide
  simp only [bb3628, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]

theorem run_cftab_mono (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (hD : Reg m L.db L.d 64144) (hd : L.d % 8 = 0) (hn : blk.length < 2 ^ 31)
    (A : Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j))) :
    Goes E 769 (l3647 L x (1 : BitVec 32)) m (l3664 L x) m := by
  have body : ∀ i m₁, i < 256 → m₁ = m →
      ∃ m', Goes E 3 (l3647 L x (BitVec.ofNat 32 (i + 1))) m₁
        (l3647 L x (BitVec.ofNat 32 (i + 1 + 1))) m' ∧ m' = m := by
    intro i m₁ hi e
    subst m₁
    refine ⟨m, ?_, rfl⟩
    have hc := cum_le blk (i + 1)
    have hs := cum_step blk i hi
    have c0 : BitVec.sle (BitVec.ofNat 32 (i + 1)) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simpa using (show i + 1 ≤ 256 by omega)
    have g : (gep L.dp [1096]).run m = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) :=
      gep_field hD 1096 (by omega)
    have su := run_dec (i + 1) (by omega) (by omega) m
    rw [Nat.add_sub_cancel] at su
    have gi : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(i : Int) * 4]).run m =
        .ok (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int), m) :=
      gep_elem (w := 4) hD (by omega) (by omega) (by omega)
    have gi1 : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [((i + 1 : Nat) : Int) * 4]).run m =
        .ok (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int), m) :=
      gep_elem (w := 4) hD (by omega) (by omega) (by omega)
    have l0 : (load 32 (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)), m) :=
      run_load32 hD rfl (A i (by omega)) (by omega)
    have l1 : (load 32 (.mem L.db ((L.d + 1096 + 4 * (i + 1) : Nat) : Int)) 4).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk (i + 1))), m) :=
      run_load32 hD rfl (A (i + 1) (by omega)) (by omega)
    have ix := index_sext (m := m) i (by omega)
    have ix1 := index_sext (m := m) (i + 1) (by omega)
    refine Goes.head (m' := m) (l' := l3649 L x (BitVec.ofNat 32 (i + 1))) ?_
      (Goes.head (m' := m) (l' := l3662 L x (BitVec.ofNat 32 (i + 1))) ?_ (Goes.step ?_))
    · rw [step_l3647]
      simp only [bb3647, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3649]
      have c : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 (cum blk (i + 1))))
          (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i))) = Bits.ofBool false := by
        have := cum_le blk i
        rw [bits_slt _ _ (by omega) (by omega)]
        exact congrArg _ (decide_eq_false (by omega))
      simp only [bb3649, run_bind, g, su, ix, gi, l0, ix1, gi1, l1, ok_bind, c,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3662]
      simp only [bb3662, run_bind, run_inc (i + 1) (by omega), ok_bind, run_pure, Bits.phi]
  obtain ⟨m', g, e⟩ := Goes.loop (fun i => l3647 L x (BitVec.ofNat 32 (i + 1)))
    (fun _ m' => m' = m) body m rfl
  subst m'
  refine (g.trans (Goes.step ?_)).mono (by omega)
  rw [step_l3647]
  have c0 : BitVec.sle (BitVec.ofNat 32 (256 + 1)) (256 : BitVec 32) = false := by decide
  simp only [bb3647, run_bind, ok_bind, Bits.sle_ofBitVec, c0, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]

/-! ## The stores before the two modes (`decompress.c:524-532`) -/

/-- `state`, `state_out_ch`, `state_out_len` and `calculatedBlockCRC`. -/
def FieldW (L : Layout) : Nat → Nat → Prop := fun b k =>
  b = L.db ∧ (L.d + 8 ≤ k ∧ k < L.d + 13 ∨ L.d + 16 ≤ k ∧ k < L.d + 20 ∨
    L.d + 3184 ≤ k ∧ k < L.d + 3188)

theorem FieldW_DSw (L : Layout) : ∀ b k, FieldW L b k → DSw L b k := by
  intro b k ⟨h, c⟩
  exact ⟨h, by omega⟩

/-- `state_out_len = 0; state_out_ch = 0; BZ_INITIALISE_CRC; state = BZ_X_OUTPUT;`, the verbose
message, and the test of `smallDecompress`. -/
theorem run_output_fields (E : Env) (L : Layout) (x : Locals) (m : Mem) (W : Nat → Nat → Prop)
    (hW : ∀ b k, DSw L b k → W b k) (hc : Callees E) (small : Bool) (vb : BitVec 32)
    (hD : Reg m L.db L.d 64144) (hd : L.d % 8 = 0)
    (hs : At m L.db (L.d + 44) [boolByte small])
    (hv : At m L.db (L.d + 52) (encode 32 vb))
    (hp : 2 ≤ vb.toInt → PrintGlobals E W m) :
    ∃ m', Goes E 3 (l3664 L x) m
        (if small then l3680 L x (0 : BitVec 32) else l3986 L x (0 : BitVec 32)) m' ∧
      Frame (FieldW L) m m' ∧ At m' L.db (L.d + 8) (encode 32 (2 : BitVec 32)) ∧
      At m' L.db (L.d + 12) [.val (0 : BitVec 8)] ∧
      At m' L.db (L.d + 16) (encode 32 (0 : BitVec 32)) ∧
      At m' L.db (L.d + 3184) (encode 32 (BitVec.ofInt 32 (-1))) := by
  let m1 := putBytes m L.db (L.d + 16) (encode 32 (0 : BitVec 32))
  let m2 := putBytes m1 L.db (L.d + 12) [.val (0 : BitVec 8)]
  let m3 := putBytes m2 L.db (L.d + 3184) (encode 32 (BitVec.ofInt 32 (-1)))
  let m4 := putBytes m3 L.db (L.d + 8) (encode 32 (2 : BitVec 32))
  have h1 : Reg m1 L.db L.d 64144 := hD.put
  have h2 : Reg m2 L.db L.d 64144 := h1.put
  have h3 : Reg m3 L.db L.d 64144 := h2.put
  have h4 : Reg m4 L.db L.d 64144 := h3.put
  have F1 : Frame (FieldW L) m m1 := (Frame.refl _ _).put fun k a b => by
    rw [enc32_length] at b
    exact ⟨rfl, by omega⟩
  have F2 : Frame (FieldW L) m m2 := F1.put fun k a b => by
    simp only [List.length_singleton] at b
    exact ⟨rfl, by omega⟩
  have F3 : Frame (FieldW L) m m3 := F2.put fun k a b => by
    rw [enc32_length] at b
    exact ⟨rfl, by omega⟩
  have F4 : Frame (FieldW L) m m4 := F3.put fun k a b => by
    rw [enc32_length] at b
    exact ⟨rfl, by omega⟩
  have A16 : At m4 L.db (L.d + 16) (encode 32 (0 : BitVec 32)) := by
    refine (((at_put (hD.sub (o' := L.d + 16) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_).put ?_).put ?_
    all_goals
      simp only [Disj, enc32_length, List.length_singleton]
      omega
  have A12 : At m4 L.db (L.d + 12) [.val (0 : BitVec 8)] := by
    refine ((at_put (h1.sub (o' := L.d + 12) (n' := 1) (by omega) (by omega))
      (by simp)).put ?_).put ?_
    all_goals
      simp only [Disj, enc32_length, List.length_singleton]
      omega
  have A3184 : At m4 L.db (L.d + 3184) (encode 32 (BitVec.ofInt 32 (-1))) := by
    refine (at_put (h2.sub (o' := L.d + 3184) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_
    simp only [Disj, enc32_length]
    omega
  have A8 : At m4 L.db (L.d + 8) (encode 32 (2 : BitVec 32)) :=
    at_put (h3.sub (o' := L.d + 8) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have Av : At m4 L.db (L.d + 52) (encode 32 vb) := F4.at_ hv fun k a b c => by
    rw [enc32_length] at b
    obtain ⟨-, c⟩ := c
    omega
  have As : At m4 L.db (L.d + 44) [boolByte small] := F4.at_ hs fun k a b c => by
    simp only [List.length_singleton] at b
    obtain ⟨-, c⟩ := c
    omega
  have g16 : (gep L.dp [16]).run m = .ok (.mem L.db ((L.d + 16 : Nat) : Int), m) :=
    gep_field hD 16 (by omega)
  have s16 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 16 : Nat) : Int)) 8).run m =
      .ok ((), m1) := run_store32 hD rfl (by omega) (by omega) (by omega)
  have g12 : (gep L.dp [12]).run m1 = .ok (.mem L.db ((L.d + 12 : Nat) : Int), m1) :=
    gep_field h1 12 (by omega)
  have s12 : (store (Bits.ofBitVec (0 : BitVec 8)) (.mem L.db ((L.d + 12 : Nat) : Int)) 4).run m1 =
      .ok ((), m2) := by
    have e : encode 8 (0 : BitVec 8) = [.val (0 : BitVec 8)] := by decide
    unfold store
    rw [bytes_ofBitVec, e]
    exact run_storeBytes' h1 rfl (by omega) (by simp) (by omega)
  have g3184 : (gep L.dp [3184]).run m2 = .ok (.mem L.db ((L.d + 3184 : Nat) : Int), m2) :=
    gep_field h2 3184 (by omega)
  have s3184 : (store (Bits.ofBitVec (BitVec.ofInt 32 (-1)))
      (.mem L.db ((L.d + 3184 : Nat) : Int)) 8).run m2 = .ok ((), m3) :=
    run_store32 h2 rfl (by omega) (by omega) (by omega)
  have g8 : (gep L.dp [8]).run m3 = .ok (.mem L.db ((L.d + 8 : Nat) : Int), m3) :=
    gep_field h3 8 (by omega)
  have s8 : (store (Bits.ofBitVec (2 : BitVec 32)) (.mem L.db ((L.d + 8 : Nat) : Int)) 8).run m3 =
      .ok ((), m4) := run_store32 h3 rfl (by omega) (by omega) (by omega)
  have g52 : (gep L.dp [52]).run m4 = .ok (.mem L.db ((L.d + 52 : Nat) : Int), m4) :=
    gep_field h4 52 (by omega)
  have l52 : (load 32 (.mem L.db ((L.d + 52 : Nat) : Int)) 4).run m4 =
      .ok (Bits.ofBitVec vb, m4) := run_load32 h4 rfl Av (by omega)
  have g44 : (gep L.dp [44]).run m4 = .ok (.mem L.db ((L.d + 44 : Nat) : Int), m4) :=
    gep_field h4 44 (by omega)
  have l44 : (load 8 (.mem L.db ((L.d + 44 : Nat) : Int)) 4).run m4 =
      .ok (Bits.ofBitVec (if small then 1 else 0 : BitVec 8), m4) := by
    have As' : At m4 L.db (L.d + 44) [.val (if small then 1 else 0 : BitVec 8)] := As
    obtain ⟨obj, hb, hl, _, _⟩ := h4
    obtain ⟨obj', hb', hsz, hr⟩ := As'.bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hsz hr
    refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hr]
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  have last : Goes E 1 (l3675 L x) m4
      (if small then l3680 L x (0 : BitVec 32) else l3986 L x (0 : BitVec 32)) m4 := by
    refine Goes.step ?_
    rw [step_l3675]
    have c : ((if small then 1 else 0 : BitVec 8) != (0 : BitVec 8)) = small := by
      cases small <;> rfl
    simp only [bb3675, run_bind, g44, l44, ok_bind, Bits.ne_ofBitVec, c, Bits.run_branch]
    cases small <;> simp only [Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi] <;> rfl
  refine ⟨m4, ?_, F4, A8, A12, A16, A3184⟩
  by_cases hverb : 2 ≤ vb.toInt
  case neg =>
    have c : BitVec.sle (2 : BitVec 32) vb = false := by
      rw [BitVec.sle]
      exact decide_eq_false hverb
    refine (Goes.head (m' := m4) (l' := l3675 L x) ?_ last).mono (by omega)
    rw [step_l3664]
    simp only [bb3664, run_bind, g16, s16, g12, s12, g3184, s3184, g8, s8, g52, l52, ok_bind,
      Bits.sle_ofBitVec, c, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  case pos =>
    have c : BitVec.sle (2 : BitVec 32) vb = true := by
      rw [BitVec.sle]
      exact decide_eq_true hverb
    have P := (hp hverb).frame (F4.mono fun b k h => hW b k (FieldW_DSw L b k h))
    refine Goes.head (m' := m4) (l' := l3672 L x) ?_
      (Goes.head (m' := m4) (l' := l3675 L x) ?_ last)
    · rw [step_l3664]
      simp only [bb3664, run_bind, g16, s16, g12, s12, g3184, s3184, g8, s8, g52, l52, ok_bind,
        Bits.sle_ofBitVec, c, Bits.run_branch, ↓reduceIte, run_pure, Bits.phi]
    · exact print_output_run hc P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## The whole part -/

/-- **The checks and `cftab`** (`decompress.c:497-532`) on a block `blk` with `origPtr` inside
it: every check passes, `cftab` is the Oracle's, and the run is at the first block of the mode's
loop. -/
theorem run_check (E : Env) (L : Layout) (x : Locals) (m : Mem) (W : Nat → Nat → Prop)
    (hW : ∀ b k, DSw L b k → W b k) (hc : Callees E) (small : Bool) (vb : BitVec 32)
    (blk : List UInt8) (p : Nat) (h : CheckIn L blk p m)
    (hx : x.nblock = BitVec.ofNat 32 blk.length) (hp : p < blk.length)
    (hn : blk.length < 2 ^ 31)
    (hs : At m L.db (L.d + 44) [boolByte small])
    (hv : At m L.db (L.d + 52) (encode 32 vb))
    (hpr : 2 ≤ vb.toInt → PrintGlobals E W m) :
    ∃ m', Goes E 3855 (l3567 L x) m
        (if small then l3680 L x (0 : BitVec 32) else l3986 L x (0 : BitVec 32)) m' ∧
      Frame (DSw L) m m' ∧ Arr32 m' L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j)) ∧
      At m' L.db (L.d + 8) (encode 32 (2 : BitVec 32)) ∧
      At m' L.db (L.d + 12) [.val (0 : BitVec 8)] ∧
      At m' L.db (L.d + 16) (encode 32 (0 : BitVec 32)) ∧
      At m' L.db (L.d + 3184) (encode 32 (BitVec.ofInt 32 (-1))) := by
  have g1 := run_origPtr_ok E L x m blk p h hx hp hn
  have g2 := run_unzftab_check E L x m blk p h hx hn
  obtain ⟨m1, g3, F1, A1⟩ := run_cftab_copy E L x m blk p h
  have h1 := h.frame F1
  obtain ⟨m2, g4, F2, A2⟩ := run_cftab_sum E L x m1 blk h1.dreg h1.dalign hn A1
  have F12 := F1.trans F2
  have h2 := h.frame F12
  have g5 := run_cftab_range E L x m2 blk h2.dreg h2.dalign hn hx A2
  have g6 := run_cftab_mono E L x m2 blk h2.dreg h2.dalign hn A2
  have keep : ∀ o bs, At m L.db o bs → (o = L.d + 44 ∧ bs.length = 1) ∨
      (o = L.d + 52 ∧ bs.length = 4) → At m2 L.db o bs := by
    intro o bs ha e
    refine F12.at_ ha fun k a b c => ?_
    obtain ⟨-, c⟩ := c
    omega
  obtain ⟨m3, g7, F3, A8, A12, A16, A3184⟩ := run_output_fields E L x m2 W hW hc small vb h2.dreg
    h2.dalign (keep _ _ hs (Or.inl ⟨rfl, rfl⟩)) (keep _ _ hv (Or.inr ⟨rfl, enc32_length _⟩))
    (fun c => (hpr c).frame (F12.mono hW))
  refine ⟨m3, (g1.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans g7)))))).mono (by omega),
    F12.trans (F3.mono (FieldW_DSw L)), A2.frame F3 fun k a b c => ?_, A8, A12, A16, A3184⟩
  obtain ⟨-, c⟩ := c
  omega

end Bzip2.Bridge.Fn.BZ2_decompress
