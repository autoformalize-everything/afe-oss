import fn.BZ2_decompress.OutputCheck
import fn.BZ2_decompress.SmallWalk

/-!
# `BZ2_decompress`, the end of a block in fast mode

`decompress.c:563-582`: from `bb3986`, the loop that puts the links of the inverse transform in
`tt`, then `tPos = tt[origPtr] >> 8` and the first byte, `BZ_GET_FAST`, with the mask in a
randomised block. The table and the fields left are those of `fastState`, which is what the
Oracle's `finishBlock` returns (`finishBlock_run`).
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Proofs.Bwt.Links Bzip2.Proofs.Bwt.Slots
open Bzip2.Proofs.Rle.Symbols (blockOf)
open Bzip2.Oracle.Decompress.Block
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
  (putBytes toInt_ofNat32 ofNat_add_one32 zero32 one32)

/-! ## The link loop on numbers -/

/-- One pass of the loop (`decompress.c:566-570`), as `links` does it. -/
def linkStep (i : Nat) (s : Array UInt32 × Array Nat) : Array UInt32 × Array Nat :=
  let uc := (s.1[i]! &&& 0xff).toNat
  (s.1.modify s.2[uc]! (· ||| (i.toUInt32 <<< 8)), s.2.modify uc (· + 1))

/-- The first `k` passes. -/
def linkPasses (s : Array UInt32 × Array Nat) : Nat → Array UInt32 × Array Nat
  | 0 => s
  | k + 1 => linkStep k (linkPasses s k)

theorem links_eq_linkPasses (raw : Array UInt32) (c : Array Nat) :
    links raw c = (linkPasses (raw, c) raw.size).1 := by
  have fold : ∀ n, (List.range' 0 n).foldl (fun s i => linkStep i s) (raw, c) =
      linkPasses (raw, c) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_concat, List.foldl_append, ih]
      simp [linkPasses]
  have heq : links raw c =
      (forIn (List.range' 0 raw.size) (raw, c)
        fun j t => pure (ForInStep.yield (linkStep j t)) :
          Id (Array UInt32 × Array Nat)).1 := by
    unfold links
    simp only [Id.run_bind, Id.run_pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [Id.run]
    simp [linkStep]
  rw [heq, List.forIn_pure_yield_eq_foldl, fold]
  rfl

theorem low_or_shift (x y : UInt32) : (x ||| (y <<< 8)) &&& 0xff = x &&& 0xff := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h : i < 8
  · have : (y.toBitVec <<< ((8 : UInt32).toBitVec % 32)).getLsbD i = false := by
      rw [show (8 : UInt32).toBitVec % 32 = 8#32 from by decide, BitVec.shiftLeft_eq',
        BitVec.getLsbD_shiftLeft]
      simp [h]
    rw [this, Bool.or_false]
  · have : (0xff : UInt32).toBitVec.getLsbD i = false := by
      rw [show (0xff : UInt32).toBitVec = (BitVec.allOnes 8).setWidth 32 from by decide,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [h]
    rw [this, Bool.and_false, Bool.and_false]

/-- What the table and the counts are after `k` passes, from the block's bytes and `cftab`. -/
structure LinkInv (blk : List UInt8) (k : Nat) (s : Array UInt32 × Array Nat) : Prop where
  size : s.1.size = blk.length
  csize : s.2.size = 257
  low : ∀ j < blk.length, (s.1[j]! &&& 0xff).toNat = (blk.getD j 0).toNat
  cursor : ∀ b : UInt8, s.2[b.toNat]! = countAt blk k b
  top : s.2[256]! = cum blk 256

theorem linkPasses_inv (blk : List UInt8) (k : Nat) (hk : k ≤ blk.length) :
    LinkInv blk k (linkPasses ((blockOf blk).tt, cumArr blk) k) := by
  have size0 : (blockOf blk).tt.size = blk.length := by simp [blockOf]
  induction k with
  | zero =>
    refine ⟨size0, cumArr_size blk, fun j hj => ?_, fun b => ?_, ?_⟩
    · have : (blockOf blk).tt[j]! = (blk.getD j 0).toUInt32 := by
        rw [getElem!_pos _ j (by omega)]
        simp [blockOf, hj]
      simp only [linkPasses, this]
      have h := congrArg UInt8.toNat (lowByte_toUInt32 (blk.getD j 0))
      simpa [lowByte] using h
    · simp only [linkPasses, countAt, List.take_zero, List.count_nil, Nat.add_zero]
      exact cumArr_get blk b
    · exact cumArr_get_nat blk 256 le_rfl
  | succ k ih =>
    have I := ih (by omega)
    have hkL : k < blk.length := by omega
    simp only [linkPasses, linkStep]
    generalize linkPasses ((blockOf blk).tt, cumArr blk) k = s at I ⊢
    have huc : (s.1[k]! &&& 0xff).toNat = (blk.getD k 0).toNat := I.low k hkL
    have hlt := (blk.getD k 0).toNat_lt
    refine ⟨by simpa using I.size, by simpa using I.csize, fun j hj => ?_, fun b => ?_, ?_⟩
    · have hj' : j < s.1.size := by rw [I.size]; exact hj
      have : (s.1.modify s.2[(s.1[k]! &&& 0xff).toNat]! (· ||| (k.toUInt32 <<< 8)))[j]! &&& 0xff =
          s.1[j]! &&& 0xff := by
        rw [getElem!_pos _ j (by simpa using hj'), Array.getElem_modify, getElem!_pos s.1 j hj']
        split
        · exact low_or_shift _ _
        · rfl
      simp only [this]
      exact I.low j hj
    · have hb : b.toNat < s.2.size := by
        have := b.toNat_lt
        have := I.csize
        omega
      have hm : (s.2.modify (blk.getD k 0).toNat (· + 1))[b.toNat]! =
          if (blk.getD k 0).toNat = b.toNat then s.2[b.toNat]! + 1 else s.2[b.toNat]! := by
        simp [getElem!_pos, hb, Array.getElem_modify]
      simp only [huc]
      rw [hm, I.cursor b, countAt_succ blk k hkL b]
      by_cases h : blk.getD k 0 = b
      · rw [ite_eq_left (congrArg UInt8.toNat h), ite_eq_left (beq_iff_eq.mpr h)]
      · rw [ite_eq_right (fun e => h (UInt8.toNat_inj.mp e)),
          ite_eq_right (fun e => h (beq_iff_eq.mp e)), Nat.add_zero]
    · have h256 : 256 < s.2.size := by rw [I.csize]; omega
      have hm : (s.2.modify (blk.getD k 0).toNat (· + 1))[256]! = s.2[256]! := by
        rw [getElem!_pos (s.2.modify (blk.getD k 0).toNat (· + 1)) 256 (by simpa using h256),
          Array.getElem_modify, getElem!_pos s.2 256 h256]
        split
        · omega
        · rfl
      simp only [huc]
      rw [hm, I.top]

/-- The entry the pass `k` writes: the row of byte `k`, inside the block. -/
theorem LinkInv.slot_lt {blk k s} (I : LinkInv blk k s) (hk : k < blk.length) :
    s.2[(blk.getD k 0).toNat]! < blk.length := by
  rw [I.cursor, countAt_current]
  exact Bzip2.Proofs.Bwt.Slots.slot_lt blk k hk

theorem fastTT_links (blk : List UInt8) (hL : blk.length < 2 ^ 24) :
    ∀ j < blk.length, ((fastTT blk)[j]! >>> 8).toNat < blk.length := by
  intro j hj
  have h := (links_blockOf blk hL).2 j hj
  rw [fastTT, h.2]
  exact next_lt blk (by omega) j

theorem fastTT_size (blk : List UInt8) (hL : blk.length < 2 ^ 24) :
    (fastTT blk).size = blk.length := (links_blockOf blk hL).1

/-! ## The loop on the lifted blocks -/

/-- What fast mode writes: the first byte's fields, `cftab` and `tt`. -/
def FastW (L : Layout) (nb : Nat) : Nat → Nat → Prop := fun b k =>
  b = L.db ∧ (L.d + 24 ≤ k ∧ k < L.d + 32 ∨ L.d + 60 ≤ k ∧ k < L.d + 68 ∨
    L.d + 1092 ≤ k ∧ k < L.d + 2124) ∨ Bytes L.tb L.t (4 * nb) b k

/-- The regions of fast mode: the `DState`, `tt` apart from it, and the pointer to `tt`. -/
structure FastMem (L : Layout) (nb : Nat) (m : Mem) : Prop where
  dreg : Reg m L.db L.d 64144
  dalign : L.d % 8 = 0
  talign : L.t % 8 = 0
  treg : Reg m L.tb L.t (4 * nb)
  apart : Disj L.tb L.t (4 * nb) L.db L.d 64144
  ttp : At m L.db (L.d + 3152) (encodePtr (.mem L.tb L.t))

theorem FastMem.frame {L nb m m'} (h : FastMem L nb m) (F : Frame (FastW L nb) m m') :
    FastMem L nb m' := by
  have d := h.apart
  unfold Disj at d
  refine ⟨F.reg h.dreg, h.dalign, h.talign, F.reg h.treg, h.apart, F.at_ h.ttp fun k a b c => ?_⟩
  rw [encodePtr_length] at b
  rcases c with ⟨-, c⟩ | ⟨c1, c2, c3⟩
  · omega
  · omega

/-- A field of the `DState` outside what the pass writes keeps its bytes. -/
theorem FastMem.keep {L nb m m'} (h : FastMem L nb m) (F : Frame (Bytes L.tb L.t (4 * nb)) m m')
    {o bs} (ha : At m L.db o bs) (h1 : L.d ≤ o) (h2 : o + bs.length ≤ L.d + 64144) :
    At m' L.db o bs := by
  have d := h.apart
  unfold Disj at d
  refine F.at_ ha fun k a b ⟨c1, c2, c3⟩ => ?_
  omega

theorem run_links (E : Env) (L : Layout) (x : Locals) (m : Mem) (blk : List UInt8)
    (hL : blk.length < 2 ^ 24) (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 blk.length))
    (hm : FastMem L blk.length m)
    (T : Arr32 m L.tb L.t blk.length (fun j => ((blockOf blk).tt[j]!).toBitVec))
    (C : Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j))) :
    ∃ m', Goes E (2 * blk.length + 1) (l3986 L x (0 : BitVec 32)) m
        (l4014 L x (BitVec.ofNat 32 blk.length)) m' ∧ Frame (FastW L blk.length) m m' ∧
      Arr32 m' L.tb L.t blk.length (fun j => ((fastTT blk)[j]!).toBitVec) := by
  have size0 : (blockOf blk).tt.size = blk.length := by simp [blockOf]
  let s := fun k => linkPasses ((blockOf blk).tt, cumArr blk) k
  let P := fun (k : Nat) (m' : Mem) => Frame (FastW L blk.length) m m' ∧
    Arr32 m' L.tb L.t blk.length (fun j => ((s k).1[j]!).toBitVec) ∧
    Arr32 m' L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 ((s k).2[j]!))
  have P0 : P 0 m := by
    refine ⟨Frame.refl _ _, T, C.congr fun j hj => ?_⟩
    simp only [s, linkPasses]
    rw [cumArr_get_nat blk j (by omega)]
  have body : ∀ i m₁, i < blk.length → P i m₁ →
      ∃ m', Goes E 2 (l3986 L x (BitVec.ofNat 32 i)) m₁ (l3986 L x (BitVec.ofNat 32 (i + 1))) m' ∧
        P (i + 1) m' := by
    intro i m₁ hi ⟨F, A, B⟩
    have h₁ := hm.frame F
    have I : LinkInv blk i (s i) := linkPasses_inv blk i (by omega)
    have hta := h₁.talign
    have hda := h₁.dalign
    have huc : ((s i).1[i]! &&& 0xff).toNat = (blk.getD i 0).toNat := I.low i hi
    have hu256 := (blk.getD i 0).toNat_lt
    have hslot := I.slot_lt hi
    generalize hu : (blk.getD i 0).toNat = u at huc hu256 hslot
    generalize hc : (s i).2[u]! = c at hslot
    have ct : BitVec.slt (BitVec.ofNat 32 i) (BitVec.ofNat 32 blk.length) = true := by
      rw [Fn.BZ2_hbCreateDecodeTables.slt_ofNat32 _ _ (by omega) (by omega)]
      exact decide_eq_true hi
    have c1 : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 i)) x.nblock = Bits.ofBool true := by
      rw [hx, Bits.slt_ofBitVec, ct]
    have gtt : (gep L.dp [3152]).run m₁ = .ok (.mem L.db ((L.d + 3152 : Nat) : Int), m₁) :=
      gep_field h₁.dreg 3152 (by omega)
    have ltt : (loadPtr (.mem L.db ((L.d + 3152 : Nat) : Int)) 8).run m₁ =
        .ok (.mem L.tb (L.t : Int), m₁) := run_loadPtr' h₁.dreg rfl h₁.ttp (by omega)
    have ix := index_sext (m := m₁) i (by omega)
    have gi : (gep (.mem L.tb (L.t : Int)) [(i : Int) * 4]).run m₁ =
        .ok (.mem L.tb ((L.t + 4 * i : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁.treg (by omega) (by omega) (by omega)
    have li : (load 32 (.mem L.tb ((L.t + 4 * i : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec ((s i).1[i]!).toBitVec, m₁) :=
      run_load32 h₁.treg rfl (A i hi) (by omega)
    have euc : ((((s i).1[i]!).toBitVec &&& (255 : BitVec 32)).setWidth 8).setWidth 64 =
        BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq
      have e : (((s i).1[i]!).toBitVec &&& (255 : BitVec 32)).toNat = u := by
        rw [← huc]
        rfl
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, e]
      omega
    have iu : (((((Bits.ofBitVec ((s i).1[i]!).toBitVec) &&&
        (Bits.ofBitVec (255 : BitVec 32))).setWidth 8).setWidth 64).index).run m₁ =
        .ok ((u : Int), m₁) := by
      rw [Bits.and_ofBitVec, Bits.setWidth_ofBitVec, Bits.setWidth_ofBitVec, euc, Bits.run_index]
      congr 2
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega)]
      split <;> omega
    have sh : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 i))
        (Bits.ofBitVec (8 : BitVec 32))).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 i <<< 8), m₁) := by
      rw [run_shl (by decide)]
      rfl
    have gc : (gep L.dp [1096]).run m₁ = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m₁) :=
      gep_field h₁.dreg 1096 (by omega)
    have gcu : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(u : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 1096 + 4 * u : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁.dreg (by omega) (by omega) (by omega)
    have lcu : (load 32 (.mem L.db ((L.d + 1096 + 4 * u : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 c), m₁) := by
      have a := B u (by omega)
      simp only [hc] at a
      exact run_load32 h₁.dreg rfl a (by omega)
    have icx := index_sext (m := m₁) c (by omega)
    have gic : (gep (.mem L.tb (L.t : Int)) [(c : Int) * 4]).run m₁ =
        .ok (.mem L.tb ((L.t + 4 * c : Nat) : Int), m₁) :=
      gep_elem (w := 4) h₁.treg (by omega) (by omega) (by omega)
    have lic : (load 32 (.mem L.tb ((L.t + 4 * c : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec ((s i).1[c]!).toBitVec, m₁) :=
      run_load32 h₁.treg rfl (A c hslot) (by omega)
    let v := ((s i).1[c]!).toBitVec ||| (BitVec.ofNat 32 i <<< 8)
    let m2 := putBytes m₁ L.tb (L.t + 4 * c) (encode 32 v)
    have st : (store (Bits.ofBitVec v) (.mem L.tb ((L.t + 4 * c : Nat) : Int)) 4).run m₁ =
        .ok ((), m2) := run_store32 h₁.treg rfl (by omega) (by omega) (by omega)
    have F2 : Frame (Bytes L.tb L.t (4 * blk.length)) m₁ m2 :=
      (Frame.refl _ _).put fun k a b => by
        rw [enc32_length] at b
        exact ⟨rfl, by omega, by omega⟩
    have h2 : Reg m2 L.db L.d 64144 := h₁.dreg.put
    have gc2 : (gep L.dp [1096]).run m2 = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m2) :=
      gep_field h2 1096 (by omega)
    have gcu2 : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(u : Int) * 4]).run m2 =
        .ok (.mem L.db ((L.d + 1096 + 4 * u : Nat) : Int), m2) :=
      gep_elem (w := 4) h2 (by omega) (by omega) (by omega)
    have B2 : Arr32 m2 L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 ((s i).2[j]!)) :=
      fun j hj => h₁.keep F2 (B j hj) (by omega) (by rw [enc32_length]; omega)
    have lcu2 : (load 32 (.mem L.db ((L.d + 1096 + 4 * u : Nat) : Int)) 4).run m2 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 c), m2) := by
      have a := B2 u (by omega)
      simp only [hc] at a
      exact run_load32 h2 rfl a (by omega)
    have iu2 : (((((Bits.ofBitVec ((s i).1[i]!).toBitVec) &&&
        (Bits.ofBitVec (255 : BitVec 32))).setWidth 8).setWidth 64).index).run m2 =
        .ok ((u : Int), m2) := by
      rw [Bits.and_ofBitVec, Bits.setWidth_ofBitVec, Bits.setWidth_ofBitVec, euc, Bits.run_index]
      congr 2
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega)]
      split <;> omega
    let m3 := putBytes m2 L.db (L.d + 1096 + 4 * u) (encode 32 (BitVec.ofNat 32 (c + 1)))
    have st2 : (store (Bits.ofBitVec (BitVec.ofNat 32 (c + 1)))
        (.mem L.db ((L.d + 1096 + 4 * u : Nat) : Int)) 4).run m2 = .ok ((), m3) :=
      run_store32 h2 rfl (by omega) (by omega) (by omega)
    have next : (linkPasses ((blockOf blk).tt, cumArr blk) (i + 1)) =
        ((s i).1.modify c (· ||| (i.toUInt32 <<< 8)), (s i).2.modify u (· + 1)) := by
      change linkStep i (s i) = _
      simp only [linkStep, huc, hc]
    refine ⟨m3, Goes.head (m' := m₁) (l' := l3988 L x (BitVec.ofNat 32 i)) ?_ (Goes.step ?_),
      ?_, ?_, ?_⟩
    · rw [step_l3986]
      simp only [bb3986, run_bind, ok_bind, c1, Bits.run_branch, ↓reduceIte, run_pure, Bits.phi]
    · rw [step_l3988]
      simp only [bb3988, run_bind, gtt, ltt, ix, gi, li, sh, gc, iu, gcu, lcu, icx, gic, lic,
        Bits.or_ofBitVec, v, st, gc2, iu2, gcu2, lcu2, run_inc c (by omega), st2,
        run_inc i (by omega), ok_bind, run_pure, Bits.phi]
    · refine (F.trans (F2.mono fun _ _ h => Or.inr h)).put fun k a b => ?_
      rw [enc32_length] at b
      exact Or.inl ⟨rfl, by omega⟩
    · have hsize : (s i).1.size = blk.length := I.size
      have A2 : Arr32 m2 L.tb L.t blk.length
          (fun j => (((s i).1.modify c (· ||| (i.toUInt32 <<< 8)))[j]!).toBitVec) := by
        refine (A.put (i := c) h₁.treg (by omega) (by omega)).congr fun j hj => ?_
        have hj' : j < (s i).1.size := by omega
        rw [getElem!_pos ((s i).1.modify c (· ||| (i.toUInt32 <<< 8))) j (by simpa using hj'),
          Array.getElem_modify]
        by_cases e : j = c
        · subst e
          simp only [↓reduceIte, v, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft]
          rw [getElem!_pos (s i).1 j hj']
          have e8 : (8 : UInt32).toBitVec % 32 = 8#32 := by decide
          have ei : i.toUInt32.toBitVec = BitVec.ofNat 32 i := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.toUInt32]
          rw [e8, ei]
          rfl
        · simp only [e, ↓reduceIte, Ne.symm e]
          rw [getElem!_pos (s i).1 j hj']
      have d := h₁.apart
      unfold Disj at d
      intro j hj
      have a := A2 j hj
      rw [← show (s (i + 1)).1 = (s i).1.modify c (· ||| (i.toUInt32 <<< 8)) from
        congrArg Prod.fst next] at a
      refine a.put ?_
      simp only [Disj, enc32_length]
      omega
    · have d := h₁.apart
      have B3 := B2.put (i := u) (v := BitVec.ofNat 32 (c + 1)) h2 (by omega) (by omega)
      refine B3.congr fun j hj => ?_
      rw [show (s (i + 1)).2 = (s i).2.modify u (· + 1) from congrArg Prod.snd next]
      have hj' : j < (s i).2.size := by rw [I.csize]; exact hj
      rw [getElem!_pos ((s i).2.modify u (· + 1)) j (by simpa using hj'), Array.getElem_modify]
      by_cases e : j = u
      · subst e
        simp only [↓reduceIte]
        rw [← hc, getElem!_pos (s i).2 j hj']
      · simp only [e, ↓reduceIte, Ne.symm e]
        rw [getElem!_pos (s i).2 j hj']
  obtain ⟨m', g, F, A, -⟩ := Goes.loop (fun i => l3986 L x (BitVec.ofNat 32 i)) P body m P0
  refine ⟨m', g.trans (Goes.step ?_), F, A.congr fun j hj => ?_⟩
  · rw [step_l3986]
    have c1 : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 blk.length)) x.nblock =
        Bits.ofBool false := by
      rw [hx, bits_slt _ _ (by omega) (by omega)]
      exact congrArg _ (decide_eq_false (by omega))
    simp only [bb3986, run_bind, ok_bind, c1, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure, Bits.phi]
  · have e : (s blk.length).1 = fastTT blk := by
      rw [fastTT, links_eq_linkPasses, size0]
    rw [e]

/-! ## `tPos` and the first byte -/

/-- The fields the first byte writes: `rNToGo`, `rTPos`, `tPos`, `k0` and `nblock_used`. -/
def FirstW (L : Layout) : Nat → Nat → Prop := fun b k =>
  b = L.db ∧ (L.d + 24 ≤ k ∧ k < L.d + 32 ∨ L.d + 60 ≤ k ∧ k < L.d + 68 ∨
    L.d + 1092 ≤ k ∧ k < L.d + 1096)

theorem FirstW_DSw (L : Layout) : ∀ b k, FirstW L b k → DSw L b k := by
  intro b k ⟨h, c⟩
  exact ⟨h, by omega⟩

/-- A step of a frame inside `FirstW`. -/
theorem first_put {L : Layout} {m₀ m : Mem} {o : Nat} {bs : List Byte}
    (h : Frame (FirstW L) m₀ m)
    (hr : ∀ k, o ≤ k → k < o + bs.length → L.d + 24 ≤ k ∧ k < L.d + 32 ∨
      L.d + 60 ≤ k ∧ k < L.d + 68 ∨ L.d + 1092 ≤ k ∧ k < L.d + 1096) :
    Frame (FirstW L) m₀ (putBytes m L.db o bs) :=
  h.put fun k a b => ⟨rfl, hr k a b⟩

/-- What the `DState` holds of the walk after its first step (`decompress.c:553-561`,
`decompress.c:572-580`). -/
structure FirstByte (L : Layout) (w : Walk) (k0 : UInt8) (rnd : Bool) (m : Mem) : Prop where
  tpos : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 w.tPos))
  k0 : At m L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k0.toNat))
  used : At m L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 w.used))
  rn : rnd = true → At m L.db (L.d + 24) (encode 32 (BitVec.ofNat 32 w.rand.rNToGo))
  rt : rnd = true → At m L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 w.rand.rTPos))

/-- The first entry of `BZ2_rNums` (`randtable.c:27`), which `BZ_RAND_UPD_MASK` reads at the
first byte of a randomised block: its global is readable and outside the writable bytes. -/
structure RandHead (E : Env) (W : Nat → Nat → Prop) (m : Mem) : Prop where
  table : ∃ b o obj, E.glob "BZ2_rNums" = .mem b (o : Nat) ∧ o % 4 = 0 ∧ m[b]? = some obj ∧
    obj.live = true ∧ At m b o (encode 32 (619 : BitVec 32)) ∧ ∀ k, o ≤ k → k < o + 4 → ¬ W b k

theorem RandHead.frame {E W W' m m'} (h : RandHead E W m) (F : Frame W' m m')
    (hw : ∀ b k, W' b k → W b k) : RandHead E W m' := by
  obtain ⟨b, o, obj, hg, ha, hb, hl, hat, hd⟩ := h.table
  obtain ⟨obj', hb', hl', _⟩ := F.obj b obj hb
  refine ⟨b, o, obj', hg, ha, hb', hl'.trans hl, F.at_ hat fun k a c d => ?_, hd⟩
  rw [enc32_length] at c
  exact hd k a c (hw b k d)

/-- `(UChar)(tPos & 0xff)`, widened to `k0`. -/
theorem low_byte_bits (e : UInt32) :
    ((e.toBitVec &&& (255 : BitVec 32)).setWidth 8).setWidth 32 =
      BitVec.ofNat 32 ((e &&& 0xff).toUInt8).toNat := by
  have h : (e &&& 0xff).toNat < 256 := by
    rw [UInt32.toNat_and, show (0xff : UInt32).toNat = 2 ^ 8 - 1 from by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e1 : (e.toBitVec &&& (255 : BitVec 32)).toNat = (e &&& 0xff).toNat := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toUInt8, e1]

theorem link_bits (e : UInt32) : e.toBitVec >>> 8 = BitVec.ofNat 32 ((e >>> 8).toNat) := by
  have h : (e >>> 8).toBitVec = e.toBitVec >>> 8 := by
    rw [UInt32.toBitVec_shiftRight, show (8 : UInt32).toBitVec % 32 = 8#32 from by decide]
    rfl
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  have := e.toNat_lt
  simp [Nat.shiftRight_eq_div_pow]
  omega

/-- The walk's first step on a plain block. -/
theorem next_plain (tt : Array UInt32) (t : Nat) :
    Walk.next tt false { tPos := t, used := 0, rand := Rand.init } =
      ((tt[t]! &&& 0xff).toUInt8,
        { tPos := (tt[t]! >>> 8).toNat, used := 1, rand := Rand.init }) := rfl

/-- On a randomised one: the mask is loaded with `BZ2_rNums[0]`, and the byte is not flipped. -/
theorem next_rand (tt : Array UInt32) (t : Nat) :
    Walk.next tt true { tPos := t, used := 0, rand := Rand.init } =
      ((tt[t]! &&& 0xff).toUInt8,
        { tPos := (tt[t]! >>> 8).toNat, used := 1, rand := { rNToGo := 618, rTPos := 1 } }) := rfl

/-- The fields and the table that fast mode's last blocks read. -/
structure FirstIn (L : Layout) (nb p bs : Nat) (tt : Array UInt32) (m : Mem) : Prop where
  mem : FastMem L nb m
  table : Arr32 m L.tb L.t nb (fun j => (tt[j]!).toBitVec)
  links : ∀ j < nb, (tt[j]! >>> 8).toNat < nb
  origPtr : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p))
  bs : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 bs))

theorem first_sub_fast (L : Layout) (nb : Nat) : ∀ b k, FirstW L b k → FastW L nb b k := by
  intro b k ⟨h, c⟩
  exact Or.inl ⟨h, by omega⟩

theorem FirstIn.frame {L nb p bs tt m m'} (h : FirstIn L nb p bs tt m)
    (F : Frame (FirstW L) m m') : FirstIn L nb p bs tt m' := by
  have d := h.mem.apart
  unfold Disj at d
  refine ⟨h.mem.frame (F.mono (first_sub_fast L nb)), h.table.frame F ?_,
    h.links, F.at_ h.origPtr ?_, F.at_ h.bs ?_⟩
  · intro k a b ⟨c1, c2⟩
    omega
  · intro k a b ⟨_, c⟩
    rw [enc32_length] at b
    omega
  · intro k a b ⟨_, c⟩
    rw [enc32_length] at b
    omega

/-- **The first byte of a plain block** (`decompress.c:578-580`, with `decompress.c:572`), from
`bb4090`, where `tPos` holds `t < nblock`. -/
theorem run_fast_plain (E : Env) (L : Layout) (x : Locals) (m : Mem) (nb p bs t : Nat)
    (tt : Array UInt32) (h : FirstIn L nb p bs tt m) (ht : t < nb) (hnb : nb ≤ 100000 * bs)
    (hbs : bs ≤ 9) (htp : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t)))
    (hu : At m L.db (L.d + 1092) (encode 32 (0 : BitVec 32))) (i : Bits 32) :
    ∃ m', Goes E 2 (l4090 L x i) m (exitBlock L { x with i := i } 0) m' ∧ Frame (FirstW L) m m' ∧
      FirstByte L { tPos := (tt[t]! >>> 8).toNat, used := 1, rand := Rand.init }
        ((tt[t]! &&& 0xff).toUInt8) false m' := by
  have hD := h.mem.dreg
  have hd := h.mem.dalign
  have hta := h.mem.talign
  have g60 : (gep L.dp [60]).run m = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m) :=
    gep_field hD 60 (by omega)
  have l60 : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 t), m) := run_load32 hD rfl htp (by omega)
  have g40 : (gep L.dp [40]).run m = .ok (.mem L.db ((L.d + 40 : Nat) : Int), m) :=
    gep_field hD 40 (by omega)
  have l40 : (load 32 (.mem L.db ((L.d + 40 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 bs), m) := run_load32 hD rfl h.bs (by omega)
  have mu : (mul false false (Bits.ofBitVec (100000 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 bs))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)), m) := by
    rw [run_mul (by simp) (by simp), show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl,
      ← BitVec.ofNat_mul]
  have cu : Bits.ule (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)))
      (Bits.ofBitVec (BitVec.ofNat 32 t)) = Bits.ofBool false := by
    rw [Bits.ule_ofBitVec]
    congr 1
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have first : Goes E 1 (l4090 L x i) m (l4098 L x i) m := by
    refine Goes.step ?_
    rw [step_l4090]
    simp only [bb4090, run_bind, g60, l60, g40, l40, mu, ok_bind, cu, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  let e := tt[t]!
  let t2 := (e >>> 8).toNat
  let k := (e &&& 0xff).toUInt8
  let m1 := putBytes m L.db (L.d + 60) (encode 32 e.toBitVec)
  let m2 := putBytes m1 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k.toNat))
  let m3 := putBytes m2 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t2))
  let m4 := putBytes m3 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1))
  have h1 : Reg m1 L.db L.d 64144 := hD.put
  have h2 : Reg m2 L.db L.d 64144 := h1.put
  have h3 : Reg m3 L.db L.d 64144 := h2.put
  have F1 : Frame (FirstW L) m m1 := first_put (Frame.refl _ _) fun k a b => by
    rw [enc32_length] at b
    omega
  have F2 : Frame (FirstW L) m m2 := first_put F1 fun k a b => by
    rw [enc32_length] at b
    omega
  have F3 : Frame (FirstW L) m m3 := first_put F2 fun k a b => by
    rw [enc32_length] at b
    omega
  have F4 : Frame (FirstW L) m m4 := first_put F3 fun k a b => by
    rw [enc32_length] at b
    omega
  have gtt : (gep L.dp [3152]).run m = .ok (.mem L.db ((L.d + 3152 : Nat) : Int), m) :=
    gep_field hD 3152 (by omega)
  have ltt : (loadPtr (.mem L.db ((L.d + 3152 : Nat) : Int)) 8).run m =
      .ok (.mem L.tb (L.t : Int), m) := run_loadPtr' hD rfl h.mem.ttp (by omega)
  have ix := index_zext (m := m) t (by omega)
  rw [Bits.setWidth_ofBitVec] at ix
  have gi : (gep (.mem L.tb (L.t : Int)) [(t : Int) * 4]).run m =
      .ok (.mem L.tb ((L.t + 4 * t : Nat) : Int), m) :=
    gep_elem (w := 4) h.mem.treg (by omega) (by omega) (by omega)
  have li : (load 32 (.mem L.tb ((L.t + 4 * t : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec e.toBitVec, m) := run_load32 h.mem.treg rfl (h.table t ht) (by omega)
  have s1 : (store (Bits.ofBitVec e.toBitVec) (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m =
      .ok ((), m1) := run_store32 hD rfl (by omega) (by omega) (by omega)
  have g60a : (gep L.dp [60]).run m1 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m1) :=
    gep_field h1 60 (by omega)
  have l60a : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m1 =
      .ok (Bits.ofBitVec e.toBitVec, m1) :=
    run_load32 h1 rfl (at_put (hD.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])) (by omega)
  have g64 : (gep L.dp [64]).run m1 = .ok (.mem L.db ((L.d + 64 : Nat) : Int), m1) :=
    gep_field h1 64 (by omega)
  have s2 : (store (Bits.ofBitVec (BitVec.ofNat 32 k.toNat))
      (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m1 = .ok ((), m2) :=
    run_store32 h1 rfl (by omega) (by omega) (by omega)
  have g60b : (gep L.dp [60]).run m2 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m2) :=
    gep_field h2 60 (by omega)
  have l60b : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m2 =
      .ok (Bits.ofBitVec e.toBitVec, m2) := by
    refine run_load32 h2 rfl ((at_put (hD.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_) (by omega)
    simp only [Disj, enc32_length]
    omega
  have sh : (lshr (Bits.ofBitVec e.toBitVec) (Bits.ofBitVec (8 : BitVec 32))).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 t2), m2) := by
    rw [run_lshr (by decide), show (8 : BitVec 32).toNat = 8 from rfl, link_bits]
  have s3 : (store (Bits.ofBitVec (BitVec.ofNat 32 t2))
      (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m2 = .ok ((), m3) :=
    run_store32 h2 rfl (by omega) (by omega) (by omega)
  have g92 : (gep L.dp [1092]).run m3 = .ok (.mem L.db ((L.d + 1092 : Nat) : Int), m3) :=
    gep_field h3 1092 (by omega)
  have u3 : At m3 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 0)) := by
    refine ((hu.put ?_).put ?_).put ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have l92 : (load 32 (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run m3 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m3) := run_load32 h3 rfl u3 (by omega)
  have s4 : (store (Bits.ofBitVec (BitVec.ofNat 32 (0 + 1)))
      (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run m3 = .ok ((), m4) :=
    run_store32 h3 rfl (by omega) (by omega) (by omega)
  refine ⟨m4, (first.trans (Goes.step ?_)).mono (by omega), F4, ?_, ?_, ?_, by simp, by simp⟩
  · rw [step_l4098]
    simp only [bb4098, run_bind, gtt, ltt, g60, l60, ix, gi, li, s1, g60a, l60a,
      Bits.and_ofBitVec, Bits.setWidth_ofBitVec, low_byte_bits, g64, s2, g60b, l60b, sh, s3, g92,
      l92, run_inc 0 (by omega), s4, k, ok_bind, run_pure, Bits.phi]
    rfl
  · refine (at_put (h2.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_
    simp only [Disj, enc32_length]
    omega
  · refine ((at_put (h1.sub (o' := L.d + 64) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_).put ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · exact at_put (h3.sub (o' := L.d + 1092) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])

set_option maxHeartbeats 1000000 in
/-- **The first byte of a randomised block** (`decompress.c:574-576`), from `bb4028`. -/
theorem run_fast_rand (E : Env) (L : Layout) (x : Locals) (m : Mem) (W : Nat → Nat → Prop)
    (hW : ∀ b k, DSw L b k → W b k) (nb p bs t : Nat) (tt : Array UInt32)
    (h : FirstIn L nb p bs tt m) (ht : t < nb) (hnb : nb ≤ 100000 * bs) (hbs : bs ≤ 9)
    (htp : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t)))
    (hu : At m L.db (L.d + 1092) (encode 32 (0 : BitVec 32))) (hr : RandHead E W m)
    (i : Bits 32) :
    ∃ m', Goes E 4 (l4028 L x i) m (exitBlock L { x with i := i } 0) m' ∧ Frame (FirstW L) m m' ∧
      FirstByte L
        { tPos := (tt[t]! >>> 8).toNat, used := 1, rand := { rNToGo := 618, rTPos := 1 } }
        ((tt[t]! &&& 0xff).toUInt8) true m' := by
  have hD := h.mem.dreg
  have hd := h.mem.dalign
  have hta := h.mem.talign
  let e := tt[t]!
  let t2 := (e >>> 8).toNat
  let k := (e &&& 0xff).toUInt8
  obtain ⟨m1, e1⟩ : ∃ a, a = putBytes m L.db (L.d + 24) (encode 32 (0 : BitVec 32)) := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ a, a = putBytes m1 L.db (L.d + 28) (encode 32 (0 : BitVec 32)) := ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ a, a = putBytes m2 L.db (L.d + 60) (encode 32 e.toBitVec) := ⟨_, rfl⟩
  obtain ⟨m4, e4⟩ : ∃ a, a = putBytes m3 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k.toNat)) := ⟨_, rfl⟩
  obtain ⟨m5, e5⟩ : ∃ a, a = putBytes m4 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t2)) := ⟨_, rfl⟩
  obtain ⟨m6, e6⟩ : ∃ a, a = putBytes m5 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1)) := ⟨_, rfl⟩
  obtain ⟨m7, e7⟩ : ∃ a, a = putBytes m6 L.db (L.d + 24) (encode 32 (619 : BitVec 32)) := ⟨_, rfl⟩
  obtain ⟨m8, e8⟩ : ∃ a, a = putBytes m7 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 1)) := ⟨_, rfl⟩
  obtain ⟨m9, e9⟩ : ∃ a, a = putBytes m8 L.db (L.d + 24) (encode 32 (BitVec.ofNat 32 618)) := ⟨_, rfl⟩
  obtain ⟨m10, e10⟩ : ∃ a, a = putBytes m9 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k.toNat)) := ⟨_, rfl⟩
  have h1 : Reg m1 L.db L.d 64144 := e1 ▸ hD.put
  have h2 : Reg m2 L.db L.d 64144 := e2 ▸ h1.put
  have h3 : Reg m3 L.db L.d 64144 := e3 ▸ h2.put
  have h4 : Reg m4 L.db L.d 64144 := e4 ▸ h3.put
  have h5 : Reg m5 L.db L.d 64144 := e5 ▸ h4.put
  have h6 : Reg m6 L.db L.d 64144 := e6 ▸ h5.put
  have h7 : Reg m7 L.db L.d 64144 := e7 ▸ h6.put
  have h8 : Reg m8 L.db L.d 64144 := e8 ▸ h7.put
  have h9 : Reg m9 L.db L.d 64144 := e9 ▸ h8.put
  have F1 : Frame (FirstW L) m m1 := e1 ▸ first_put (Frame.refl _ _) fun k a b => by
    rw [enc32_length] at b; omega
  have F2 : Frame (FirstW L) m m2 := e2 ▸ first_put F1 fun k a b => by
    rw [enc32_length] at b; omega
  have F3 : Frame (FirstW L) m m3 := e3 ▸ first_put F2 fun k a b => by
    rw [enc32_length] at b; omega
  have F4 : Frame (FirstW L) m m4 := e4 ▸ first_put F3 fun k a b => by
    rw [enc32_length] at b; omega
  have F5 : Frame (FirstW L) m m5 := e5 ▸ first_put F4 fun k a b => by
    rw [enc32_length] at b; omega
  have F6 : Frame (FirstW L) m m6 := e6 ▸ first_put F5 fun k a b => by
    rw [enc32_length] at b; omega
  have F7 : Frame (FirstW L) m m7 := e7 ▸ first_put F6 fun k a b => by
    rw [enc32_length] at b; omega
  have F8 : Frame (FirstW L) m m8 := e8 ▸ first_put F7 fun k a b => by
    rw [enc32_length] at b; omega
  have F9 : Frame (FirstW L) m m9 := e9 ▸ first_put F8 fun k a b => by
    rw [enc32_length] at b; omega
  have F10 : Frame (FirstW L) m m10 := e10 ▸ first_put F9 fun k a b => by
    rw [enc32_length] at b; omega
  -- the two zeroes
  have g24 : (gep L.dp [24]).run m = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m) :=
    gep_field hD 24 (by omega)
  have s24 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m =
      .ok ((), m1) := by
    rw [e1]; exact run_store32 hD rfl (by omega) (by omega) (by omega)
  have g28 : (gep L.dp [28]).run m1 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m1) :=
    gep_field h1 28 (by omega)
  have s28 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m1 =
      .ok ((), m2) := by
    rw [e2]; exact run_store32 h1 rfl (by omega) (by omega) (by omega)
  have htp2 : At m2 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t)) := by
    refine (htp.put_eq e1 ?_).put_eq e2 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have hbs2 : At m2 L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 bs)) := by
    refine (h.bs.put_eq e1 ?_).put_eq e2 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have g60 : (gep L.dp [60]).run m2 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m2) :=
    gep_field h2 60 (by omega)
  have l60 : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 t), m2) := run_load32 h2 rfl htp2 (by omega)
  have g40 : (gep L.dp [40]).run m2 = .ok (.mem L.db ((L.d + 40 : Nat) : Int), m2) :=
    gep_field h2 40 (by omega)
  have l40 : (load 32 (.mem L.db ((L.d + 40 : Nat) : Int)) 8).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 bs), m2) := run_load32 h2 rfl hbs2 (by omega)
  have mu : (mul false false (Bits.ofBitVec (100000 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 bs))).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)), m2) := by
    rw [run_mul (by simp) (by simp), show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl,
      ← BitVec.ofNat_mul]
  have cu : Bits.ule (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)))
      (Bits.ofBitVec (BitVec.ofNat 32 t)) = Bits.ofBool false := by
    rw [Bits.ule_ofBitVec]
    congr 1
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have first : Goes E 1 (l4028 L x i) m (l4038 L x i) m2 := by
    refine Goes.step ?_
    rw [step_l4028]
    simp only [bb4028, run_bind, g24, s24, g28, s28, g60, l60, g40, l40, mu, ok_bind, cu,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  -- `BZ_GET_FAST`
  have h2in : FirstIn L nb p bs tt m2 := h.frame F2
  have gtt : (gep L.dp [3152]).run m2 = .ok (.mem L.db ((L.d + 3152 : Nat) : Int), m2) :=
    gep_field h2 3152 (by omega)
  have ltt : (loadPtr (.mem L.db ((L.d + 3152 : Nat) : Int)) 8).run m2 =
      .ok (.mem L.tb (L.t : Int), m2) := run_loadPtr' h2 rfl h2in.mem.ttp (by omega)
  have ix := index_zext (m := m2) t (by omega)
  rw [Bits.setWidth_ofBitVec] at ix
  have gi : (gep (.mem L.tb (L.t : Int)) [(t : Int) * 4]).run m2 =
      .ok (.mem L.tb ((L.t + 4 * t : Nat) : Int), m2) :=
    gep_elem (w := 4) h2in.mem.treg (by omega) (by omega) (by omega)
  have li : (load 32 (.mem L.tb ((L.t + 4 * t : Nat) : Int)) 4).run m2 =
      .ok (Bits.ofBitVec e.toBitVec, m2) := run_load32 h2in.mem.treg rfl (h2in.table t ht) (by omega)
  have s1 : (store (Bits.ofBitVec e.toBitVec) (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m2 =
      .ok ((), m3) := by
    rw [e3]; exact run_store32 h2 rfl (by omega) (by omega) (by omega)
  have g60a : (gep L.dp [60]).run m3 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m3) :=
    gep_field h3 60 (by omega)
  have l60a : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m3 =
      .ok (Bits.ofBitVec e.toBitVec, m3) :=
    run_load32 h3 rfl (at_put_eq e3 (h2.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])) (by omega)
  have g64 : (gep L.dp [64]).run m3 = .ok (.mem L.db ((L.d + 64 : Nat) : Int), m3) :=
    gep_field h3 64 (by omega)
  have s2 : (store (Bits.ofBitVec (BitVec.ofNat 32 k.toNat))
      (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m3 = .ok ((), m4) := by
    rw [e4]; exact run_store32 h3 rfl (by omega) (by omega) (by omega)
  have g60b : (gep L.dp [60]).run m4 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m4) :=
    gep_field h4 60 (by omega)
  have l60b : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m4 =
      .ok (Bits.ofBitVec e.toBitVec, m4) := by
    refine run_load32 h4 rfl ((at_put_eq e3 (h2.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e4 ?_) (by omega)
    simp only [Disj, enc32_length]
    omega
  have sh : (lshr (Bits.ofBitVec e.toBitVec) (Bits.ofBitVec (8 : BitVec 32))).run m4 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 t2), m4) := by
    rw [run_lshr (by decide), show (8 : BitVec 32).toNat = 8 from rfl, link_bits]
  have s3 : (store (Bits.ofBitVec (BitVec.ofNat 32 t2))
      (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m4 = .ok ((), m5) := by
    rw [e5]; exact run_store32 h4 rfl (by omega) (by omega) (by omega)
  have g92 : (gep L.dp [1092]).run m5 = .ok (.mem L.db ((L.d + 1092 : Nat) : Int), m5) :=
    gep_field h5 1092 (by omega)
  have u5 : At m5 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 0)) := by
    refine ((((hu.put_eq e1 ?_).put_eq e2 ?_).put_eq e3 ?_).put_eq e4 ?_).put_eq e5 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have l92 : (load 32 (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run m5 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m5) := run_load32 h5 rfl u5 (by omega)
  have s4 : (store (Bits.ofBitVec (BitVec.ofNat 32 (0 + 1)))
      (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run m5 = .ok ((), m6) := by
    rw [e6]; exact run_store32 h5 rfl (by omega) (by omega) (by omega)
  have g24a : (gep L.dp [24]).run m6 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m6) :=
    gep_field h6 24 (by omega)
  have a24 : At m6 L.db (L.d + 24) (encode 32 (0 : BitVec 32)) := by
    refine (((((at_put_eq e1 (hD.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e2 ?_).put_eq e3 ?_).put_eq e4 ?_).put_eq e5 ?_).put_eq e6 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have l24a : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m6 =
      .ok (Bits.ofBitVec (0 : BitVec 32), m6) := run_load32 h6 rfl a24 (by omega)
  have cz : Bits.eq (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)) =
      Bits.ofBool true := by
    rw [Bits.eq_ofBitVec]; rfl
  have second : Goes E 1 (l4038 L x i) m2 (l4062 L x i) m6 := by
    refine Goes.step ?_
    rw [step_l4038]
    simp only [bb4038, run_bind, gtt, ltt, g60, l60, ix, gi, li, s1, g60a, l60a,
      Bits.and_ofBitVec, Bits.setWidth_ofBitVec, low_byte_bits, g64, s2, g60b, l60b, sh, s3, g92,
      l92, run_inc 0 (by omega), s4, g24a, l24a, k, cz, Bits.run_branch, ok_bind, ↓reduceIte,
      run_pure, Bits.phi]
  -- `BZ_RAND_UPD_MASK`: the mask is reloaded from `BZ2_rNums[0]`
  have hr6 : RandHead E W m6 := hr.frame F6 fun b k c => hW b k (FirstW_DSw L b k c)
  obtain ⟨rb, ro, obj, hg, hra, hrb, hrl, hrat, hrd⟩ := hr6.table
  have a28 : At m6 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 0)) := by
    refine ((((at_put_eq e2 (h1.sub (o' := L.d + 28) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e3 ?_).put_eq e4 ?_).put_eq e5 ?_).put_eq e6 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have g28a : (gep L.dp [28]).run m6 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m6) :=
    gep_field h6 28 (by omega)
  have l28a : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m6 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m6) := run_load32 h6 rfl a28 (by omega)
  have ix0 := index_sext (m := m6) 0 (by omega)
  have hsz : ro + 4 ≤ obj.bytes.size := by
    obtain ⟨obj', hb', hs, _⟩ := hrat.bytes
    rw [hrb, Option.some.injEq] at hb'
    subst hb'
    rwa [enc32_length] at hs
  have gr : (gep (E.glob "BZ2_rNums") [((0 : Nat) : Int) * 4]).run m6 =
      .ok (.mem rb (ro : Int), m6) := by
    rw [hg]
    have := run_gep (o := (ro : Int)) (ds := [((0 : Nat) : Int) * 4]) hrb hrl (by
      simp only [inbounds, Nat.cast_zero, zero_mul, add_zero, Bool.and_eq_true, decide_eq_true_eq,
        and_true]
      omega)
    simpa using this
  have lr : (load 32 (.mem rb (ro : Int)) 4).run m6 =
      .ok (Bits.ofBitVec (619 : BitVec 32), m6) := by
    obtain ⟨obj', hb', hs, hrd'⟩ := hrat.bytes
    rw [hrb, Option.some.injEq] at hb'
    subst hb'
    rw [enc32_length] at hs hrd'
    refine run_load hrb hrl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hrd']
    exact Fn.BZ2_hbCreateDecodeTables.decode_encode32 _
  have s7 : (store (Bits.ofBitVec (619 : BitVec 32)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run
      m6 = .ok ((), m7) := by
    rw [e7]; exact run_store32 h6 rfl (by omega) (by omega) (by omega)
  have g28b : (gep L.dp [28]).run m7 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m7) :=
    gep_field h7 28 (by omega)
  have l28b : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m7 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m7) := by
    refine run_load32 h7 rfl (a28.put_eq e7 ?_) (by omega)
    simp only [Disj, enc32_length]
    omega
  have s8 : (store (Bits.ofBitVec (BitVec.ofNat 32 (0 + 1)))
      (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m7 = .ok ((), m8) := by
    rw [e8]; exact run_store32 h7 rfl (by omega) (by omega) (by omega)
  have g28c : (gep L.dp [28]).run m8 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m8) :=
    gep_field h8 28 (by omega)
  have l28c : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m8 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 1), m8) :=
    run_load32 h8 rfl (at_put_eq e8 (h7.sub (o' := L.d + 28) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])) (by omega)
  have cw : Bits.eq (Bits.ofBitVec (BitVec.ofNat 32 1)) (Bits.ofBitVec (512 : BitVec 32)) =
      Bits.ofBool false := by
    rw [Bits.eq_ofBitVec]; rfl
  have third : Goes E 1 (l4062 L x i) m6 (l4078 L x i) m8 := by
    refine Goes.step ?_
    rw [step_l4062]
    simp only [bb4062, run_bind, g28a, l28a, ix0, gr, lr, g24a, s7, g28b, l28b,
      run_inc 0 (by omega), s8, g28c, l28c, cw, Bits.run_branch, ok_bind, Bool.false_eq_true,
      ↓reduceIte, run_pure, Bits.phi]
  -- the countdown and `BZ_RAND_MASK`
  have g24b : (gep L.dp [24]).run m8 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m8) :=
    gep_field h8 24 (by omega)
  have l24b : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m8 =
      .ok (Bits.ofBitVec (619 : BitVec 32), m8) := by
    refine run_load32 h8 rfl ((at_put_eq e7 (h6.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e8 ?_) (by omega)
    simp only [Disj, enc32_length]
    omega
  have dec : (add true false (Bits.ofBitVec (619 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m8 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 618), m8) := by
    rw [run_add (by decide) (by simp)]
    rfl
  have s9 : (store (Bits.ofBitVec (BitVec.ofNat 32 618)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run
      m8 = .ok ((), m9) := by
    rw [e9]; exact run_store32 h8 rfl (by omega) (by omega) (by omega)
  have g24c : (gep L.dp [24]).run m9 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m9) :=
    gep_field h9 24 (by omega)
  have l24c : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m9 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 618), m9) :=
    run_load32 h9 rfl (at_put_eq e9 (h8.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])) (by omega)
  have c1 : Bits.eq (Bits.ofBitVec (BitVec.ofNat 32 618)) (Bits.ofBitVec (1 : BitVec 32)) =
      Bits.ofBool false := by
    rw [Bits.eq_ofBitVec]; rfl
  have sel : (Bits.select (Bits.ofBool false) (Bits.ofBitVec (1 : BitVec 32))
      (Bits.ofBitVec (0 : BitVec 32))).run m9 = .ok (Bits.ofBitVec (0 : BitVec 32), m9) := by
    exact Bits.run_select false _ _ m9
  have g64a : (gep L.dp [64]).run m9 = .ok (.mem L.db ((L.d + 64 : Nat) : Int), m9) :=
    gep_field h9 64 (by omega)
  have k9 : At m9 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k.toNat)) := by
    refine (((((at_put_eq e4 (h3.sub (o' := L.d + 64) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e5 ?_).put_eq e6 ?_).put_eq e7 ?_).put_eq e8 ?_).put_eq e9 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have l64 : (load 32 (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m9 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 k.toNat), m9) := run_load32 h9 rfl k9 (by omega)
  have s10 : (store (Bits.ofBitVec (BitVec.ofNat 32 k.toNat ^^^ (0 : BitVec 32)))
      (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m9 = .ok ((), m10) := by
    rw [show BitVec.ofNat 32 k.toNat ^^^ (0 : BitVec 32) = BitVec.ofNat 32 k.toNat from
      BitVec.xor_zero, e10]
    exact run_store32 h9 rfl (by omega) (by omega) (by omega)
  have fourth : Goes E 1 (l4078 L x i) m8 (exitBlock L { x with i := i } 0) m10 := by
    refine Goes.step ?_
    rw [step_l4078]
    simp only [bb4078, run_bind, g24b, l24b, dec, g24a, g24c, s9, l24c, c1, sel, g64a, l64,
      Bits.xor_ofBitVec, s10, ok_bind, run_pure, Bits.phi]
    rfl
  refine ⟨m10, (first.trans (second.trans (third.trans fourth))).mono (by omega), F10,
    ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩
  · refine ((((at_put_eq e5 (h4.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e6 ?_).put_eq e7 ?_).put_eq e8 ?_).put_eq e9 ?_ |>.put_eq e10 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · exact at_put_eq e10 (h9.sub (o' := L.d + 64) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  · refine ((((at_put_eq e6 (h5.sub (o' := L.d + 1092) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e7 ?_).put_eq e8 ?_).put_eq e9 ?_).put_eq e10 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · refine (at_put_eq e9 (h8.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e10 ?_
    simp only [Disj, enc32_length]
    omega
  · refine (at_put_eq e8 (h7.sub (o' := L.d + 28) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e9 ?_ |>.put_eq e10 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega

/-! ## Fast mode, whole -/

/-- **Fast mode** (`decompress.c:563-582`), from `bb3986` to the common exit: `tt` holds
`fastTT`, and the `DState` the walk after its first step, which is `fastState`'s. -/
theorem run_fast (E : Env) (L : Layout) (x : Locals) (m : Mem) (W : Nat → Nat → Prop)
    (hW : ∀ b k, DSw L b k → W b k) (blk : List UInt8)
    (hWt : ∀ b k, Bytes L.tb L.t (4 * blk.length) b k → W b k) (p bs : Nat) (rnd : Bool) (hL : blk.length < 2 ^ 24) (hp : p < blk.length)
    (hbs : bs ≤ 9) (hnb : blk.length ≤ 100000 * bs)
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 blk.length))
    (hm : FastMem L blk.length m)
    (T : Arr32 m L.tb L.t blk.length (fun j => ((blockOf blk).tt[j]!).toBitVec))
    (C : Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j)))
    (ho : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p)))
    (hb : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 bs)))
    (hrn : At m L.db (L.d + 20) [boolByte rnd])
    (hr : rnd = true → RandHead E W m) :
    ∃ m', Goes E (2 * blk.length + 8) (l3986 L x (0 : BitVec 32)) m
        (exitBlock L { x with i := Bits.ofBitVec (BitVec.ofNat 32 blk.length) } 0) m' ∧
      Frame (FastW L blk.length) m m' ∧
      Arr32 m' L.tb L.t blk.length (fun j => ((fastTT blk)[j]!).toBitVec) ∧
      FirstByte L
        (Walk.next (fastTT blk) rnd
          { tPos := ((fastTT blk)[p]! >>> 8).toNat, used := 0, rand := Rand.init }).2
        (Walk.next (fastTT blk) rnd
          { tPos := ((fastTT blk)[p]! >>> 8).toNat, used := 0, rand := Rand.init }).1 rnd m' := by
  obtain ⟨m1, g1, F1, A1⟩ := run_links E L x m blk hL hx hm T C
  have hm1 := hm.frame F1
  have links := fastTT_links blk hL
  set tt := fastTT blk with htt
  set i : Bits 32 := Bits.ofBitVec (BitVec.ofNat 32 blk.length) with hi
  set t := (tt[p]! >>> 8).toNat with ht
  have htlt : t < blk.length := links p hp
  have hD := hm1.dreg
  have hd := hm1.dalign
  have hta := hm1.talign
  have dap := hm1.apart
  unfold Disj at dap
  -- the fields the loop keeps
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o → o + bs.length ≤ L.d + 64 →
      (o + bs.length ≤ L.d + 8 ∨ L.d + 20 ≤ o ∧ o + bs.length ≤ L.d + 24 ∨
        L.d + 32 ≤ o ∧ o + bs.length ≤ L.d + 60) → At m1 L.db o bs := by
    intro o bs ha h0 h1 h2
    refine F1.at_ ha fun k a b c => ?_
    rcases c with ⟨-, c⟩ | ⟨c1, c2, c3⟩
    · omega
    · omega
  have ho1 := keep _ _ ho (by omega) (by rw [enc32_length]; omega)
    (Or.inr (Or.inr ⟨by omega, by rw [enc32_length]⟩))
  have hb1 := keep _ _ hb (by omega) (by rw [enc32_length]; omega)
    (Or.inr (Or.inr ⟨by omega, by rw [enc32_length]; omega⟩))
  have hrn1 := keep _ _ hrn (by omega) (by simp)
    (Or.inr (Or.inl ⟨by omega, by simp⟩))
  let m2 := putBytes m1 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t))
  let m3 := putBytes m2 L.db (L.d + 1092) (encode 32 (0 : BitVec 32))
  have h2 : Reg m2 L.db L.d 64144 := hD.put
  have h3 : Reg m3 L.db L.d 64144 := h2.put
  have F2 : Frame (FirstW L) m1 m2 := first_put (Frame.refl _ _) fun k a b => by
    rw [enc32_length] at b; omega
  have F3 : Frame (FirstW L) m1 m3 := first_put F2 fun k a b => by
    rw [enc32_length] at b; omega
  have gtt : (gep L.dp [3152]).run m1 = .ok (.mem L.db ((L.d + 3152 : Nat) : Int), m1) :=
    gep_field hD 3152 (by omega)
  have ltt : (loadPtr (.mem L.db ((L.d + 3152 : Nat) : Int)) 8).run m1 =
      .ok (.mem L.tb (L.t : Int), m1) := run_loadPtr' hD rfl hm1.ttp (by omega)
  have g56 : (gep L.dp [56]).run m1 = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m1) :=
    gep_field hD 56 (by omega)
  have l56 : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m1 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m1) := run_load32 hD rfl ho1 (by omega)
  have ix := index_sext (m := m1) p (by omega)
  have gi : (gep (.mem L.tb (L.t : Int)) [(p : Int) * 4]).run m1 =
      .ok (.mem L.tb ((L.t + 4 * p : Nat) : Int), m1) :=
    gep_elem (w := 4) hm1.treg (by omega) (by omega) (by omega)
  have li : (load 32 (.mem L.tb ((L.t + 4 * p : Nat) : Int)) 4).run m1 =
      .ok (Bits.ofBitVec (tt[p]!).toBitVec, m1) := run_load32 hm1.treg rfl (A1 p hp) (by omega)
  have sh : (lshr (Bits.ofBitVec (tt[p]!).toBitVec) (Bits.ofBitVec (8 : BitVec 32))).run m1 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 t), m1) := by
    rw [run_lshr (by decide), show (8 : BitVec 32).toNat = 8 from rfl, link_bits]
  have g60 : (gep L.dp [60]).run m1 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m1) :=
    gep_field hD 60 (by omega)
  have s60 : (store (Bits.ofBitVec (BitVec.ofNat 32 t)) (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run
      m1 = .ok ((), m2) := run_store32 hD rfl (by omega) (by omega) (by omega)
  have g92 : (gep L.dp [1092]).run m2 = .ok (.mem L.db ((L.d + 1092 : Nat) : Int), m2) :=
    gep_field h2 1092 (by omega)
  have s92 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run
      m2 = .ok ((), m3) := run_store32 h2 rfl (by omega) (by omega) (by omega)
  have g20 : (gep L.dp [20]).run m3 = .ok (.mem L.db ((L.d + 20 : Nat) : Int), m3) :=
    gep_field h3 20 (by omega)
  have hrn3 : At m3 L.db (L.d + 20) [.val (if rnd then 1 else 0 : BitVec 8)] := by
    refine (hrn1.put ?_).put ?_
    all_goals
      simp only [Disj, enc32_length, List.length_singleton]
      omega
  have l20 : (load 8 (.mem L.db ((L.d + 20 : Nat) : Int)) 4).run m3 =
      .ok (Bits.ofBitVec (if rnd then 1 else 0 : BitVec 8), m3) := by
    obtain ⟨obj, hb', hl, _, _⟩ := h3
    obtain ⟨obj', hb'', hsz, hrd⟩ := hrn3.bytes
    rw [hb', Option.some.injEq] at hb''
    subst hb''
    simp only [List.length_singleton] at hsz hrd
    refine run_load hb' hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hrd]
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  have c : Bits.ne (Bits.ofBitVec (if rnd then 1 else 0 : BitVec 8))
      (Bits.ofBitVec (0 : BitVec 8)) = Bits.ofBool rnd := by
    rw [Bits.ne_ofBitVec]; cases rnd <;> rfl
  have mid : Goes E 1 (l4014 L x i) m1 (if rnd then l4028 L x i else l4090 L x i) m3 := by
    refine Goes.step ?_
    rw [step_l4014]
    simp only [bb4014, run_bind, gtt, ltt, g56, l56, ix, gi, li, sh, g60, s60, g92, s92, g20, l20,
      ok_bind, c, Bits.run_branch]
    cases rnd <;> simp only [Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  have FI : FirstIn L blk.length p bs tt m3 :=
    (⟨hm1, A1, links, ho1, hb1⟩ : FirstIn L blk.length p bs tt m1).frame F3
  have htp : At m3 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 t)) := by
    refine (at_put (hD.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put ?_
    simp only [Disj, enc32_length]
    omega
  have hu : At m3 L.db (L.d + 1092) (encode 32 (0 : BitVec 32)) :=
    at_put (h2.sub (o' := L.d + 1092) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have F13 : Frame (FastW L blk.length) m m3 := F1.trans (F3.mono (first_sub_fast L _))
  have Wsub : ∀ b k, FastW L blk.length b k → W b k := fun b k h => by
    rcases h with ⟨h, c⟩ | h
    · exact hW b k ⟨h, by omega⟩
    · exact hWt b k h
  -- the first byte, in either kind of block
  have last : ∃ m4, Goes E 4 (if rnd then l4028 L x i else l4090 L x i) m3
        (exitBlock L { x with i := i } 0) m4 ∧ Frame (FirstW L) m3 m4 ∧
      FirstByte L (Walk.next tt rnd { tPos := t, used := 0, rand := Rand.init }).2
        (Walk.next tt rnd { tPos := t, used := 0, rand := Rand.init }).1 rnd m4 := by
    cases rnd with
    | false =>
      obtain ⟨m4, g, F, B⟩ := run_fast_plain E L x m3 blk.length p bs t tt FI htlt hnb hbs htp hu i
      rw [next_plain]
      exact ⟨m4, g.mono (by omega), F, B⟩
    | true =>
      obtain ⟨m4, g, F, B⟩ := run_fast_rand E L x m3 W hW blk.length p bs t tt FI htlt hnb hbs htp
        hu ((hr rfl).frame F13 Wsub) i
      rw [next_rand]
      exact ⟨m4, g, F, B⟩
  obtain ⟨m4, g4, F4, B⟩ := last
  refine ⟨m4, (g1.trans (mid.trans g4)).mono (by omega), F13.trans (F4.mono (first_sub_fast L _)),
    ?_, B⟩
  refine (A1.frame (F3.trans F4) fun k a b ⟨c1, c2⟩ => ?_)
  omega

end Bzip2.Bridge.Fn.BZ2_decompress
