import fn.BZ2_decompress.OutputFast
import fn.BZ2_decompress.OutputNibble

/-!
# Small mode: `T`, the pointer reversal and the first byte

`decompress.c:532-561` on the lifted blocks, from `bb3680` to the common exit: `cftabCopy`, the
`T` vector in `ll16`/`ll4`, the reversal of `origPtr`'s cycle in place, and the first
`BZ_GET_SMALL`.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL (Nibble)
open Bzip2.Proofs.Bwt.Links (cum cumArr countAt countAt_succ countAt_current)

/-! ## Halfwords and the two tables -/

theorem decode_encode16 (v : BitVec 16) : decode 16 (encode 16 v) = some v := by
  have h := v.isLt
  simp only [decode, encode, decodeNat, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, Option.map_some]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem enc16_length (v : BitVec 16) : (encode 16 v).length = 2 := by simp [encode]

theorem run_load16 {m : Mem} {b o n k a : Nat} (h : Reg m b o n) {v : BitVec 16}
    (hat : At m b k (encode 16 v)) (ha : k % a = 0) :
    (load 16 (.mem b (k : Int)) a).run m = .ok (Bits.ofBitVec v, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := h
  obtain ⟨obj', hb', hs, hr⟩ := hat.bytes
  rw [hb, Option.some.injEq] at hb'
  subst hb'
  rw [enc16_length] at hs hr
  refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, hr]
  exact decode_encode16 v

theorem run_store16 {m : Mem} {b o n k a : Nat} (h : Reg m b o n) {v : BitVec 16}
    (h0 : o ≤ k) (h1 : k + 2 ≤ o + n) (ha : k % a = 0) :
    (store (Bits.ofBitVec v) (.mem b (k : Int)) a).run m =
      .ok ((), putBytes m b k (encode 16 v)) := by
  unfold store
  rw [bytes_ofBitVec]
  exact run_storeBytes' h rfl h0 (by rw [enc16_length]; exact h1) ha

/-- The nibble of entry `j` holds bits `16..19` of `v` (`SET_LL`, `bzlib_private.h:467-470`). -/
def Nib (m : Mem) (lb l j v : Nat) : Prop :=
  ∃ y, At m lb (l + j / 2) [y] ∧ Nibble j y (BitVec.ofNat 8 (v / 65536))

theorem Nib.put {m lb l j v b o bs} (h : Nib m lb l j v)
    (hd : Disj lb (l + j / 2) 1 b o bs.length) : Nib (putBytes m b o bs) lb l j v := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy.put hd, hn⟩

theorem IntBytes.put_out {m lb l n b o bs} (h : IntBytes m lb l n)
    (hd : Disj lb l n b o bs.length) : IntBytes (putBytes m b o bs) lb l n := by
  intro i hi
  obtain ⟨y, hy, ok⟩ := h i hi
  refine ⟨y, hy.put ?_, ok⟩
  unfold Disj at hd ⊢
  simp only [List.length_singleton]
  omega

/-- The byte `SET_LL4` leaves at entry `x`. -/
def setNib (x : Nat) (a : Bits 8) (c : BitVec 32) : Bits 8 :=
  if x % 2 = 0 then setEven a c else setOdd a c

theorem setNib_tag (x a c) : (setNib x a c).tag = .none := by
  unfold setNib; split <;> rfl

/-- `SET_LL4` on the whole table: entry `x` gets the high bits of `v`, every other entry keeps
its own, and each byte is still an integer byte. -/
theorem nib_set {m : Mem} {lb l n x v rn ro : Nat} {y : Byte} {a : Bits 8}
    (r : Reg m lb ro rn) (h0 : ro ≤ l) (h1 : l + n ≤ ro + rn) (hx : x / 2 < n)
    (hv : v < 2 ^ 20) (hy : At m lb (l + x / 2) [y]) (hb : y.bits = some (a.val, a.mask)) :
    let c := BitVec.ofNat 32 (v / 65536)
    let m' := putBytes m lb (l + x / 2)
      [Byte.of (setNib x a c).val (setNib x a c).mask]
    Nib m' lb l x v ∧ (∀ j w, j ≠ x → Nib m lb l j w → Nib m' lb l j w) ∧
      (IntBytes m lb l n → IntBytes m' lb l n) := by
  intro c m'
  have hc : c.toNat < 16 := by
    simp only [c, BitVec.toNat_ofNat]; omega
  have ec : c.toNat = v / 65536 := by
    simp only [c, BitVec.toNat_ofNat]; omega
  have hat : At m' lb (l + x / 2) [Byte.of (setNib x a c).val (setNib x a c).mask] :=
    at_put (r.sub (o' := l + x / 2) (n' := 1) (by omega) (by omega))
      (by rw [List.length_singleton])
  -- the two facts about the new byte
  have new : Nibble x (Byte.of (setNib x a c).val (setNib x a c).mask)
        (BitVec.ofNat 8 (v / 65536)) ∧
      ∀ j w, j % 2 ≠ x % 2 → Nibble j y w →
        Nibble j (Byte.of (setNib x a c).val (setNib x a c).mask) w := by
    rcases Nat.mod_two_eq_zero_or_one x with e | e
    · have es : setNib x a c = setEven a c := by simp [setNib, e]
      rw [es, ← ec]
      refine ⟨(nibble_setEven c hc hb e).1, fun j w hj h => ?_⟩
      exact (nibble_setEven c hc hb e).2 j w (by omega) h
    · have es : setNib x a c = setOdd a c := by simp [setNib, e]
      rw [es, ← ec]
      refine ⟨(nibble_setOdd c hc hb e).1, fun j w hj h => ?_⟩
      exact (nibble_setOdd c hc hb e).2 j w (by omega) h
  refine ⟨⟨_, hat, new.1⟩, fun j w hj h => ?_, fun h i hi => ?_⟩
  · obtain ⟨y', hy', hn⟩ := h
    by_cases e : j / 2 = x / 2
    · rw [e] at hy'
      obtain rfl : y' = y := by
        obtain ⟨o1, h1, _, g1⟩ := hy'
        obtain ⟨o2, h2, _, g2⟩ := hy
        rw [h1, Option.some.injEq] at h2
        subst h2
        have a1 := g1 0 (by simp)
        have a2 := g2 0 (by simp)
        rw [a1] at a2
        simpa using a2
      exact ⟨_, e ▸ hat, new.2 j _ (by omega) hn⟩
    · refine ⟨y', hy'.put ?_, hn⟩
      simp only [Disj, List.length_singleton]
      omega
  · by_cases e : i = x / 2
    · subst e
      refine ⟨_, hat, ?_⟩
      rw [byte_of_bits]; rfl
    · obtain ⟨y', hy', ok⟩ := h i hi
      refine ⟨y', hy'.put ?_, ok⟩
      simp only [Disj, List.length_singleton]
      omega

/-! ## What the small-mode blocks write, and the fields they keep -/

def SmallW (L : Layout) (nb : Nat) : Nat → Nat → Prop :=
  fun b k => FirstW L b k ∨ Bytes L.db (L.d + 2124) 1028 b k ∨ Bytes L.tb L.t (2 * nb) b k ∨
    Bytes L.lb L.l ((nb + 1) / 2) b k

/-- What small mode's blocks read and never write. -/
structure SmallMem (L : Layout) (nb p bs : Nat) (rnd : Bool) (blk : List UInt8) (m : Mem) :
    Prop where
  dreg : Reg m L.db L.d 64144
  dalign : L.d % 8 = 0
  talign : L.t % 8 = 0
  treg : Reg m L.tb L.t (2 * nb)
  lreg : Reg m L.lb L.l ((nb + 1) / 2)
  tapart : Disj L.tb L.t (2 * nb) L.db L.d 64144
  lapart : Disj L.lb L.l ((nb + 1) / 2) L.db L.d 64144
  ltapart : Disj L.lb L.l ((nb + 1) / 2) L.tb L.t (2 * nb)
  l16p : At m L.db (L.d + 3160) (encodePtr (.mem L.tb (L.t : Int)))
  l4p : At m L.db (L.d + 3168) (encodePtr (.mem L.lb (L.l : Int)))
  orig : At m L.db (L.d + 56) (encode 32 (BitVec.ofNat 32 p))
  bs : At m L.db (L.d + 40) (encode 32 (BitVec.ofNat 32 bs))
  rn : At m L.db (L.d + 20) [boolByte rnd]
  cftab : Arr32 m L.db (L.d + 1096) 257 (fun j => BitVec.ofNat 32 (cum blk j))

theorem SmallMem.frame {L nb p bs rnd blk m m'} (h : SmallMem L nb p bs rnd blk m)
    (F : Frame (SmallW L nb) m m') : SmallMem L nb p bs rnd blk m' := by
  have dt := h.tapart
  have dl := h.lapart
  unfold Disj at dt dl
  have keep : ∀ o bs, At m L.db o bs → L.d ≤ o → o + bs.length ≤ L.d + 64144 →
      (o + bs.length ≤ L.d + 24 ∨ L.d + 32 ≤ o ∧ o + bs.length ≤ L.d + 60 ∨
        L.d + 1096 ≤ o ∧ o + bs.length ≤ L.d + 2124 ∨ L.d + 3152 ≤ o) → At m' L.db o bs := by
    intro o bs ha h0 h1 h2
    refine F.at_ ha fun k a b c => ?_
    rcases c with ⟨-, c⟩ | ⟨-, c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · omega
    · omega
    · omega
    · omega
  refine ⟨F.reg h.dreg, h.dalign, h.talign, F.reg h.treg, F.reg h.lreg, h.tapart, h.lapart,
    h.ltapart, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · exact keep _ _ h.l16p (by omega) (by rw [encodePtr_length]; omega)
      (Or.inr (Or.inr (Or.inr (by omega))))
  · exact keep _ _ h.l4p (by omega) (by rw [encodePtr_length]; omega)
      (Or.inr (Or.inr (Or.inr (by omega))))
  · exact keep _ _ h.orig (by omega) (by rw [enc32_length]; omega)
      (Or.inr (Or.inl ⟨by omega, by rw [enc32_length]⟩))
  · exact keep _ _ h.bs (by omega) (by rw [enc32_length]; omega)
      (Or.inr (Or.inl ⟨by omega, by rw [enc32_length]; omega⟩))
  · exact keep _ _ h.rn (by omega) (by simp) (Or.inl (by simp))
  · exact keep _ _ (h.cftab j hj) (by omega) (by rw [enc32_length]; omega)
      (Or.inr (Or.inr (Or.inl ⟨by omega, by rw [enc32_length]; omega⟩)))

/-! ## `cftabCopy` -/

/-- `decompress.c:533`, from `bb3680` to the loop over the block. -/
theorem run_cftab_copy_small (E : Env) (L : Layout) (x : Locals) (m : Mem) (nb p bs : Nat)
    (rnd : Bool) (blk : List UInt8) (hm : SmallMem L nb p bs rnd blk m) :
    ∃ m', Goes E 515 (l3680 L x (0 : BitVec 32)) m (l3693 L x (0 : BitVec 32)) m' ∧
      Frame (Bytes L.db (L.d + 2124) 1028) m m' ∧
      Arr32 m' L.db (L.d + 2124) 257 (fun j => BitVec.ofNat 32 (cum blk j)) := by
  have body : ∀ i m₁, i < 257 →
      (Frame (Bytes L.db (L.d + 2124) 1028) m m₁ ∧
        Arr32 m₁ L.db (L.d + 2124) i (fun j => BitVec.ofNat 32 (cum blk j))) →
      ∃ m₂, Goes E 2 (l3680 L x (BitVec.ofNat 32 i)) m₁
          (l3680 L x (BitVec.ofNat 32 (i + 1))) m₂ ∧
        (Frame (Bytes L.db (L.d + 2124) 1028) m m₂ ∧
          Arr32 m₂ L.db (L.d + 2124) (i + 1) (fun j => BitVec.ofNat 32 (cum blk j))) := by
    intro i m₁ hi ⟨F, A⟩
    have hm₁ := hm.frame (F.mono fun _ _ c => Or.inr (Or.inl c))
    have hD := hm₁.dreg
    have hd := hm₁.dalign
    obtain ⟨m₂, e⟩ : ∃ a, a = putBytes m₁ L.db (L.d + 2124 + 4 * i)
        (encode 32 (BitVec.ofNat 32 (cum blk i))) := ⟨_, rfl⟩
    have c : Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 i)) (Bits.ofBitVec (256 : BitVec 32)) =
        Bits.ofBool true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl, bits_sle i 256 (by omega)
        (by omega)]
      exact congrArg _ (decide_eq_true (by omega))
    have g1 : (gep L.dp [1096]).run m₁ = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m₁) :=
      gep_field hD 1096 (by omega)
    have ix := index_sext (m := m₁) i (by omega)
    have g2 : (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) [(i : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int), m₁) :=
      gep_elem (w := 4) hD (by omega) (by omega) (by omega)
    have l : (load 32 (.mem L.db ((L.d + 1096 + 4 * i : Nat) : Int)) 4).run m₁ =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)), m₁) :=
      run_load32 hD rfl (hm₁.cftab i hi) (by omega)
    have g3 : (gep L.dp [2124]).run m₁ = .ok (.mem L.db ((L.d + 2124 : Nat) : Int), m₁) :=
      gep_field hD 2124 (by omega)
    have g4 : (gep (.mem L.db ((L.d + 2124 : Nat) : Int)) [(i : Int) * 4]).run m₁ =
        .ok (.mem L.db ((L.d + 2124 + 4 * i : Nat) : Int), m₁) :=
      gep_elem (w := 4) hD (by omega) (by omega) (by omega)
    have s : (store (Bits.ofBitVec (BitVec.ofNat 32 (cum blk i)))
        (.mem L.db ((L.d + 2124 + 4 * i : Nat) : Int)) 4).run m₁ = .ok ((), m₂) := by
      rw [e]; exact run_store32 hD rfl (by omega) (by omega) (by omega)
    have F2 : Frame (Bytes L.db (L.d + 2124) 1028) m m₂ := F.put_eq e fun k a b => by
      rw [enc32_length] at b
      exact ⟨rfl, by omega, by omega⟩
    refine ⟨m₂, ?_, F2, ?_⟩
    · have s1 : Goes E 1 (l3680 L x (BitVec.ofNat 32 i)) m₁ (l3682 L x (BitVec.ofNat 32 i)) m₁ := by
        refine Goes.step ?_
        rw [step_l3680]
        simp only [bb3680, run_bind, c, Bits.run_branch, ok_bind, ↓reduceIte, run_pure, Bits.phi]
      have s2 : Goes E 1 (l3682 L x (BitVec.ofNat 32 i)) m₁
          (l3680 L x (BitVec.ofNat 32 (i + 1))) m₂ := by
        refine Goes.step ?_
        rw [step_l3682]
        simp only [bb3682, run_bind, g1, ix, g2, l, g3, g4, s, run_inc i (by omega), ok_bind,
          run_pure, Bits.phi]
      exact s1.trans s2
    · intro j hj
      rcases Nat.lt_or_ge j i with h | h
      · refine (A j h).put_eq e ?_
        simp only [Disj, enc32_length]
        omega
      · obtain rfl : j = i := by omega
        exact at_put_eq e (hD.sub (o' := L.d + 2124 + 4 * j) (n' := 4) (by omega) (by omega))
          (by rw [enc32_length])
  obtain ⟨m1, g, F, A⟩ := Goes.loop (E := E) (c := 2) (n := 257)
    (fun i => l3680 L x (BitVec.ofNat 32 i))
    (fun i m₁ => Frame (Bytes L.db (L.d + 2124) 1028) m m₁ ∧
      Arr32 m₁ L.db (L.d + 2124) i (fun j => BitVec.ofNat 32 (cum blk j)))
    body m ⟨Frame.refl _ _, fun k hk => by omega⟩
  have c : Bits.sle (Bits.ofBitVec (BitVec.ofNat 32 257)) (Bits.ofBitVec (256 : BitVec 32)) =
      Bits.ofBool false := by
    rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl, bits_sle 257 256 (by omega)
      (by omega)]
    rfl
  have last : Goes E 1 (l3680 L x (BitVec.ofNat 32 257)) m1 (l3693 L x (0 : BitVec 32)) m1 := by
    refine Goes.step ?_
    rw [step_l3680]
    simp only [bb3680, run_bind, c, Bits.run_branch, ok_bind, Bool.false_eq_true, ↓reduceIte,
      run_pure, Bits.phi]
  exact ⟨m1, (g.trans last).mono (by omega), F, A⟩

/-! ## The `T` vector -/

/-- The state before pass `k` of `decompress.c:536-540`: `cftabCopy` holds the next row of each
byte, the first `k` entries of `ll16`/`ll4` their rows, the others still their bytes. -/
structure TInv (L : Layout) (nb p bs : Nat) (rnd : Bool) (blk : List UInt8) (k : Nat) (m : Mem) :
    Prop where
  mem : SmallMem L nb p bs rnd blk m
  copy : Arr32 m L.db (L.d + 2124) 256
    (fun u => BitVec.ofNat 32 (countAt blk k (UInt8.ofNat u)))
  ll16 : ∀ j < nb, At m L.tb (L.t + 2 * j)
    (encode 16 (BitVec.ofNat 16 (if j < k then Spec.Bwt.slot blk j else (blk.getD j 0).toNat)))
  ll4 : IntBytes m L.lb L.l ((nb + 1) / 2)
  nib : ∀ j < k, Nib m L.lb L.l j (Spec.Bwt.slot blk j)

theorem index_zext8 (u : Nat) (h : u < 256) (m : Mem) :
    ((Bits.ofBitVec (BitVec.ofNat 8 u)).setWidth 64).index.run m = .ok ((u : Int), m) := by
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show u < 2 ^ 8 by omega), Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega)]
  split <;> omega

theorem setWidth_8_of16 (u : Nat) (h : u < 256) :
    (BitVec.ofNat 16 u).setWidth 8 = BitVec.ofNat 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem low16 (v : Nat) (h : v < 2 ^ 32) :
    (BitVec.ofNat 32 v &&& (65535 : BitVec 32)).setWidth 16 = BitVec.ofNat 16 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (65535 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h]
  omega

theorem and1_ofNat (k : Nat) :
    BitVec.ofNat 32 k &&& (1 : BitVec 32) = BitVec.ofNat 32 (k % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem parity_eq (k : Nat) :
    Bits.eq (Bits.ofBitVec (BitVec.ofNat 32 (k % 2))) (Bits.ofBitVec (0 : BitVec 32)) =
      Bits.ofBool (decide (k % 2 = 0)) := by
  rw [Bits.eq_ofBitVec]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one k with e | e <;> rw [e] <;> rfl

theorem sshr_ofNat (v s : Nat) (h : v < 2 ^ 31) :
    (BitVec.ofNat 32 v).sshiftRight s = BitVec.ofNat 32 (v / 2 ^ s) := by
  have e : (BitVec.ofNat 32 v).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat]
    omega
  rw [BitVec.sshiftRight_eq_of_msb_false e]
  apply BitVec.eq_of_toNat_eq
  have : v / 2 ^ s ≤ v := Nat.div_le_self _ _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show v / 2 ^ s < 2 ^ 32 by omega),
    Nat.shiftRight_eq_div_pow]

/-- `SET_LL4`'s byte, stored. -/
theorem run_store_nib {m : Mem} {lb ro rn k : Nat} {v : Bits 8} (r : Reg m lb ro rn)
    (ht : v.tag = .none) (h0 : ro ≤ k) (h1 : k + 1 ≤ ro + rn) :
    (store v (.mem lb (k : Int)) 1).run m = .ok ((), putBytes m lb k [Byte.of v.val v.mask]) := by
  unfold store
  rw [bytes8 v ht]
  exact run_storeBytes' r rfl h0 (by simpa using h1) (Nat.mod_one _)

/-- One pass of the loop that builds `T` (`decompress.c:537-539`). -/
theorem run_T_pass (E : Env) (L : Layout) (x : Locals) (m : Mem) (p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (hL : blk.length ≤ 900000)
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 blk.length)) (k : Nat) (hk : k < blk.length)
    (h : TInv L blk.length p bs rnd blk k m) :
    ∃ m', Goes E 4 (l3693 L x (BitVec.ofNat 32 k)) m (l3693 L x (BitVec.ofNat 32 (k + 1))) m' ∧
      Frame (SmallW L blk.length) m m' ∧ TInv L blk.length p bs rnd blk (k + 1) m' := by
  have hD := h.mem.dreg
  have hd := h.mem.dalign
  have hta := h.mem.talign
  have dt := h.mem.tapart
  have dl := h.mem.lapart
  have dlt := h.mem.ltapart
  unfold Disj at dt dl dlt
  set b : UInt8 := blk.getD k 0 with hb
  set u := b.toNat with hu
  have hu256 : u < 256 := b.toNat_lt
  set v := Spec.Bwt.slot blk k with hv
  have hvlt : v < blk.length := Bzip2.Proofs.Bwt.Slots.slot_lt blk k hk
  have hcur : countAt blk k (UInt8.ofNat u) = v := by
    rw [hu, UInt8.ofNat_toNat, hb, hv]
    exact countAt_current blk k
  -- `ll16[k] = low16 of the row`
  obtain ⟨m1, e1⟩ : ∃ a, a = putBytes m L.tb (L.t + 2 * k) (encode 16 (BitVec.ofNat 16 v)) :=
    ⟨_, rfl⟩
  have F1 : Frame (SmallW L blk.length) m m1 := (Frame.refl _ _).put_eq e1 fun j a c => by
    rw [enc16_length] at c
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  have h1 := h.mem.frame F1
  have copy1 : Arr32 m1 L.db (L.d + 2124) 256
      (fun u => BitVec.ofNat 32 (countAt blk k (UInt8.ofNat u))) := by
    intro j hj
    refine (h.copy j hj).put_eq e1 ?_
    simp only [Disj, enc32_length, enc16_length]
    omega
  have ll41 : IntBytes m1 L.lb L.l ((blk.length + 1) / 2) := by
    rw [e1]
    refine h.ll4.put_out ?_
    simp only [Disj, enc16_length]
    omega
  obtain ⟨y, hy, hyok⟩ := ll41 (k / 2) (by omega)
  obtain ⟨⟨yv, yd⟩, hyb⟩ := Option.isSome_iff_exists.mp hyok
  -- the nibble
  obtain ⟨t, lb4⟩ := run_load_byte hy h1.lreg (by omega) (by omega) hyb
  set a : Bits 8 := ⟨yv, yd, t⟩ with ha
  obtain ⟨m2, e2⟩ : ∃ z, z = putBytes m1 L.lb (L.l + k / 2)
      [Byte.of (setNib k a (BitVec.ofNat 32 (v / 65536))).val
        (setNib k a (BitVec.ofNat 32 (v / 65536))).mask] := ⟨_, rfl⟩
  have F2 : Frame (SmallW L blk.length) m m2 := F1.put_eq e2 fun j a c => by
    rw [List.length_singleton] at c
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
  have h2 := h.mem.frame F2
  have nb2 := nib_set (n := (blk.length + 1) / 2) (x := k) (v := v) h1.lreg (Nat.le_refl _)
    (Nat.le_refl _) (by omega) (by omega) hy (a := a) hyb
  simp only [← e2] at nb2
  have copy2 : Arr32 m2 L.db (L.d + 2124) 256
      (fun u => BitVec.ofNat 32 (countAt blk k (UInt8.ofNat u))) := by
    intro j hj
    refine (copy1 j hj).put_eq e2 ?_
    simp only [Disj, enc32_length, List.length_singleton]
    omega
  -- the cursor's increment
  obtain ⟨m3, e3⟩ : ∃ z, z = putBytes m2 L.db (L.d + 2124 + 4 * u)
      (encode 32 (BitVec.ofNat 32 (v + 1))) := ⟨_, rfl⟩
  have F3 : Frame (SmallW L blk.length) m m3 := F2.put_eq e3 fun j a c => by
    rw [enc32_length] at c
    exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  -- block `bb3695`
  have c : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 k)) x.nblock = Bits.ofBool true := by
    rw [hx, bits_slt k _ (by omega) (by omega)]
    exact congrArg _ (decide_eq_true hk)
  have g3160 : (gep L.dp [3160]).run m = .ok (.mem L.db ((L.d + 3160 : Nat) : Int), m) :=
    gep_field hD 3160 (by omega)
  have l16 : (loadPtr (.mem L.db ((L.d + 3160 : Nat) : Int)) 8).run m =
      .ok (.mem L.tb (L.t : Int), m) := run_loadPtr' hD rfl h.mem.l16p (by omega)
  have ix := index_sext (m := m) k (by omega)
  have gll : (gep (.mem L.tb (L.t : Int)) [(k : Int) * 2]).run m =
      .ok (.mem L.tb ((L.t + 2 * k : Nat) : Int), m) :=
    gep_elem (w := 2) h.mem.treg (by omega) (by omega) (by omega)
  have lll : (load 16 (.mem L.tb ((L.t + 2 * k : Nat) : Int)) 2).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 16 u), m) := by
    refine run_load16 h.mem.treg ?_ (by omega)
    have := h.ll16 k hk
    rwa [if_neg (Nat.lt_irrefl k)] at this
  have g2124 : (gep L.dp [2124]).run m = .ok (.mem L.db ((L.d + 2124 : Nat) : Int), m) :=
    gep_field hD 2124 (by omega)
  have ixu := index_zext8 u hu256 m
  have gcp : (gep (.mem L.db ((L.d + 2124 : Nat) : Int)) [(u : Int) * 4]).run m =
      .ok (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int), m) :=
    gep_elem (w := 4) hD (by omega) (by omega) (by omega)
  have lcp : (load 32 (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m) := by
    have := h.copy u hu256
    simp only [hcur] at this
    exact run_load32 hD rfl this (by omega)
  have s1 : (store (Bits.ofBitVec (BitVec.ofNat 16 v)) (.mem L.tb ((L.t + 2 * k : Nat) : Int))
      2).run m = .ok ((), m1) := by
    rw [e1]; exact run_store16 h.mem.treg (by omega) (by omega) (by omega)
  have g3160a : (gep L.dp [3160]).run m1 = .ok (.mem L.db ((L.d + 3160 : Nat) : Int), m1) :=
    gep_field h1.dreg 3160 (by omega)
  -- the reloads after the store
  have l16a : (loadPtr (.mem L.db ((L.d + 3160 : Nat) : Int)) 8).run m =
      .ok (.mem L.tb (L.t : Int), m) := l16
  have first : Goes E 1 (l3693 L x (BitVec.ofNat 32 k)) m (l3695 L x (BitVec.ofNat 32 k)) m := by
    refine Goes.step ?_
    rw [step_l3693]
    simp only [bb3693, run_bind, c, Bits.run_branch, ok_bind, ↓reduceIte, run_pure, Bits.phi]
  have second : Goes E 1 (l3695 L x (BitVec.ofNat 32 k)) m
      (if k % 2 = 0 then l3714 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)
        else l3735 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)) m1 := by
    refine Goes.step ?_
    rw [step_l3695]
    simp only [bb3695, run_bind, g3160, l16, ix, gll, lll, Bits.setWidth_ofBitVec,
      setWidth_8_of16 u hu256, g2124, gcp, lcp, Bits.and_ofBitVec, low16 v (by omega), s1,
      Bits.run_index, ok_bind]
    have ixu' : ((BitVec.ofNat 8 u).setWidth 64).toInt = (u : Int) := by
      have := ixu
      rw [Bits.setWidth_ofBitVec, Bits.run_index] at this
      exact congrArg Prod.fst (Except.ok.inj this)
    simp only [ixu', gcp, lcp, Bits.and_ofBitVec, Bits.setWidth_ofBitVec, low16 v (by omega),
      g3160, l16, ix, gll, s1, and1_ofNat, parity_eq, Bits.run_branch, run_bind, ok_bind]
    by_cases hp : k % 2 = 0
    · simp [hp, run_pure, Bits.phi]
      rfl
    · simp [hp, run_pure, Bits.phi]
      rfl
  -- `SET_LL4`
  have third : Goes E 1
      (if k % 2 = 0 then l3714 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)
        else l3735 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)) m1
      (l3757 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)) m2 := by
    have g3168 : (gep L.dp [3168]).run m1 = .ok (.mem L.db ((L.d + 3168 : Nat) : Int), m1) :=
      gep_field h1.dreg 3168 (by omega)
    have l4 : (loadPtr (.mem L.db ((L.d + 3168 : Nat) : Int)) 8).run m1 =
        .ok (.mem L.lb (L.l : Int), m1) := run_loadPtr' h1.dreg rfl h1.l4p (by omega)
    have sh : (ashr (Bits.ofBitVec (BitVec.ofNat 32 k)) (Bits.ofBitVec (1 : BitVec 32))).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (k / 2)), m1) := by
      rw [run_ashr (by decide), show (1 : BitVec 32).toNat = 1 from rfl, sshr_ofNat k 1 (by omega)]
      rfl
    have ixh := index_sext (m := m1) (k / 2) (by omega)
    have gl : (gep (.mem L.lb (L.l : Int)) [((k / 2 : Nat) : Int)]).run m1 =
        .ok (.mem L.lb ((L.l + k / 2 : Nat) : Int), m1) := by
      have := run_gep1 (z := (L.l : Int)) h1.lreg ((k / 2 : Nat) : Int) (by omega) (by omega)
        (by omega) (by omega)
      rwa [← Nat.cast_add] at this
    have g2124b : (gep L.dp [2124]).run m1 = .ok (.mem L.db ((L.d + 2124 : Nat) : Int), m1) :=
      gep_field h1.dreg 2124 (by omega)
    have ixu1 := index_zext8 u hu256 m1
    have gcp1 : (gep (.mem L.db ((L.d + 2124 : Nat) : Int)) [(u : Int) * 4]).run m1 =
        .ok (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int), m1) :=
      gep_elem (w := 4) h1.dreg (by omega) (by omega) (by omega)
    have lcp1 : (load 32 (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int)) 4).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m1) := by
      have := copy1 u hu256
      simp only [hcur] at this
      exact run_load32 h1.dreg rfl this (by omega)
    have sh16 : (ashr (Bits.ofBitVec (BitVec.ofNat 32 v)) (Bits.ofBitVec (16 : BitVec 32))).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (v / 65536)), m1) := by
      rw [run_ashr (by decide), show (16 : BitVec 32).toNat = 16 from rfl,
        sshr_ofNat v 16 (by omega)]
      rfl
    by_cases hp : k % 2 = 0
    · rw [if_pos hp]
      have es : setNib k a (BitVec.ofNat 32 (v / 65536)) =
          setEven a (BitVec.ofNat 32 (v / 65536)) := by simp [setNib, hp]
      have st : (store (((a.setWidth 32 &&& Bits.ofBitVec (240 : BitVec 32)) |||
          Bits.ofBitVec (BitVec.ofNat 32 (v / 65536))).setWidth 8)
          (.mem L.lb ((L.l + k / 2 : Nat) : Int)) 1).run m1 = .ok ((), m2) := by
        rw [e2, es]
        exact run_store_nib h1.lreg rfl (by omega) (by omega)
      refine Goes.step ?_
      rw [step_l3714]
      simp only [bb3714, run_bind, g3168, l4, sh, ixh, gl, lb4, g2124b, ixu1, gcp1, lcp1, sh16,
        st, ok_bind, run_pure, Bits.phi]
    · rw [if_neg hp]
      have es : setNib k a (BitVec.ofNat 32 (v / 65536)) =
          setOdd a (BitVec.ofNat 32 (v / 65536)) := by simp [setNib, hp]
      have sl : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 (v / 65536)))
          (Bits.ofBitVec (4 : BitVec 32))).run m1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (v / 65536) <<< 4), m1) := by
        rw [run_shl (by decide)]
        rfl
      have st : (store (((a.setWidth 32 &&& Bits.ofBitVec (15 : BitVec 32)) |||
          Bits.ofBitVec (BitVec.ofNat 32 (v / 65536) <<< 4)).setWidth 8)
          (.mem L.lb ((L.l + k / 2 : Nat) : Int)) 1).run m1 = .ok ((), m2) := by
        rw [e2, es]
        exact run_store_nib h1.lreg rfl (by omega) (by omega)
      refine Goes.step ?_
      rw [step_l3735]
      simp only [bb3735, run_bind, g3168, l4, sh, ixh, gl, lb4, g2124b, ixu1, gcp1, lcp1, sh16,
        sl, st, ok_bind, run_pure, Bits.phi]
  -- the cursor's increment
  have fourth : Goes E 1 (l3757 L x (BitVec.ofNat 32 k) (BitVec.ofNat 8 u)) m2
      (l3693 L x (BitVec.ofNat 32 (k + 1))) m3 := by
    have g2124c : (gep L.dp [2124]).run m2 = .ok (.mem L.db ((L.d + 2124 : Nat) : Int), m2) :=
      gep_field h2.dreg 2124 (by omega)
    have ixu2 := index_zext8 u hu256 m2
    have gcp2 : (gep (.mem L.db ((L.d + 2124 : Nat) : Int)) [(u : Int) * 4]).run m2 =
        .ok (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int), m2) :=
      gep_elem (w := 4) h2.dreg (by omega) (by omega) (by omega)
    have lcp2 : (load 32 (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int)) 4).run m2 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 v), m2) := by
      have := copy2 u hu256
      simp only [hcur] at this
      exact run_load32 h2.dreg rfl this (by omega)
    have s3 : (store (Bits.ofBitVec (BitVec.ofNat 32 (v + 1)))
        (.mem L.db ((L.d + 2124 + 4 * u : Nat) : Int)) 4).run m2 = .ok ((), m3) := by
      rw [e3]; exact run_store32 h2.dreg rfl (by omega) (by omega) (by omega)
    refine Goes.step ?_
    rw [step_l3757]
    simp only [bb3757, run_bind, g2124c, ixu2, gcp2, lcp2, run_inc v (by omega), s3,
      run_inc k (by omega), ok_bind, run_pure, Bits.phi]
  refine ⟨m3, (first.trans (second.trans (third.trans fourth))).mono (by omega), F3, ?_⟩
  refine ⟨h.mem.frame F3, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · -- `cftabCopy`
    show At m3 L.db (L.d + 2124 + 4 * j)
      (encode 32 (BitVec.ofNat 32 (countAt blk (k + 1) (UInt8.ofNat j))))
    rw [countAt_succ blk k hk, ← hb]
    by_cases e : j = u
    · subst e
      rw [hcur, show (b == UInt8.ofNat u) = true by rw [hu, UInt8.ofNat_toNat]; simp]
      exact at_put_eq e3 (h2.dreg.sub (o' := L.d + 2124 + 4 * u) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length])
    · have ne : (b == UInt8.ofNat j) = false := by
        rw [beq_eq_false_iff_ne]
        intro c
        apply e
        rw [hu, c, UInt8.toNat_ofNat']
        omega
      rw [ne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine (copy2 j hj).put_eq e3 ?_
      simp only [Disj, enc32_length]
      omega
  · -- `ll16`
    refine (?_ : At m2 _ _ _).put_eq e3 (by simp only [Disj, enc32_length, enc16_length]; omega)
    refine (?_ : At m1 _ _ _).put_eq e2
      (by simp only [Disj, enc16_length, List.length_singleton]; omega)
    by_cases e : j = k
    · subst e
      rw [if_pos (by omega)]
      exact at_put_eq e1 (h.mem.treg.sub (o' := L.t + 2 * j) (n' := 2) (by omega) (by omega))
        (by rw [enc16_length])
    · have ee : (if j < k + 1 then Spec.Bwt.slot blk j else (blk.getD j 0).toNat) =
          (if j < k then Spec.Bwt.slot blk j else (blk.getD j 0).toNat) := by
        by_cases c : j < k
        · rw [if_pos c, if_pos (by omega)]
        · rw [if_neg c, if_neg (by omega)]
      rw [ee]
      refine (h.ll16 j hj).put_eq e1 ?_
      simp only [Disj, enc16_length]
      omega
  · rw [e3]
    refine (nb2.2.2 ll41).put_out ?_
    simp only [Disj, enc32_length]
    omega
  · have n2 : Nib m2 L.lb L.l j (Spec.Bwt.slot blk j) := by
      by_cases e : j = k
      · subst e; exact nb2.1
      · refine nb2.2.1 j _ e ?_
        rw [e1]
        refine (h.nib j (by omega)).put ?_
        simp only [Disj, enc16_length]
        omega
    rw [e3]
    refine n2.put ?_
    simp only [Disj, enc32_length]
    omega

/-- `decompress.c:536-540`: all the passes, and the loop's exit to `bb3765`. -/
theorem run_T (E : Env) (L : Layout) (x : Locals) (m : Mem) (p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (hL : blk.length ≤ 900000)
    (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 blk.length))
    (h : TInv L blk.length p bs rnd blk 0 m) :
    ∃ m', Goes E (4 * blk.length + 1) (l3693 L x (0 : BitVec 32)) m (l3765 L x) m' ∧
      Frame (SmallW L blk.length) m m' ∧ TInv L blk.length p bs rnd blk blk.length m' := by
  obtain ⟨m1, g, F, I⟩ := Goes.loop (E := E) (c := 4) (n := blk.length)
    (fun i => l3693 L x (BitVec.ofNat 32 i))
    (fun i m₁ => Frame (SmallW L blk.length) m m₁ ∧ TInv L blk.length p bs rnd blk i m₁)
    (fun i m₁ hi ⟨F, I⟩ => by
      obtain ⟨m₂, g, F', I'⟩ := run_T_pass E L x m₁ p bs rnd blk hL hx i hi I
      exact ⟨m₂, g, F.trans F', I'⟩)
    m ⟨Frame.refl _ _, h⟩
  have c : Bits.slt (Bits.ofBitVec (BitVec.ofNat 32 blk.length)) x.nblock = Bits.ofBool false := by
    rw [hx, bits_slt _ _ (by omega) (by omega)]
    exact congrArg _ (decide_eq_false (by omega))
  have last : Goes E 1 (l3693 L x (BitVec.ofNat 32 blk.length)) m1 (l3765 L x) m1 := by
    refine Goes.step ?_
    rw [step_l3693]
    simp only [bb3693, run_bind, c, Bits.run_branch, ok_bind, Bool.false_eq_true, ↓reduceIte,
      run_pure, Bits.phi]
  exact ⟨m1, g.trans last, F, I⟩

end Bzip2.Bridge.Fn.BZ2_decompress
