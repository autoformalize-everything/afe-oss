import fn.BZ2_decompress.OutputSmall

/-!
# Small mode: the pointer reversal

`decompress.c:542-551` on the lifted blocks, from `bb3765` to `bb3855`, and the reading of
`GET_LL` (`bzlib_private.h:467-468`) it uses.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL (Nibble)
open Bzip2.Proofs.Bwt.Links (cum cumArr)

/-- `ll16`/`ll4` hold the links `f`, all below `nb` (`bzlib_private.h:453-475`). -/
structure LLT (L : Layout) (nb : Nat) (f : Nat → Nat) (m : Mem) : Prop where
  lo : ∀ x < nb, At m L.tb (L.t + 2 * x) (encode 16 (BitVec.ofNat 16 (f x)))
  int : IntBytes m L.lb L.l ((nb + 1) / 2)
  hi : ∀ x < nb, Nib m L.lb L.l x (f x)
  lt : ∀ x < nb, f x < nb

theorem LLT.congr {L nb f g m} (h : LLT L nb f m) (e : ∀ x < nb, f x = g x) : LLT L nb g m :=
  ⟨fun x hx => e x hx ▸ h.lo x hx, h.int, fun x hx => e x hx ▸ h.hi x hx,
    fun x hx => e x hx ▸ h.lt x hx⟩

/-- A write outside both tables keeps the links. -/
theorem LLT.put_out {L nb f m b o bs} (h : LLT L nb f m)
    (ht : Disj L.tb L.t (2 * nb) b o bs.length)
    (hl : Disj L.lb L.l ((nb + 1) / 2) b o bs.length) : LLT L nb f (putBytes m b o bs) := by
  refine ⟨fun x hx => (h.lo x hx).put ?_, h.int.put_out hl, fun x hx => (h.hi x hx).put ?_, h.lt⟩
  · unfold Disj at ht ⊢
    rw [enc16_length]
    omega
  · unfold Disj at hl ⊢
    omega

/-- `GET_LL(x)`'s two halves, or'ed. -/
theorem get_ll_value (v : Nat) (h : v < 2 ^ 20) :
    (BitVec.ofNat 16 v).setWidth 32 ||| (BitVec.ofNat 32 (v / 65536) <<< 16) =
      BitVec.ofNat 32 v := by
  apply BitVec.eq_of_toNat_eq
  have e : v % 65536 ||| (v / 65536) * 2 ^ 16 = v := by
    rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  simp only [BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show v < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v / 65536 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v / 65536 * 2 ^ 16 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show v % 2 ^ 16 < 2 ^ 32 by omega)]
  exact e

/-- The shift that selects the nibble, `(x << 2) & 4`. -/
theorem shl2_and4 (x : Nat) :
    (BitVec.ofNat 32 x <<< 2) &&& (4 : BitVec 32) = BitVec.ofNat 32 (4 * (x % 2)) := by
  have e : BitVec.ofNat 32 x <<< 2 = BitVec.ofNat 32 (2 ^ 2 * x) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have n : (2 ^ 2 * x) &&& 2 ^ 2 = 2 ^ 2 * (x % 2) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
    by_cases h : 2 = i
    · subst h
      simp [Nat.testBit_zero]
    · by_cases h2 : 2 ≤ i
      · have a : (x % 2).testBit (i - 2) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega))
            (Nat.pow_le_pow_right (show 2 > 0 by omega) (show 1 ≤ i - 2 by omega)))
        simp [h, a]
      · simp [h, h2]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_and, show (4 : BitVec 32).toNat = 2 ^ 2 from rfl, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have m : (2 ^ 2 * x % 2 ^ 32) &&& 2 ^ 2 = (2 ^ 2 * x) &&& 2 ^ 2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases h : 2 = i
    · subst h; simp
    · simp [h]
  rw [m, n]
  omega

/-- The `ll4` half of `GET_LL(x)`: the byte loads, and the shift and mask give bits `16..19`. -/
theorem ll_nibble {L : Layout} {nb p bs : Nat} {rnd : Bool} {blk : List UInt8} {f : Nat → Nat}
    {m : Mem} (hm : SmallMem L nb p bs rnd blk m) (h : LLT L nb f m) (hnb : nb ≤ 900000)
    (x : Nat) (hx : x < nb) :
    ∃ a : Bits 8, ∃ r : Bits 32,
      (load 8 (.mem L.lb ((L.l + x / 2 : Nat) : Int)) 1).run m = .ok (a, m) ∧
      (lshr (a.setWidth 32) (Bits.ofBitVec (BitVec.ofNat 32 (4 * (x % 2))))).run m = .ok (r, m) ∧
      r &&& Bits.ofBitVec (15 : BitVec 32) = Bits.ofBitVec (BitVec.ofNat 32 (f x / 65536)) := by
  obtain ⟨y, hy, hn⟩ := h.hi x hx
  obtain ⟨o, ho, hs, hg⟩ := hy
  have hy : At m L.lb (L.l + x / 2) [y] := ⟨o, ho, hs, hg⟩
  have hyb : ∃ v d, y.bits = some (v, d) := by
    obtain ⟨v, d, h, _⟩ := hn
    exact ⟨v, d, h⟩
  obtain ⟨v, d, hv⟩ := hyb
  obtain ⟨t, l8⟩ := run_load_byte hy hm.lreg (by omega) (by omega) hv
  obtain ⟨r, hr, hand⟩ := run_get_nibble (a := ⟨v, d, t⟩) hn hv m
  refine ⟨⟨v, d, t⟩, r, l8, hr, ?_⟩
  have e : (BitVec.ofNat 8 (f x / 65536)).toNat = f x / 65536 := by
    have := h.lt x hx
    rw [BitVec.toNat_ofNat]
    omega
  rw [e] at hand
  exact hand

/-- `SET_LL(x, v)` (`bzlib_private.h:471-475`): the two writes change link `x` only. -/
theorem llt_set {L : Layout} {nb p bs : Nat} {rnd : Bool} {blk : List UInt8} {f : Nat → Nat}
    {m m1 : Mem} (hm : SmallMem L nb p bs rnd blk m) (h : LLT L nb f m) (hnb : nb ≤ 900000)
    (x v : Nat) (hx : x < nb) (hv : v < nb)
    (e1 : m1 = putBytes m L.tb (L.t + 2 * x) (encode 16 (BitVec.ofNat 16 v))) :
    ∃ a : Bits 8, (load 8 (.mem L.lb ((L.l + x / 2 : Nat) : Int)) 1).run m1 = .ok (a, m1) ∧
      ∀ m2, m2 = putBytes m1 L.lb (L.l + x / 2)
          [Byte.of (setNib x a (BitVec.ofNat 32 (v / 65536))).val
            (setNib x a (BitVec.ofNat 32 (v / 65536))).mask] →
        LLT L nb (fun z => if z = x then v else f z) m2 := by
  have dlt := hm.ltapart
  unfold Disj at dlt
  have int1 : IntBytes m1 L.lb L.l ((nb + 1) / 2) := by
    rw [e1]
    refine h.int.put_out ?_
    simp only [Disj, enc16_length]
    omega
  have lreg1 : Reg m1 L.lb L.l ((nb + 1) / 2) := e1 ▸ hm.lreg.put
  obtain ⟨y, hy, hyok⟩ := int1 (x / 2) (by omega)
  obtain ⟨⟨yv, yd⟩, hyb⟩ := Option.isSome_iff_exists.mp hyok
  obtain ⟨t, l8⟩ := run_load_byte hy lreg1 (by omega) (by omega) hyb
  refine ⟨⟨yv, yd, t⟩, l8, fun m2 e2 => ?_⟩
  have s := nib_set (n := (nb + 1) / 2) (x := x) (v := v) lreg1 (Nat.le_refl _) (Nat.le_refl _)
    (by omega) (by omega) hy (a := ⟨yv, yd, t⟩) hyb
  simp only [← e2] at s
  refine ⟨fun z hz => ?_, s.2.2 int1, fun z hz => ?_, fun z hz => ?_⟩
  · refine (?_ : At m1 _ _ _).put_eq e2
      (by simp only [Disj, enc16_length, List.length_singleton]; omega)
    by_cases e : z = x
    · subst e
      simp only [↓reduceIte]
      exact at_put_eq e1 (hm.treg.sub (o' := L.t + 2 * z) (n' := 2) (by omega) (by omega))
        (by rw [enc16_length])
    · simp only [e, ↓reduceIte]
      refine (h.lo z hz).put_eq e1 ?_
      simp only [Disj, enc16_length]
      omega
  · by_cases e : z = x
    · subst e
      simp only [↓reduceIte]
      exact s.1
    · simp only [e, ↓reduceIte]
      refine s.2.1 z _ e ?_
      rw [e1]
      refine (h.hi z hz).put ?_
      simp only [Disj, enc16_length]
      omega
  · split
    · exact hv
    · exact h.lt z hz

/-- The state of the loop of `decompress.c:545-551`, `r` the model's. -/
structure RInv (L : Layout) (nb p bs : Nat) (rnd : Bool) (blk : List UInt8) (r : Rev) (m : Mem) :
    Prop where
  mem : SmallMem L nb p bs rnd blk m
  ll : LLT L nb (fun x => r.ll[x]!) m
  size : r.ll.size = nb
  i : r.i < nb
  j : r.j < nb

theorem set!_get (a : Array Nat) (j v z : Nat) (hz : z < a.size) :
    (a.set! j v)[z]! = if z = j then v else a[z]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ z (by simpa using hz), getElem!_pos a z hz,
    Array.getElem_setIfInBounds (by simpa using hz)]
  by_cases e : j = z
  · simp [e]
  · simp [e, Ne.symm e]

/-- One pass of the body (`decompress.c:546-550`), with its test. -/
theorem run_rev_pass (E : Env) (L : Layout) (x : Locals) (m : Mem) (nb p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (hnb : nb ≤ 900000) (hp : p < nb) (r : Rev)
    (h : RInv L nb p bs rnd blk r m) :
    ∃ m', Goes E 3 (l3787 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i)) m
        (if (revPass r).i = p then
          l3855 L x (BitVec.ofNat 32 (revPass r).i) (BitVec.ofNat 32 (revPass r).j)
        else l3787 L x (BitVec.ofNat 32 (revPass r).j) (BitVec.ofNat 32 (revPass r).i)) m' ∧
      Frame (SmallW L nb) m m' ∧ RInv L nb p bs rnd blk (revPass r) m' := by
  have hD := h.mem.dreg
  have hd := h.mem.dalign
  have hta := h.mem.talign
  have dt := h.mem.tapart
  have dl := h.mem.lapart
  have dlt := h.mem.ltapart
  unfold Disj at dt dl dlt
  have hj := h.j
  have hi := h.i
  set tmp := r.ll[r.j]! with htmp
  have htmp' : tmp < nb := h.ll.lt r.j hj
  have rj : (revPass r).j = tmp := rfl
  have ri : (revPass r).i = r.j := rfl
  have rll : (revPass r).ll = r.ll.set! r.j r.i := rfl
  obtain ⟨m1, e1⟩ : ∃ a, a = putBytes m L.tb (L.t + 2 * r.j) (encode 16 (BitVec.ofNat 16 r.i)) :=
    ⟨_, rfl⟩
  obtain ⟨a, l81, upd⟩ := llt_set h.mem h.ll hnb r.j r.i hj hi e1
  obtain ⟨m2, e2⟩ : ∃ z, z = putBytes m1 L.lb (L.l + r.j / 2)
      [Byte.of (setNib r.j a (BitVec.ofNat 32 (r.i / 65536))).val
        (setNib r.j a (BitVec.ofNat 32 (r.i / 65536))).mask] := ⟨_, rfl⟩
  have F1 : Frame (SmallW L nb) m m1 := (Frame.refl _ _).put_eq e1 fun z a c => by
    rw [enc16_length] at c
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
  have F2 : Frame (SmallW L nb) m m2 := F1.put_eq e2 fun z a c => by
    rw [List.length_singleton] at c
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
  have h1 := h.mem.frame F1
  have h2 := h.mem.frame F2
  have ll2 := upd m2 e2
  -- `tmp = GET_LL(j)`
  obtain ⟨a0, q0, l80, sh0, and0⟩ := ll_nibble h.mem h.ll hnb r.j hj
  replace and0 : q0 &&& Bits.ofBitVec (15 : BitVec 32) =
      Bits.ofBitVec (BitVec.ofNat 32 (tmp / 65536)) := and0
  have g3160 : (gep L.dp [3160]).run m = .ok (.mem L.db ((L.d + 3160 : Nat) : Int), m) :=
    gep_field hD 3160 (by omega)
  have l16 : (loadPtr (.mem L.db ((L.d + 3160 : Nat) : Int)) 8).run m =
      .ok (.mem L.tb (L.t : Int), m) := run_loadPtr' hD rfl h.mem.l16p (by omega)
  have ix := index_sext (m := m) r.j (by omega)
  have gll : (gep (.mem L.tb (L.t : Int)) [(r.j : Int) * 2]).run m =
      .ok (.mem L.tb ((L.t + 2 * r.j : Nat) : Int), m) :=
    gep_elem (w := 2) h.mem.treg (by omega) (by omega) (by omega)
  have lll : (load 16 (.mem L.tb ((L.t + 2 * r.j : Nat) : Int)) 2).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 16 tmp), m) :=
    run_load16 h.mem.treg (h.ll.lo r.j hj) (by omega)
  have g3168 : (gep L.dp [3168]).run m = .ok (.mem L.db ((L.d + 3168 : Nat) : Int), m) :=
    gep_field hD 3168 (by omega)
  have l4 : (loadPtr (.mem L.db ((L.d + 3168 : Nat) : Int)) 8).run m =
      .ok (.mem L.lb (L.l : Int), m) := run_loadPtr' hD rfl h.mem.l4p (by omega)
  have half : ∀ m' : Mem, (ashr (Bits.ofBitVec (BitVec.ofNat 32 r.j))
      (Bits.ofBitVec (1 : BitVec 32))).run m' =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (r.j / 2)), m') := by
    intro m'
    rw [run_ashr (by decide), show (1 : BitVec 32).toNat = 1 from rfl,
      sshr_ofNat r.j 1 (by omega)]
    rfl
  have ixh := fun m' => index_sext (m := m') (r.j / 2) (by omega)
  have gl : ∀ m' : Mem, Reg m' L.lb L.l ((nb + 1) / 2) →
      (gep (.mem L.lb (L.l : Int)) [((r.j / 2 : Nat) : Int)]).run m' =
        .ok (.mem L.lb ((L.l + r.j / 2 : Nat) : Int), m') := by
    intro m' reg
    have := run_gep1 (z := (L.l : Int)) reg ((r.j / 2 : Nat) : Int) (by omega) (by omega)
      (by omega) (by omega)
    rwa [← Nat.cast_add] at this
  have sl : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 r.j))
      (Bits.ofBitVec (2 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 r.j <<< 2), m) := by
    rw [run_shl (by decide)]; rfl
  have s16 : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 (tmp / 65536)))
      (Bits.ofBitVec (16 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (tmp / 65536) <<< 16), m) := by
    rw [run_shl (by decide)]; rfl
  have val := get_ll_value tmp (by omega)
  have st1 : (store (Bits.ofBitVec (BitVec.ofNat 16 r.i))
      (.mem L.tb ((L.t + 2 * r.j : Nat) : Int)) 2).run m = .ok ((), m1) := by
    rw [e1]; exact run_store16 h.mem.treg (by omega) (by omega) (by omega)
  have first : Goes E 1 (l3787 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i)) m
      (if r.j % 2 = 0 then
        l3815 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i) (BitVec.ofNat 32 tmp)
      else l3832 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i) (BitVec.ofNat 32 tmp)) m1 := by
    refine Goes.step ?_
    rw [step_l3787]
    simp only [bb3787, run_bind, g3160, l16, ix, gll, lll, Bits.setWidth_ofBitVec, g3168, l4,
      half, ixh, gl m h.mem.lreg, l80, sl, Bits.and_ofBitVec, shl2_and4, sh0, and0, s16,
      Bits.or_ofBitVec, val, low16 r.i (by omega), st1, and1_ofNat, parity_eq, Bits.run_branch,
      ok_bind]
    by_cases hpar : r.j % 2 = 0
    · simp [hpar, run_pure, Bits.phi]
      rfl
    · simp [hpar, run_pure, Bits.phi]
      rfl
  have second : Goes E 1
      (if r.j % 2 = 0 then
        l3815 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i) (BitVec.ofNat 32 tmp)
      else l3832 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 r.i) (BitVec.ofNat 32 tmp)) m1
      (l3851 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 tmp)) m2 := by
    have g3168a : (gep L.dp [3168]).run m1 = .ok (.mem L.db ((L.d + 3168 : Nat) : Int), m1) :=
      gep_field h1.dreg 3168 (by omega)
    have l4a : (loadPtr (.mem L.db ((L.d + 3168 : Nat) : Int)) 8).run m1 =
        .ok (.mem L.lb (L.l : Int), m1) := run_loadPtr' h1.dreg rfl h1.l4p (by omega)
    have sh16 : (ashr (Bits.ofBitVec (BitVec.ofNat 32 r.i))
        (Bits.ofBitVec (16 : BitVec 32))).run m1 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (r.i / 65536)), m1) := by
      rw [run_ashr (by decide), show (16 : BitVec 32).toNat = 16 from rfl,
        sshr_ofNat r.i 16 (by omega)]
      rfl
    by_cases hpar : r.j % 2 = 0
    · rw [if_pos hpar]
      have es : setNib r.j a (BitVec.ofNat 32 (r.i / 65536)) =
          setEven a (BitVec.ofNat 32 (r.i / 65536)) := by simp [setNib, hpar]
      have st : (store (((a.setWidth 32 &&& Bits.ofBitVec (240 : BitVec 32)) |||
          Bits.ofBitVec (BitVec.ofNat 32 (r.i / 65536))).setWidth 8)
          (.mem L.lb ((L.l + r.j / 2 : Nat) : Int)) 1).run m1 = .ok ((), m2) := by
        rw [e2, es]
        exact run_store_nib h1.lreg rfl (by omega) (by omega)
      refine Goes.step ?_
      rw [step_l3815]
      simp only [bb3815, run_bind, g3168a, l4a, half, ixh, gl m1 h1.lreg, l81, sh16, st, ok_bind,
        run_pure, Bits.phi]
    · rw [if_neg hpar]
      have es : setNib r.j a (BitVec.ofNat 32 (r.i / 65536)) =
          setOdd a (BitVec.ofNat 32 (r.i / 65536)) := by simp [setNib, hpar]
      have s4 : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 (r.i / 65536)))
          (Bits.ofBitVec (4 : BitVec 32))).run m1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (r.i / 65536) <<< 4), m1) := by
        rw [run_shl (by decide)]; rfl
      have st : (store (((a.setWidth 32 &&& Bits.ofBitVec (15 : BitVec 32)) |||
          Bits.ofBitVec (BitVec.ofNat 32 (r.i / 65536) <<< 4)).setWidth 8)
          (.mem L.lb ((L.l + r.j / 2 : Nat) : Int)) 1).run m1 = .ok ((), m2) := by
        rw [e2, es]
        exact run_store_nib h1.lreg rfl (by omega) (by omega)
      refine Goes.step ?_
      rw [step_l3832]
      simp only [bb3832, run_bind, g3168a, l4a, half, ixh, gl m1 h1.lreg, l81, sh16, s4, st,
        ok_bind, run_pure, Bits.phi]
  have third : Goes E 1 (l3851 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 tmp)) m2
      (if r.j = p then l3855 L x (BitVec.ofNat 32 r.j) (BitVec.ofNat 32 tmp)
      else l3787 L x (BitVec.ofNat 32 tmp) (BitVec.ofNat 32 r.j)) m2 := by
    have g56 : (gep L.dp [56]).run m2 = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m2) :=
      gep_field h2.dreg 56 (by omega)
    have l56 : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m2 =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m2) := run_load32 h2.dreg rfl h2.orig (by omega)
    have c : Bits.ne (Bits.ofBitVec (BitVec.ofNat 32 r.j)) (Bits.ofBitVec (BitVec.ofNat 32 p)) =
        Bits.ofBool (decide (r.j ≠ p)) := by
      rw [Bits.ne_ofBitVec]
      congr 1
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
      refine not_congr ⟨fun e => ?_, fun e => e ▸ rfl⟩
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
    refine Goes.step ?_
    rw [step_l3851]
    simp only [bb3851, run_bind, g56, l56, c, Bits.run_branch, ok_bind]
    by_cases e : r.j = p
    · simp [e, run_pure, Bits.phi]
      rfl
    · simp [e, run_pure, Bits.phi]
      rfl
  refine ⟨m2, first.trans (second.trans third), F2, h2, ?_, ?_, ?_, ?_⟩
  · refine ll2.congr fun z hz => ?_
    rw [rll, set!_get _ _ _ _ (by rw [h.size]; exact hz)]
  · rw [rll]
    simp [h.size]
  · rw [ri]; exact hj
  · rw [rj]; exact htmp'

end Bzip2.Bridge.Fn.BZ2_decompress
