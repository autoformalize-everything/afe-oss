import fn.BZ2_decompress.OutputSmallRev

/-!
# Small mode: the first byte, and small mode whole

`decompress.c:553-561` on the lifted blocks, from `bb3855` to the common exit, with
`BZ_GET_SMALL` (`bzlib_private.h:477-481`), and `run_small`: `decompress.c:533-561`.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2 Bzip2.Bridge Bzip2.Oracle.Decompress.Block
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes slt_ofNat32 sle_ofNat32)
open Bzip2.Proofs.Bwt.Links (cum cumArr countAt cftab_eq_cum)

/-- What `BZ2_indexIntoF` returns over `cftab` is the bucket that holds `i`. -/
theorem index_result (blk : List UInt8) (i r : Nat) (hi : i < blk.length) (hr : r < 256)
    (lo : 0 < r → cum blk r ≤ i) (up : r < 255 → i < cum blk (r + 1)) :
    r = indexIntoF (cumArr blk) i := by
  have lo' : cum blk r ≤ i := by
    rcases Nat.eq_zero_or_pos r with e | e
    · rw [e, cum_zero]; omega
    · exact lo e
  have up' : i < cum blk (r + 1) := by
    rcases Nat.lt_or_ge r 255 with e | e
    · exact up e
    · rw [show r + 1 = 256 by omega, cum_256]; exact hi
  have b := slot_bucket blk (Spec.Bwt.next blk i) (Bzip2.Proofs.Bwt.Slots.next_lt blk (by omega) i)
  rw [Bzip2.Proofs.Bwt.Slots.slot_next blk i hi] at b
  rw [indexIntoF_cumArr blk i hi]
  exact cum_bucket_unique blk lo' up' b.1 b.2

/-- The call of `decompress.c:555` (inside `BZ_GET_SMALL`). -/
theorem run_call_index (E : Env) (hc : Callees E) (L : Layout) (nb p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (m : Mem) (hm : SmallMem L nb p bs rnd blk m) (hroom : StackRoom E m 0)
    (hnb : blk.length = nb) (hL : nb ≤ 900000) (i : Nat) (hi : i < nb) :
    (E.call "BZ2_indexIntoF" [.int 32 (Bits.ofBitVec (BitVec.ofNat 32 i)),
        .ptr (.mem L.db ((L.d + 1096 : Nat) : Int))] >>= Val.asInt 32).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (indexIntoF (cumArr blk) i)), m) := by
  obtain ⟨obj, hb, hl, _, hs⟩ := hm.dreg
  have word : ∀ j < 257, decode 32 (readBytes obj.bytes (L.d + 1096 + 4 * j) 4) =
      some (BitVec.ofNat 32 (cum blk j)) := by
    intro j hj
    obtain ⟨obj', hb', _, hr⟩ := (hm.cftab j hj).bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    rw [enc32_length] at hr
    rw [hr]
    exact Fn.BZ2_hbCreateDecodeTables.decode_encode32 _
  have hd := hm.dalign
  have at' : Fn.BZ2_indexIntoF.CftabAt m L.db (L.d + 1096) obj :=
    ⟨hb, hl, by omega, by omega, fun j _ hj => ⟨_, word j (by omega)⟩⟩
  obtain ⟨r, hr, run, lo, up⟩ := hc.indexIntoF m (BitVec.ofNat 32 i) L.db (L.d + 1096) obj hroom at'
  have cl : ∀ j, cum blk j < 2 ^ 31 := fun j => by
    have := Bzip2.Proofs.Bwt.Links.cum_le blk j
    omega
  have e : r = indexIntoF (cumArr blk) i := by
    refine index_result blk i r (by omega) hr (fun h => ?_) (fun h => ?_)
    · have := lo h _ (word r (by omega))
      rw [sle_ofNat32 _ _ (cl r) (by omega)] at this
      exact of_decide_eq_true this
    · have := up h _ (word (r + 1) (by omega))
      rw [slt_ofNat32 _ _ (by omega) (cl _)] at this
      exact of_decide_eq_true this
  rw [run_bind, run, ← e]
  rfl

/-- What `BZ_GET_SMALL` writes: `tPos`, `k0` and `nblock_used`. -/
def GetW (L : Layout) : Nat → Nat → Prop := fun b k =>
  b = L.db ∧ (L.d + 60 ≤ k ∧ k < L.d + 68 ∨ L.d + 1092 ≤ k ∧ k < L.d + 1096)

theorem GetW_SmallW (L : Layout) (nb : Nat) : ∀ b k, GetW L b k → SmallW L nb b k := by
  intro b k ⟨h, c⟩
  exact Or.inl ⟨h, by omega⟩

/-- The instructions of one `BZ_GET_SMALL(k0)` with `nblock_used++`, which `bb3873` and `bb3948`
share, run one by one. -/
theorem get_small (E : Env) (hc : Callees E) (L : Layout) (nb p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (f : Nat → Nat) (m : Mem) (hm : SmallMem L nb p bs rnd blk m)
    (hll : LLT L nb f m) (hroom : StackRoom E m 0) (hnb : blk.length = nb) (hL : nb ≤ 900000)
    (hp : p < nb) (htp : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)))
    (hu : At m L.db (L.d + 1092) (encode 32 (0 : BitVec 32))) :
    ∃ n1 n2 n3 : Mem, ∃ a : Bits 8, ∃ r : Bits 32,
      let k := indexIntoF (cumArr blk) p
      let q := f p
      ((gep L.dp [60]).run m = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m) ∧
        (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) ∧
        (gep L.dp [1096]).run m = .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) ∧
        (gep (.mem L.db ((L.d + 1096 : Nat) : Int)) []).run m =
          .ok (.mem L.db ((L.d + 1096 : Nat) : Int), m) ∧
        (E.call "BZ2_indexIntoF" [.int 32 (Bits.ofBitVec (BitVec.ofNat 32 p)),
          .ptr (.mem L.db ((L.d + 1096 : Nat) : Int))] >>= Val.asInt 32).run m =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 k), m) ∧
        (gep L.dp [64]).run m = .ok (.mem L.db ((L.d + 64 : Nat) : Int), m) ∧
        (store (Bits.ofBitVec (BitVec.ofNat 32 k)) (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m =
          .ok ((), n1)) ∧
      ((gep L.dp [3160]).run n1 = .ok (.mem L.db ((L.d + 3160 : Nat) : Int), n1) ∧
        (loadPtr (.mem L.db ((L.d + 3160 : Nat) : Int)) 8).run n1 =
          .ok (.mem L.tb (L.t : Int), n1) ∧
        (gep L.dp [60]).run n1 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), n1) ∧
        (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run n1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 p), n1) ∧
        ((Bits.ofBitVec (BitVec.ofNat 32 p)).setWidth 64).index.run n1 = .ok ((p : Int), n1) ∧
        (gep (.mem L.tb (L.t : Int)) [(p : Int) * 2]).run n1 =
          .ok (.mem L.tb ((L.t + 2 * p : Nat) : Int), n1) ∧
        (load 16 (.mem L.tb ((L.t + 2 * p : Nat) : Int)) 2).run n1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 16 q), n1) ∧
        (gep L.dp [3168]).run n1 = .ok (.mem L.db ((L.d + 3168 : Nat) : Int), n1) ∧
        (loadPtr (.mem L.db ((L.d + 3168 : Nat) : Int)) 8).run n1 =
          .ok (.mem L.lb (L.l : Int), n1) ∧
        (lshr (Bits.ofBitVec (BitVec.ofNat 32 p)) (Bits.ofBitVec (1 : BitVec 32))).run n1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (p / 2)), n1) ∧
        ((Bits.ofBitVec (BitVec.ofNat 32 (p / 2))).setWidth 64).index.run n1 =
          .ok (((p / 2 : Nat)) , n1) ∧
        (gep (.mem L.lb (L.l : Int)) [((p / 2 : Nat) : Int)]).run n1 =
          .ok (.mem L.lb ((L.l + p / 2 : Nat) : Int), n1) ∧
        (load 8 (.mem L.lb ((L.l + p / 2 : Nat) : Int)) 1).run n1 = .ok (a, n1) ∧
        (shl false false (Bits.ofBitVec (BitVec.ofNat 32 p))
          (Bits.ofBitVec (2 : BitVec 32))).run n1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 p <<< 2), n1) ∧
        (lshr (a.setWidth 32) (Bits.ofBitVec (BitVec.ofNat 32 (4 * (p % 2))))).run n1 =
          .ok (r, n1) ∧
        r &&& Bits.ofBitVec (15 : BitVec 32) =
          Bits.ofBitVec (BitVec.ofNat 32 (q / 65536)) ∧
        (shl false false (Bits.ofBitVec (BitVec.ofNat 32 (q / 65536)))
          (Bits.ofBitVec (16 : BitVec 32))).run n1 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 (q / 65536) <<< 16), n1) ∧
        (store (Bits.ofBitVec (BitVec.ofNat 32 q)) (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run n1 =
          .ok ((), n2)) ∧
      ((gep L.dp [1092]).run n2 = .ok (.mem L.db ((L.d + 1092 : Nat) : Int), n2) ∧
        (load 32 (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run n2 =
          .ok (Bits.ofBitVec (BitVec.ofNat 32 0), n2) ∧
        (store (Bits.ofBitVec (BitVec.ofNat 32 (0 + 1)))
          (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run n2 = .ok ((), n3)) ∧
      (Frame (GetW L) m n3 ∧ At n3 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 q)) ∧
        At n3 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k)) ∧
        At n3 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1)) ∧ LLT L nb f n3) := by
  have hD := hm.dreg
  have hd := hm.dalign
  have hta := hm.talign
  have dt := hm.tapart
  have dl := hm.lapart
  unfold Disj at dt dl
  set k := indexIntoF (cumArr blk) p with hk
  set q := f p with hq
  have hqlt : q < nb := hll.lt p hp
  obtain ⟨n1, e1⟩ : ∃ z, z = putBytes m L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 k)) :=
    ⟨_, rfl⟩
  obtain ⟨n2, e2⟩ : ∃ z, z = putBytes n1 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 q)) :=
    ⟨_, rfl⟩
  obtain ⟨n3, e3⟩ : ∃ z, z = putBytes n2 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1)) :=
    ⟨_, rfl⟩
  have F1 : Frame (GetW L) m n1 := (Frame.refl _ _).put_eq e1 fun z a c => by
    rw [enc32_length] at c
    exact ⟨rfl, by omega⟩
  have F2 : Frame (GetW L) m n2 := F1.put_eq e2 fun z a c => by
    rw [enc32_length] at c
    exact ⟨rfl, by omega⟩
  have F3 : Frame (GetW L) m n3 := F2.put_eq e3 fun z a c => by
    rw [enc32_length] at c
    exact ⟨rfl, by omega⟩
  have m1 := hm.frame (F1.mono (GetW_SmallW L nb))
  have m2 := hm.frame (F2.mono (GetW_SmallW L nb))
  have keepLL : ∀ (z : Mem) (o : Nat) (v : BitVec 32), LLT L nb f z → L.d ≤ o →
      o + 4 ≤ L.d + 64144 → LLT L nb f (putBytes z L.db o (encode 32 v)) := by
    intro z o v h h0 h1
    refine h.put_out ?_ ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have ll1 : LLT L nb f n1 := e1 ▸ keepLL _ _ _ hll (by omega) (by omega)
  have ll2 : LLT L nb f n2 := e2 ▸ keepLL _ _ _ ll1 (by omega) (by omega)
  have ll3 : LLT L nb f n3 := e3 ▸ keepLL _ _ _ ll2 (by omega) (by omega)
  have htp1 : At n1 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)) :=
    htp.put_eq e1 (by simp only [Disj, enc32_length]; omega)
  have hu2 : At n2 L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 0)) := by
    refine (hu.put_eq e1 ?_).put_eq e2 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  obtain ⟨a, r, l8, sh, hand⟩ := ll_nibble m1 ll1 hL p hp
  rw [← hq] at hand
  refine ⟨n1, n2, n3, a, r, ?_, ?_, ?_, F3, ?_, ?_, ?_, ll3⟩
  · refine ⟨gep_field hD 60 (by omega), run_load32 hD rfl htp (by omega),
      gep_field hD 1096 (by omega), run_gep0 hD (by omega) (by omega),
      run_call_index E hc L nb p bs rnd blk m hm hroom hnb hL p hp, gep_field hD 64 (by omega), ?_⟩
    rw [e1]; exact run_store32 hD rfl (by omega) (by omega) (by omega)
  · refine ⟨gep_field m1.dreg 3160 (by omega), run_loadPtr' m1.dreg rfl m1.l16p (by omega),
      gep_field m1.dreg 60 (by omega), run_load32 m1.dreg rfl htp1 (by omega),
      index_zext p (by omega), gep_elem (w := 2) m1.treg (by omega) (by omega) (by omega),
      run_load16 m1.treg (ll1.lo p hp) (by omega), gep_field m1.dreg 3168 (by omega),
      run_loadPtr' m1.dreg rfl m1.l4p (by omega), ?_, index_zext (p / 2) (by omega), ?_, l8, ?_,
      sh, hand, ?_, ?_⟩
    · rw [run_lshr (by decide), show (1 : BitVec 32).toNat = 1 from rfl]
      refine congrArg (fun z => Except.ok (Bits.ofBitVec z, n1)) ?_
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow]
      omega
    · have := run_gep1 (z := (L.l : Int)) m1.lreg ((p / 2 : Nat) : Int) (by omega) (by omega)
        (by omega) (by omega)
      rwa [← Nat.cast_add] at this
    · rw [run_shl (by decide)]; rfl
    · rw [run_shl (by decide)]; rfl
    · rw [e2]; exact run_store32 m1.dreg rfl (by omega) (by omega) (by omega)
  · refine ⟨gep_field m2.dreg 1092 (by omega), run_load32 m2.dreg rfl hu2 (by omega), ?_⟩
    rw [e3]; exact run_store32 m2.dreg rfl (by omega) (by omega) (by omega)
  · refine (at_put_eq e2 (m1.dreg.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e3 ?_
    simp only [Disj, enc32_length]
    omega
  · refine ((at_put_eq e1 (hD.sub (o' := L.d + 64) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e2 ?_).put_eq e3 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · exact at_put_eq e3 (m2.dreg.sub (o' := L.d + 1092) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])

/-- The first byte on a plain block, from `bb3940`. -/
theorem run_small_plain (E : Env) (hc : Callees E) (L : Layout) (x : Locals) (m : Mem)
    (nb p bs : Nat) (rnd : Bool) (blk : List UInt8) (f : Nat → Nat)
    (hm : SmallMem L nb p bs rnd blk m) (hll : LLT L nb f m) (hroom : StackRoom E m 0)
    (hnb : blk.length = nb) (hL : nb ≤ 900000) (hbs : bs ≤ 9) (hcap : nb ≤ 100000 * bs)
    (hp : p < nb) (htp : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)))
    (hu : At m L.db (L.d + 1092) (encode 32 (0 : BitVec 32))) (i j : Bits 32) :
    ∃ m', Goes E 2 (l3940 L x i j) m (exitBlock L { x with j := j, i := i } 0) m' ∧
      Frame (GetW L) m m' ∧ At m' L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 (f p))) ∧
      At m' L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 (indexIntoF (cumArr blk) p))) ∧
      At m' L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1)) ∧ LLT L nb f m' := by
  have hD := hm.dreg
  have hd := hm.dalign
  have g60 : (gep L.dp [60]).run m = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m) :=
    gep_field hD 60 (by omega)
  have l60 : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) := run_load32 hD rfl htp (by omega)
  have g40 : (gep L.dp [40]).run m = .ok (.mem L.db ((L.d + 40 : Nat) : Int), m) :=
    gep_field hD 40 (by omega)
  have l40 : (load 32 (.mem L.db ((L.d + 40 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 bs), m) := run_load32 hD rfl hm.bs (by omega)
  have mu : (mul false false (Bits.ofBitVec (100000 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 bs))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)), m) := by
    rw [run_mul (by simp) (by simp), show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl,
      ← BitVec.ofNat_mul]
  have cu : Bits.ule (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)))
      (Bits.ofBitVec (BitVec.ofNat 32 p)) = Bits.ofBool false := by
    rw [Bits.ule_ofBitVec]
    congr 1
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have first : Goes E 1 (l3940 L x i j) m (l3948 L x i j) m := by
    refine Goes.step ?_
    rw [step_l3940]
    simp only [bb3940, run_bind, g60, l60, g40, l40, mu, ok_bind, cu, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  obtain ⟨n1, n2, n3, a, r, ⟨a1, a2, a3, a4, a5, a6, a7⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩,
    ⟨c1, c2, c3⟩, F, t, k, u, ll⟩ :=
    get_small E hc L nb p bs rnd blk f m hm hll hroom hnb hL hp htp hu
  have hq : f p < 2 ^ 20 := by have := hll.lt p hp; omega
  rw [Bits.setWidth_ofBitVec] at b5 b11
  have second : Goes E 1 (l3948 L x i j) m (exitBlock L { x with j := j, i := i } 0) n3 := by
    refine Goes.step ?_
    rw [step_l3948]
    simp only [bb3948, run_bind, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      b10, b11, b12, b13, Bits.setWidth_ofBitVec, b14, Bits.and_ofBitVec, shl2_and4, b15, b16,
      b17, Bits.or_ofBitVec, get_ll_value (f p) hq, b18, c1, c2, run_inc 0 (by omega), c3,
      ok_bind, run_pure, Bits.phi]
    rfl
  exact ⟨n3, first.trans second, F, t, k, u, ll⟩

/-- The first byte on a randomised block, from `bb3863`: the mask starts with `BZ2_rNums[0]`, and
`k0` is not flipped, the countdown being 618. -/
theorem run_small_rand (E : Env) (hc : Callees E) (L : Layout) (x : Locals) (m : Mem)
    (W : Nat → Nat → Prop) (nb p bs : Nat) (rnd : Bool) (blk : List UInt8) (f : Nat → Nat)
    (hW : ∀ b k, SmallW L nb b k → W b k) (hr : RandHead E W m)
    (hm : SmallMem L nb p bs rnd blk m) (hll : LLT L nb f m) (hroom : StackRoom E m 0)
    (hnb : blk.length = nb) (hL : nb ≤ 900000) (hbs : bs ≤ 9) (hcap : nb ≤ 100000 * bs)
    (hp : p < nb) (htp : At m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)))
    (hu : At m L.db (L.d + 1092) (encode 32 (0 : BitVec 32))) (i j : Bits 32) :
    ∃ m', Goes E 4 (l3863 L x i j) m (exitBlock L { x with j := j, i := i } 0) m' ∧
      Frame (SmallW L nb) m m' ∧ At m' L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 (f p))) ∧
      At m' L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 (indexIntoF (cumArr blk) p))) ∧
      At m' L.db (L.d + 1092) (encode 32 (BitVec.ofNat 32 1)) ∧ LLT L nb f m' ∧
      At m' L.db (L.d + 24) (encode 32 (BitVec.ofNat 32 618)) ∧
      At m' L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 1)) := by
  have hD := hm.dreg
  have hd := hm.dalign
  have dt := hm.tapart
  have dl := hm.lapart
  unfold Disj at dt dl
  have first_small : ∀ b k, FirstW L b k → SmallW L nb b k := fun _ _ c => Or.inl c
  have keepLL : ∀ (z : Mem) (o : Nat) (v : BitVec 32), LLT L nb f z → L.d ≤ o →
      o + 4 ≤ L.d + 64144 → LLT L nb f (putBytes z L.db o (encode 32 v)) := by
    intro z o v h h0 h1
    refine h.put_out ?_ ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  -- the two zeroes
  obtain ⟨m1, e1⟩ : ∃ z, z = putBytes m L.db (L.d + 24) (encode 32 (0 : BitVec 32)) := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ z, z = putBytes m1 L.db (L.d + 28) (encode 32 (0 : BitVec 32)) := ⟨_, rfl⟩
  have F1 : Frame (SmallW L nb) m m1 := (Frame.refl _ _).put_eq e1 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have F2 : Frame (SmallW L nb) m m2 := F1.put_eq e2 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have h1 := hm.frame F1
  have h2 := hm.frame F2
  have ll1 : LLT L nb f m1 := e1 ▸ keepLL _ _ _ hll (by omega) (by omega)
  have ll2 : LLT L nb f m2 := e2 ▸ keepLL _ _ _ ll1 (by omega) (by omega)
  have htp2 : At m2 L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)) := by
    refine (htp.put_eq e1 ?_).put_eq e2 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have hu2 : At m2 L.db (L.d + 1092) (encode 32 (0 : BitVec 32)) := by
    refine (hu.put_eq e1 ?_).put_eq e2 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have g24 : (gep L.dp [24]).run m = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m) :=
    gep_field hD 24 (by omega)
  have s24 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m =
      .ok ((), m1) := by
    rw [e1]; exact run_store32 hD rfl (by omega) (by omega) (by omega)
  have g28 : (gep L.dp [28]).run m1 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m1) :=
    gep_field h1.dreg 28 (by omega)
  have s28 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m1 =
      .ok ((), m2) := by
    rw [e2]; exact run_store32 h1.dreg rfl (by omega) (by omega) (by omega)
  have g60 : (gep L.dp [60]).run m2 = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m2) :=
    gep_field h2.dreg 60 (by omega)
  have l60 : (load 32 (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m2) := run_load32 h2.dreg rfl htp2 (by omega)
  have g40 : (gep L.dp [40]).run m2 = .ok (.mem L.db ((L.d + 40 : Nat) : Int), m2) :=
    gep_field h2.dreg 40 (by omega)
  have l40 : (load 32 (.mem L.db ((L.d + 40 : Nat) : Int)) 8).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 bs), m2) := run_load32 h2.dreg rfl h2.bs (by omega)
  have mu : (mul false false (Bits.ofBitVec (100000 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofNat 32 bs))).run m2 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)), m2) := by
    rw [run_mul (by simp) (by simp), show (100000 : BitVec 32) = BitVec.ofNat 32 100000 from rfl,
      ← BitVec.ofNat_mul]
  have cu : Bits.ule (Bits.ofBitVec (BitVec.ofNat 32 (100000 * bs)))
      (Bits.ofBitVec (BitVec.ofNat 32 p)) = Bits.ofBool false := by
    rw [Bits.ule_ofBitVec]
    congr 1
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have first : Goes E 1 (l3863 L x i j) m (l3873 L x i j) m2 := by
    refine Goes.step ?_
    rw [step_l3863]
    simp only [bb3863, run_bind, g24, s24, g28, s28, g60, l60, g40, l40, mu, ok_bind, cu,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.phi]
  -- `BZ_GET_SMALL`
  obtain ⟨n1, n2, n3, a, r, ⟨a1, a2, a3, a4, a5, a6, a7⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩,
    ⟨c1, c2, c3⟩, F, t, k, u, ll3⟩ :=
    get_small E hc L nb p bs rnd blk f m2 h2 ll2 (F2.stackRoom hroom) hnb hL hp htp2 hu2
  have hq : f p < 2 ^ 20 := by have := hll.lt p hp; omega
  rw [Bits.setWidth_ofBitVec] at b5 b11
  have F3 : Frame (SmallW L nb) m n3 := F2.trans (F.mono (GetW_SmallW L nb))
  have h3 := hm.frame F3
  have z24 : At n3 L.db (L.d + 24) (encode 32 (0 : BitVec 32)) := by
    have z : At m2 L.db (L.d + 24) (encode 32 (0 : BitVec 32)) :=
      (at_put_eq e1 (hD.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length])).put_eq e2 (by simp only [Disj, enc32_length]; omega)
    refine F.at_ z fun y h1 h2 c => ?_
    rw [enc32_length] at h2
    obtain ⟨-, c⟩ := c
    omega
  have z28 : At n3 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 0)) := by
    have z : At m2 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 0)) :=
      at_put_eq e2 (h1.dreg.sub (o' := L.d + 28) (n' := 4) (by omega) (by omega))
        (by rw [enc32_length])
    refine F.at_ z fun y h1 h2 c => ?_
    rw [enc32_length] at h2
    obtain ⟨-, c⟩ := c
    omega
  have g24a : (gep L.dp [24]).run n3 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), n3) :=
    gep_field h3.dreg 24 (by omega)
  have l24a : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run n3 =
      .ok (Bits.ofBitVec (0 : BitVec 32), n3) := run_load32 h3.dreg rfl z24 (by omega)
  have cz : Bits.eq (Bits.ofBitVec (0 : BitVec 32)) (Bits.ofBitVec (0 : BitVec 32)) =
      Bits.ofBool true := by
    rw [Bits.eq_ofBitVec]; rfl
  have second : Goes E 1 (l3873 L x i j) m2 (l3912 L x i j) n3 := by
    refine Goes.step ?_
    rw [step_l3873]
    simp only [bb3873, run_bind, a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9,
      b10, b11, b12, b13, Bits.setWidth_ofBitVec, b14, Bits.and_ofBitVec, shl2_and4, b15, b16,
      b17, Bits.or_ofBitVec, get_ll_value (f p) hq, b18, c1, c2, run_inc 0 (by omega), c3,
      g24a, l24a, cz, Bits.run_branch, ok_bind, ↓reduceIte, run_pure, Bits.phi]
  -- `BZ_RAND_UPD_MASK`
  have hr3 : RandHead E W n3 := hr.frame F3 hW
  obtain ⟨rb, ro, obj, hg, hra, hrb, hrl, hrat, hrd⟩ := hr3.table
  have g28a : (gep L.dp [28]).run n3 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), n3) :=
    gep_field h3.dreg 28 (by omega)
  have l28a : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run n3 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), n3) := run_load32 h3.dreg rfl z28 (by omega)
  have ix0 := index_sext (m := n3) 0 (by omega)
  have hsz : ro + 4 ≤ obj.bytes.size := by
    obtain ⟨obj', hb', hs, _⟩ := hrat.bytes
    rw [hrb, Option.some.injEq] at hb'
    subst hb'
    rwa [enc32_length] at hs
  have gr : (gep (E.glob "BZ2_rNums") [((0 : Nat) : Int) * 4]).run n3 =
      .ok (.mem rb (ro : Int), n3) := by
    rw [hg]
    have := run_gep (o := (ro : Int)) (ds := [((0 : Nat) : Int) * 4]) hrb hrl (by
      simp only [inbounds, Nat.cast_zero, zero_mul, add_zero, Bool.and_eq_true, decide_eq_true_eq,
        and_true]
      omega)
    simpa using this
  have lr : (load 32 (.mem rb (ro : Int)) 4).run n3 =
      .ok (Bits.ofBitVec (619 : BitVec 32), n3) := by
    obtain ⟨obj', hb', hs, hrd'⟩ := hrat.bytes
    rw [hrb, Option.some.injEq] at hb'
    subst hb'
    rw [enc32_length] at hs hrd'
    refine run_load hrb hrl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hrd']
    exact Fn.BZ2_hbCreateDecodeTables.decode_encode32 _
  obtain ⟨m4, e4⟩ : ∃ z, z = putBytes n3 L.db (L.d + 24) (encode 32 (619 : BitVec 32)) := ⟨_, rfl⟩
  obtain ⟨m5, e5⟩ : ∃ z, z = putBytes m4 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 1)) :=
    ⟨_, rfl⟩
  obtain ⟨m6, e6⟩ : ∃ z, z = putBytes m5 L.db (L.d + 24) (encode 32 (BitVec.ofNat 32 618)) :=
    ⟨_, rfl⟩
  obtain ⟨m7, e7⟩ : ∃ z, z = putBytes m6 L.db (L.d + 64)
      (encode 32 (BitVec.ofNat 32 (indexIntoF (cumArr blk) p))) := ⟨_, rfl⟩
  have F4 : Frame (SmallW L nb) m m4 := F3.put_eq e4 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have F5 : Frame (SmallW L nb) m m5 := F4.put_eq e5 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have F6 : Frame (SmallW L nb) m m6 := F5.put_eq e6 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have F7 : Frame (SmallW L nb) m m7 := F6.put_eq e7 fun z a c => by
    rw [enc32_length] at c
    exact first_small _ _ ⟨rfl, by omega⟩
  have h4 := hm.frame F4
  have h5 := hm.frame F5
  have h6 := hm.frame F6
  have s7 : (store (Bits.ofBitVec (619 : BitVec 32)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run
      n3 = .ok ((), m4) := by
    rw [e4]; exact run_store32 h3.dreg rfl (by omega) (by omega) (by omega)
  have g28b : (gep L.dp [28]).run m4 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m4) :=
    gep_field h4.dreg 28 (by omega)
  have l28b : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m4 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), m4) :=
    run_load32 h4.dreg rfl (z28.put_eq e4 (by simp only [Disj, enc32_length]; omega)) (by omega)
  have s8 : (store (Bits.ofBitVec (BitVec.ofNat 32 (0 + 1)))
      (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m4 = .ok ((), m5) := by
    rw [e5]; exact run_store32 h4.dreg rfl (by omega) (by omega) (by omega)
  have g28c : (gep L.dp [28]).run m5 = .ok (.mem L.db ((L.d + 28 : Nat) : Int), m5) :=
    gep_field h5.dreg 28 (by omega)
  have a28 : At m5 L.db (L.d + 28) (encode 32 (BitVec.ofNat 32 1)) :=
    at_put_eq e5 (h4.dreg.sub (o' := L.d + 28) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  have l28c : (load 32 (.mem L.db ((L.d + 28 : Nat) : Int)) 4).run m5 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 1), m5) := run_load32 h5.dreg rfl a28 (by omega)
  have cw : Bits.eq (Bits.ofBitVec (BitVec.ofNat 32 1)) (Bits.ofBitVec (512 : BitVec 32)) =
      Bits.ofBool false := by
    rw [Bits.eq_ofBitVec]; rfl
  have third : Goes E 1 (l3912 L x i j) n3 (l3928 L x i j) m5 := by
    refine Goes.step ?_
    rw [step_l3912]
    simp only [bb3912, run_bind, g28a, l28a, ix0, gr, lr, g24a, s7, g28b, l28b,
      run_inc 0 (by omega), s8, g28c, l28c, cw, Bits.run_branch, ok_bind, Bool.false_eq_true,
      ↓reduceIte, run_pure, Bits.phi]
  have g24b : (gep L.dp [24]).run m5 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m5) :=
    gep_field h5.dreg 24 (by omega)
  have a619 : At m5 L.db (L.d + 24) (encode 32 (619 : BitVec 32)) :=
    (at_put_eq e4 (h3.dreg.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e5 (by simp only [Disj, enc32_length]; omega)
  have l24b : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m5 =
      .ok (Bits.ofBitVec (619 : BitVec 32), m5) := run_load32 h5.dreg rfl a619 (by omega)
  have dec : (add true false (Bits.ofBitVec (619 : BitVec 32))
      (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run m5 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 618), m5) := by
    rw [run_add (by decide) (by simp)]
    rfl
  have s9 : (store (Bits.ofBitVec (BitVec.ofNat 32 618)) (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run
      m5 = .ok ((), m6) := by
    rw [e6]; exact run_store32 h5.dreg rfl (by omega) (by omega) (by omega)
  have g24c : (gep L.dp [24]).run m6 = .ok (.mem L.db ((L.d + 24 : Nat) : Int), m6) :=
    gep_field h6.dreg 24 (by omega)
  have a618 : At m6 L.db (L.d + 24) (encode 32 (BitVec.ofNat 32 618)) :=
    at_put_eq e6 (h5.dreg.sub (o' := L.d + 24) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  have l24c : (load 32 (.mem L.db ((L.d + 24 : Nat) : Int)) 8).run m6 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 618), m6) := run_load32 h6.dreg rfl a618 (by omega)
  have c1' : Bits.eq (Bits.ofBitVec (BitVec.ofNat 32 618)) (Bits.ofBitVec (1 : BitVec 32)) =
      Bits.ofBool false := by
    rw [Bits.eq_ofBitVec]; rfl
  have sel : (Bits.select (Bits.ofBool false) (Bits.ofBitVec (1 : BitVec 32))
      (Bits.ofBitVec (0 : BitVec 32))).run m6 = .ok (Bits.ofBitVec (0 : BitVec 32), m6) :=
    Bits.run_select false _ _ m6
  have g64a : (gep L.dp [64]).run m6 = .ok (.mem L.db ((L.d + 64 : Nat) : Int), m6) :=
    gep_field h6.dreg 64 (by omega)
  have k6 : At m6 L.db (L.d + 64) (encode 32 (BitVec.ofNat 32 (indexIntoF (cumArr blk) p))) := by
    refine ((k.put_eq e4 ?_).put_eq e5 ?_).put_eq e6 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have l64 : (load 32 (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m6 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (indexIntoF (cumArr blk) p)), m6) :=
    run_load32 h6.dreg rfl k6 (by omega)
  have s10 : (store (Bits.ofBitVec (BitVec.ofNat 32 (indexIntoF (cumArr blk) p) ^^^
      (0 : BitVec 32))) (.mem L.db ((L.d + 64 : Nat) : Int)) 8).run m6 = .ok ((), m7) := by
    rw [show BitVec.ofNat 32 (indexIntoF (cumArr blk) p) ^^^ (0 : BitVec 32) =
      BitVec.ofNat 32 (indexIntoF (cumArr blk) p) from BitVec.xor_zero, e7]
    exact run_store32 h6.dreg rfl (by omega) (by omega) (by omega)
  have fourth : Goes E 1 (l3928 L x i j) m5 (exitBlock L { x with j := j, i := i } 0) m7 := by
    refine Goes.step ?_
    rw [step_l3928]
    simp only [bb3928, run_bind, g24b, l24b, dec, g24a, g24c, s9, l24c, c1', sel, g64a, l64,
      Bits.xor_ofBitVec, s10, ok_bind, run_pure, Bits.phi]
    rfl
  have ll4' : LLT L nb f m4 := e4 ▸ keepLL _ _ _ ll3 (by omega) (by omega)
  have ll5 : LLT L nb f m5 := e5 ▸ keepLL _ _ _ ll4' (by omega) (by omega)
  have ll6 : LLT L nb f m6 := e6 ▸ keepLL _ _ _ ll5 (by omega) (by omega)
  have ll7 : LLT L nb f m7 := e7 ▸ keepLL _ _ _ ll6 (by omega) (by omega)
  refine ⟨m7, first.trans (second.trans (third.trans fourth)), F7, ?_, ?_, ?_, ll7, ?_, ?_⟩
  · refine (((t.put_eq e4 ?_).put_eq e5 ?_).put_eq e6 ?_).put_eq e7 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · exact at_put_eq e7 (h6.dreg.sub (o' := L.d + 64) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])
  · refine (((u.put_eq e4 ?_).put_eq e5 ?_).put_eq e6 ?_).put_eq e7 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  · exact a618.put_eq e7 (by simp only [Disj, enc32_length]; omega)
  · refine (a28.put_eq e6 ?_).put_eq e7 ?_
    all_goals
      simp only [Disj, enc32_length]
      omega

/-! ## Small mode, whole -/

/-- `decompress.c:543-544`, from `bb3765` to the head of the reversal's body. -/
theorem run_rev_start (E : Env) (L : Layout) (x : Locals) (m : Mem) (nb p bs : Nat) (rnd : Bool)
    (blk : List UInt8) (f : Nat → Nat) (hm : SmallMem L nb p bs rnd blk m) (hll : LLT L nb f m)
    (hL : nb ≤ 900000) (hp : p < nb) :
    Goes E 1 (l3765 L x) m (l3787 L x (BitVec.ofNat 32 (f p)) (BitVec.ofNat 32 p)) m := by
  have hD := hm.dreg
  have hd := hm.dalign
  have hta := hm.talign
  have hq : f p < 2 ^ 20 := by have := hll.lt p hp; omega
  obtain ⟨a, r, l8, sh, hand⟩ := ll_nibble hm hll hL p hp
  have g56 : (gep L.dp [56]).run m = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m) :=
    gep_field hD 56 (by omega)
  have l56 : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) := run_load32 hD rfl hm.orig (by omega)
  have g3160 : (gep L.dp [3160]).run m = .ok (.mem L.db ((L.d + 3160 : Nat) : Int), m) :=
    gep_field hD 3160 (by omega)
  have l16 : (loadPtr (.mem L.db ((L.d + 3160 : Nat) : Int)) 8).run m =
      .ok (.mem L.tb (L.t : Int), m) := run_loadPtr' hD rfl hm.l16p (by omega)
  have ix := index_sext (m := m) p (by omega)
  have gll : (gep (.mem L.tb (L.t : Int)) [(p : Int) * 2]).run m =
      .ok (.mem L.tb ((L.t + 2 * p : Nat) : Int), m) :=
    gep_elem (w := 2) hm.treg (by omega) (by omega) (by omega)
  have lll : (load 16 (.mem L.tb ((L.t + 2 * p : Nat) : Int)) 2).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 16 (f p)), m) :=
    run_load16 hm.treg (hll.lo p hp) (by omega)
  have g3168 : (gep L.dp [3168]).run m = .ok (.mem L.db ((L.d + 3168 : Nat) : Int), m) :=
    gep_field hD 3168 (by omega)
  have l4 : (loadPtr (.mem L.db ((L.d + 3168 : Nat) : Int)) 8).run m =
      .ok (.mem L.lb (L.l : Int), m) := run_loadPtr' hD rfl hm.l4p (by omega)
  have half : (ashr (Bits.ofBitVec (BitVec.ofNat 32 p)) (Bits.ofBitVec (1 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (p / 2)), m) := by
    rw [run_ashr (by decide), show (1 : BitVec 32).toNat = 1 from rfl, sshr_ofNat p 1 (by omega)]
    rfl
  have ixh := index_sext (m := m) (p / 2) (by omega)
  have gl : (gep (.mem L.lb (L.l : Int)) [((p / 2 : Nat) : Int)]).run m =
      .ok (.mem L.lb ((L.l + p / 2 : Nat) : Int), m) := by
    have := run_gep1 (z := (L.l : Int)) hm.lreg ((p / 2 : Nat) : Int) (by omega) (by omega)
      (by omega) (by omega)
    rwa [← Nat.cast_add] at this
  have sl : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 p))
      (Bits.ofBitVec (2 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p <<< 2), m) := by
    rw [run_shl (by decide)]; rfl
  have s16 : (shl false false (Bits.ofBitVec (BitVec.ofNat 32 (f p / 65536)))
      (Bits.ofBitVec (16 : BitVec 32))).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (f p / 65536) <<< 16), m) := by
    rw [run_shl (by decide)]; rfl
  refine Goes.step ?_
  rw [step_l3765]
  simp only [bb3765, run_bind, g56, l56, g3160, l16, ix, gll, lll, Bits.setWidth_ofBitVec, g3168,
    l4, half, ixh, gl, l8, sl, Bits.and_ofBitVec, shl2_and4, sh, hand, s16, Bits.or_ofBitVec,
    get_ll_value (f p) hq, ok_bind, run_pure, Bits.phi]

/-- `decompress.c:553` and the test of `bb3855`: `tPos = origPtr`, `nblock_used = 0`. -/
theorem run_first_fields (E : Env) (L : Layout) (x : Locals) (m : Mem) (nb p bs : Nat)
    (rnd : Bool) (blk : List UInt8) (f : Nat → Nat) (hm : SmallMem L nb p bs rnd blk m)
    (hll : LLT L nb f m) (i j : Bits 32) :
    ∃ m', Goes E 1 (l3855 L x i j) m (if rnd then l3863 L x i j else l3940 L x i j) m' ∧
      Frame (FirstW L) m m' ∧ At m' L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)) ∧
      At m' L.db (L.d + 1092) (encode 32 (0 : BitVec 32)) ∧ LLT L nb f m' := by
  have hD := hm.dreg
  have hd := hm.dalign
  have dt := hm.tapart
  have dl := hm.lapart
  unfold Disj at dt dl
  obtain ⟨m1, e1⟩ : ∃ z, z = putBytes m L.db (L.d + 60) (encode 32 (BitVec.ofNat 32 p)) :=
    ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ z, z = putBytes m1 L.db (L.d + 1092) (encode 32 (0 : BitVec 32)) :=
    ⟨_, rfl⟩
  have F1 : Frame (FirstW L) m m1 := (Frame.refl _ _).put_eq e1 fun z a c => by
    rw [enc32_length] at c
    exact ⟨rfl, by omega⟩
  have F2 : Frame (FirstW L) m m2 := F1.put_eq e2 fun z a c => by
    rw [enc32_length] at c
    exact ⟨rfl, by omega⟩
  have h1 := hm.frame (F1.mono fun _ _ c => Or.inl c)
  have h2 := hm.frame (F2.mono fun _ _ c => Or.inl c)
  have g56 : (gep L.dp [56]).run m = .ok (.mem L.db ((L.d + 56 : Nat) : Int), m) :=
    gep_field hD 56 (by omega)
  have l56 : (load 32 (.mem L.db ((L.d + 56 : Nat) : Int)) 8).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 p), m) := run_load32 hD rfl hm.orig (by omega)
  have g60 : (gep L.dp [60]).run m = .ok (.mem L.db ((L.d + 60 : Nat) : Int), m) :=
    gep_field hD 60 (by omega)
  have s60 : (store (Bits.ofBitVec (BitVec.ofNat 32 p)) (.mem L.db ((L.d + 60 : Nat) : Int)) 4).run
      m = .ok ((), m1) := by
    rw [e1]; exact run_store32 hD rfl (by omega) (by omega) (by omega)
  have g92 : (gep L.dp [1092]).run m1 = .ok (.mem L.db ((L.d + 1092 : Nat) : Int), m1) :=
    gep_field h1.dreg 1092 (by omega)
  have s92 : (store (Bits.ofBitVec (0 : BitVec 32)) (.mem L.db ((L.d + 1092 : Nat) : Int)) 4).run
      m1 = .ok ((), m2) := by
    rw [e2]; exact run_store32 h1.dreg rfl (by omega) (by omega) (by omega)
  have g20 : (gep L.dp [20]).run m2 = .ok (.mem L.db ((L.d + 20 : Nat) : Int), m2) :=
    gep_field h2.dreg 20 (by omega)
  have l20 : (load 8 (.mem L.db ((L.d + 20 : Nat) : Int)) 4).run m2 =
      .ok (Bits.ofBitVec (if rnd then 1 else 0 : BitVec 8), m2) := by
    obtain ⟨obj, hb, hl, _, _⟩ := h2.dreg
    obtain ⟨obj', hb', hs, hr⟩ := h2.rn.bytes
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    simp only [List.length_singleton] at hs hr
    refine run_load hb hl (Int.natCast_nonneg _) (by omega) (by omega) ?_
    rw [Int.toNat_natCast, hr]
    exact Fn.BZ2_hbCreateDecodeTables.decode8_val _
  have c : Bits.ne (Bits.ofBitVec (if rnd then 1 else 0 : BitVec 8))
      (Bits.ofBitVec (0 : BitVec 8)) = Bits.ofBool rnd := by
    rw [Bits.ne_ofBitVec]
    cases rnd <;> rfl
  have ll1 : LLT L nb f m1 := by
    rw [e1]
    refine hll.put_out ?_ ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  have ll2 : LLT L nb f m2 := by
    rw [e2]
    refine ll1.put_out ?_ ?_
    all_goals
      simp only [Disj, enc32_length]
      omega
  refine ⟨m2, Goes.step ?_, F2, ?_, ?_, ll2⟩
  · rw [step_l3855]
    simp only [bb3855, run_bind, g56, l56, g60, s60, g92, s92, g20, l20, c, Bits.run_branch,
      ok_bind]
    cases rnd
    · simp [run_pure, Bits.phi]
      rfl
    · simp [run_pure, Bits.phi]
      rfl
  · refine (at_put_eq e1 (hD.sub (o' := L.d + 60) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])).put_eq e2 ?_
    simp only [Disj, enc32_length]
    omega
  · exact at_put_eq e2 (h1.dreg.sub (o' := L.d + 1092) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])

/-- **Small mode** (`decompress.c:533-561`), from `bb3680` to the common exit: `ll16`/`ll4` hold
`smallLinks`, and the `DState` the walk after its first step, which is `smallState`'s. -/
theorem run_small (E : Env) (hc : Callees E) (L : Layout) (x : Locals) (m : Mem)
    (W : Nat → Nat → Prop) (blk : List UInt8) (p bs : Nat) (rnd : Bool)
    (hW : ∀ b k, SmallW L blk.length b k → W b k) (hr : rnd = true → RandHead E W m)
    (hroom : StackRoom E m 0) (hbs : bs ≤ 9) (hcap : blk.length ≤ 100000 * bs)
    (hp : p < blk.length) (hx : x.nblock = Bits.ofBitVec (BitVec.ofNat 32 blk.length))
    (hm : SmallMem L blk.length p bs rnd blk m)
    (h16 : ∀ j < blk.length,
      At m L.tb (L.t + 2 * j) (encode 16 (BitVec.ofNat 16 (blk.getD j 0).toNat)))
    (h4 : IntBytes m L.lb L.l ((blk.length + 1) / 2)) :
    ∃ m' jv, Goes E (7 * blk.length + 522) (l3680 L x (0 : BitVec 32)) m
        (exitBlock L { x with j := Bits.ofBitVec (BitVec.ofNat 32 jv),
                              i := Bits.ofBitVec (BitVec.ofNat 32 p) } 0) m' ∧
      Frame (SmallW L blk.length) m m' ∧ SmallMem L blk.length p bs rnd blk m' ∧
      LLT L blk.length (fun z => (smallLinks blk p (cumArr blk))[z]!) m' ∧
      FirstByte L
        (Walk.next (smallTT blk p) rnd { tPos := p, used := 0, rand := Rand.init }).2
        (Walk.next (smallTT blk p) rnd { tPos := p, used := 0, rand := Rand.init }).1 rnd m' := by
  have hL : blk.length ≤ 900000 := by omega
  obtain ⟨m1, g1, F1, A1⟩ := run_cftab_copy_small E L x m blk.length p bs rnd blk hm
  have F1' : Frame (SmallW L blk.length) m m1 := F1.mono fun _ _ c => Or.inr (Or.inl c)
  have dt := hm.tapart
  have dl := hm.lapart
  unfold Disj at dt dl
  have T0 : TInv L blk.length p bs rnd blk 0 m1 := by
    refine ⟨hm.frame F1', fun u hu => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => by omega⟩
    · have e : countAt blk 0 (UInt8.ofNat u) = cum blk u := by
        simp only [countAt, List.take_zero, List.count_nil, Nat.add_zero, cftab_eq_cum,
          UInt8.toNat_ofNat']
        congr 1
        omega
      dsimp only
      rw [e]
      exact A1 u (by omega)
    · rw [if_neg (Nat.not_lt_zero j)]
      refine F1.at_ (h16 j hj) fun y a b c => ?_
      rw [enc16_length] at b
      obtain ⟨c1, c2, c3⟩ := c
      omega
    · obtain ⟨y, hy, ok⟩ := h4 j hj
      refine ⟨y, F1.at_ hy fun z a b c => ?_, ok⟩
      rw [List.length_singleton] at b
      obtain ⟨c1, c2, c3⟩ := c
      omega
  obtain ⟨m2, g2, F2, T1⟩ := run_T E L x m1 p bs rnd blk hL hx T0
  -- the links `T`, and the reversal
  have llT : LLT L blk.length (fun z => (tVector blk (cumArr blk))[z]!) m2 := by
    refine LLT.congr (f := fun z => Spec.Bwt.slot blk z) ⟨fun z hz => ?_, T1.ll4,
      fun z hz => T1.nib z hz, fun z hz => Bzip2.Proofs.Bwt.Slots.slot_lt blk z hz⟩
      fun z hz => (tVector_get blk z hz).symm
    have := T1.ll16 z hz
    rwa [if_pos hz] at this
  have g3 := run_rev_start E L x m2 blk.length p bs rnd blk _ T1.mem llT hL hp
  set start := revStart (tVector blk (cumArr blk)) p with hstart
  have R0 : RInv L blk.length p bs rnd blk start m2 := by
    refine ⟨T1.mem, llT, tVector_size blk, hp, ?_⟩
    show (tVector blk (cumArr blk))[p]! < blk.length
    exact llT.lt p hp
  obtain ⟨k, hk0, hkn, _, hlast, hne, hloop⟩ := reversal_ends blk p hp
  rw [← hstart] at hlast hne hloop
  obtain ⟨m3, g4, R, F3⟩ := Goes.loop (E := E) (c := 3) (n := k)
    (fun n => if n < k then
        l3787 L x (BitVec.ofNat 32 (revPasses start n).j) (BitVec.ofNat 32 (revPasses start n).i)
      else l3855 L x (BitVec.ofNat 32 (revPasses start n).i)
        (BitVec.ofNat 32 (revPasses start n).j))
    (fun n z => RInv L blk.length p bs rnd blk (revPasses start n) z ∧
      Frame (SmallW L blk.length) m2 z)
    (fun n z hn ⟨R, F⟩ => by
      obtain ⟨z', g, F', R'⟩ := run_rev_pass E L x z blk.length p bs rnd blk hL hp _ R
      refine ⟨z', ?_, R', F.trans F'⟩
      have e : revPass (revPasses start n) = revPasses start (n + 1) := rfl
      rw [e] at g
      simp only [hn, ↓reduceIte]
      by_cases last : n + 1 = k
      · rw [if_neg (by omega)]
        rw [if_pos (by rw [last]; exact hlast)] at g
        exact g
      · rw [if_pos (by omega)]
        rw [if_neg (hne (n + 1) (by omega) (by omega))] at g
        exact g)
    m2 ⟨R0, Frame.refl _ _⟩
  simp only [hk0, Nat.lt_irrefl, ↓reduceIte] at g4
  set jv := (revPasses start k).j with hjv
  rw [hlast] at g4
  have links : (revPasses start k).ll = smallLinks blk p (cumArr blk) := by
    unfold smallLinks
    rw [← hstart, hloop]
  have llS : LLT L blk.length (fun z => (smallLinks blk p (cumArr blk))[z]!) m3 := links ▸ R.ll
  -- the first byte
  obtain ⟨m4, g5, F4, tp, used, ll4'⟩ := run_first_fields E L x m3 blk.length p bs rnd blk _ R.mem
    llS (BitVec.ofNat 32 p) (BitVec.ofNat 32 jv)
  have F4' : Frame (SmallW L blk.length) m3 m4 := F4.mono fun _ _ c => Or.inl c
  have mem4 := R.mem.frame F4'
  have F04 : Frame (SmallW L blk.length) m m4 := F1'.trans (F2.trans (F3.trans F4'))
  have G : Goes E (515 + (4 * blk.length + 1) + 1 + 3 * k + 1) (l3680 L x (0 : BitVec 32)) m
      (if rnd then l3863 L x (BitVec.ofNat 32 p) (BitVec.ofNat 32 jv)
        else l3940 L x (BitVec.ofNat 32 p) (BitVec.ofNat 32 jv)) m4 :=
    (((g1.trans g2).trans g3).trans g4).trans g5
  have parts := smallTT_parts blk p hp (by omega) p hp
  have kb : indexIntoF (cumArr blk) p < 256 := by
    rw [parts.2.1]; exact (blk.getD (Spec.Bwt.next blk p) 0).toNat_lt
  have k0 : (((smallTT blk p)[p]! &&& 0xff).toUInt8).toNat = indexIntoF (cumArr blk) p := by
    rw [UInt32.toNat_toUInt8, parts.1]
    omega
  cases rnd with
  | false =>
    obtain ⟨m5, g6, F5, t, c, u, ll5⟩ := run_small_plain E hc L x m4 blk.length p bs false blk _
      mem4 ll4' (F04.stackRoom hroom) rfl hL hbs hcap hp tp used (BitVec.ofNat 32 p)
      (BitVec.ofNat 32 jv)
    have F5' : Frame (SmallW L blk.length) m4 m5 := F5.mono (GetW_SmallW L blk.length)
    refine ⟨m5, jv, (G.trans g6).mono (by omega), F04.trans F5', mem4.frame F5', ll5, ?_⟩
    rw [next_plain]
    refine ⟨?_, ?_, u, fun h => by simp at h, fun h => by simp at h⟩
    · show At m5 _ _ (encode 32 (BitVec.ofNat 32 ((smallTT blk p)[p]! >>> 8).toNat))
      rw [parts.2.2]; exact t
    · dsimp only
      rw [k0]; exact c
  | true =>
    have hr4 : RandHead E W m4 := (hr rfl).frame F04 hW
    obtain ⟨m5, g6, F5, t, c, u, ll5, rn, rt⟩ := run_small_rand E hc L x m4 W blk.length p bs true
      blk _ hW hr4 mem4 ll4' (F04.stackRoom hroom) rfl hL hbs hcap hp tp used (BitVec.ofNat 32 p)
      (BitVec.ofNat 32 jv)
    refine ⟨m5, jv, (G.trans g6).mono (by omega), F04.trans F5, mem4.frame F5, ll5, ?_⟩
    rw [next_rand]
    refine ⟨?_, ?_, u, fun _ => rn, fun _ => rt⟩
    · show At m5 _ _ (encode 32 (BitVec.ofNat 32 ((smallTT blk p)[p]! >>> 8).toNat))
      rw [parts.2.2]; exact t
    · dsimp only
      rw [k0]; exact c

end Bzip2.Bridge.Fn.BZ2_decompress
