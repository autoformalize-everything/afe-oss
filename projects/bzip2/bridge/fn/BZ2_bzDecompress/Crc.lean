import fn.BZ2_bzDecompress.Lifted
import fn.BZ2_decompress.StateMem
import Bzip2.Oracle.Crc

/-!
# `BZ2_bzDecompress`: the combined CRC of a finished block

When a block is written out and its CRC matches, `BZ2_bzDecompress` folds the block's CRC into
`s->calculatedCombinedCRC` and goes back to the parser (`bzlib.c:832-836`):

```c
s->calculatedCombinedCRC = (s->calculatedCombinedCRC << 1) | (s->calculatedCombinedCRC >> 31);
s->calculatedCombinedCRC ^= s->calculatedBlockCRC;
s->state = BZ_X_BLKHDR_1;
```

That is block `bb75` of `Lifted.lean`. `bb75_run` runs it on a `DState` (the 64144 bytes from
offset `d` of object `db`) whose `calculatedCombinedCRC` (byte 3188) and `calculatedBlockCRC`
(byte 3184) hold `cc` and `bc`: it writes `Crc.combine cc bc`, the Oracle's update
(`Decompress.loop`, `oracle/Bzip2/Oracle/Stream/Decompress.lean:115`), at byte 3188 and
`BZ_X_BLKHDR_1` (14) in `s->state` (byte 8), changes nothing else, and goes on at `bb92`, the test
`s->state >= BZ_X_MAGIC_1` of `bzlib.c:841`. This is one piece of the loop's pass (task step 3.1).
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_decompress (At Reg Frame Bytes run_gep1 run_load32 run_store32 at_put
  enc32_length)
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)

/-- The Oracle's `Crc.combine` (`oracle/Bzip2/Oracle/Crc.lean`) on `BitVec 32`: the rotation by
one and the `xor` of `bzlib.c:832-835`. -/
theorem combine_toBitVec (c b : UInt32) :
    (Bzip2.Oracle.Crc.combine c b).toBitVec =
      ((c.toBitVec <<< 1) ||| (c.toBitVec >>> 31)) ^^^ b.toBitVec := by
  simp only [Bzip2.Oracle.Crc.combine, UInt32.toBitVec_xor, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]
  rfl

/-- **The combined CRC update** (`bzlib.c:832-836`, block `bb75`): `Crc.combine` of the two CRCs
at byte 3188, `BZ_X_BLKHDR_1` at byte 8, and nothing else changed. -/
theorem bb75_run (E : Env) {m : Mem} {db d : Nat} (hr : Reg m db d 64144) (hal : d % 8 = 0)
    {cc bc : UInt32} (hcc : At m db (d + 3188) (encode 32 cc.toBitVec))
    (hbc : At m db (d + 3184) (encode 32 bc.toBitVec)) :
    ∃ m', (bb75 E (.mem db (d : Int))).run m = .ok (.jump (.bb92 (.mem db (d : Int))), m') ∧
      Frame (fun b k => Bytes db (d + 3188) 4 b k ∨ Bytes db (d + 8) 4 b k) m m' ∧
      At m' db (d + 3188) (encode 32 (Bzip2.Oracle.Crc.combine cc bc).toBitVec) ∧
      At m' db (d + 8) (encode 32 (14 : BitVec 32)) ∧ Reg m' db d 64144 := by
  -- the rotation, stored at byte 3188
  let r : BitVec 32 := (cc.toBitVec <<< 1) ||| (cc.toBitVec >>> 31)
  let m1 := putBytes m db (d + 3188) (encode 32 r)
  -- the `xor` with the block CRC, stored at the same place
  let m2 := putBytes m1 db (d + 3188) (encode 32 (r ^^^ bc.toBitVec))
  let m3 := putBytes m2 db (d + 8) (encode 32 (14 : BitVec 32))
  have hr1 : Reg m1 db d 64144 := hr.put
  have hr2 : Reg m2 db d 64144 := hr1.put
  have g3188 : ∀ mm, Reg mm db d 64144 →
      (gep (.mem db (d : Int)) [3188]).run mm = .ok (.mem db ((d : Int) + 3188), mm) :=
    fun mm h => run_gep1 h 3188 (by omega) (by omega) (by omega) (by omega)
  have g3184 : ∀ mm, Reg mm db d 64144 →
      (gep (.mem db (d : Int)) [3184]).run mm = .ok (.mem db ((d : Int) + 3184), mm) :=
    fun mm h => run_gep1 h 3184 (by omega) (by omega) (by omega) (by omega)
  have g8 : ∀ mm, Reg mm db d 64144 →
      (gep (.mem db (d : Int)) [8]).run mm = .ok (.mem db ((d : Int) + 8), mm) :=
    fun mm h => run_gep1 h 8 (by omega) (by omega) (by omega) (by omega)
  have l1 : (load 32 (.mem db ((d : Int) + 3188)) 4).run m = .ok (Bits.ofBitVec cc.toBitVec, m) :=
    run_load32 hr (k := d + 3188) (by push_cast; rfl) hcc (by omega)
  have s1 : (store (Bits.ofBitVec r) (.mem db ((d : Int) + 3188)) 4).run m = .ok ((), m1) :=
    run_store32 hr (k := d + 3188) (by push_cast; rfl) (by omega) (by omega) (by omega)
  have hbc1 : At m1 db (d + 3184) (encode 32 bc.toBitVec) :=
    hbc.put (by unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj; simp only [enc32_length]; omega)
  have l2 : (load 32 (.mem db ((d : Int) + 3184)) 8).run m1 =
      .ok (Bits.ofBitVec bc.toBitVec, m1) :=
    run_load32 hr1 (k := d + 3184) (by push_cast; rfl) hbc1 (by omega)
  have l3 : (load 32 (.mem db ((d : Int) + 3188)) 4).run m1 = .ok (Bits.ofBitVec r, m1) :=
    run_load32 hr1 (k := d + 3188) (by push_cast; rfl)
      (at_put (hr.sub (o' := d + 3188) (n' := 4) (by omega) (by omega)) (by rw [enc32_length]))
      (by omega)
  have s2 : (store (Bits.ofBitVec (r ^^^ bc.toBitVec)) (.mem db ((d : Int) + 3188)) 4).run m1 =
      .ok ((), m2) :=
    run_store32 hr1 (k := d + 3188) (by push_cast; rfl) (by omega) (by omega) (by omega)
  have s3 : (store (Bits.ofBitVec (14 : BitVec 32)) (.mem db ((d : Int) + 8)) 8).run m2 =
      .ok ((), m3) :=
    run_store32 hr2 (k := d + 8) (by push_cast; rfl) (by omega) (by omega) (by omega)
  have e1 : cc.toBitVec <<< (1 : BitVec 32).toNat ||| cc.toBitVec >>> (31 : BitVec 32).toNat = r :=
    rfl
  refine ⟨m3, ?_, ?_, ?_, ?_, hr2.put⟩
  · simp only [bb75, run_bind, g3188 m hr, l1, run_shl (show (1 : BitVec 32).toNat < 32 by decide),
      run_lshr (show (31 : BitVec 32).toNat < 32 by decide), run_pure, bits_simp, e1, s1,
      g3184 m1 hr1, l2, g3188 m1 hr1, l3, s2, g8 m2 hr2, s3]
  · exact (((Frame.refl _ m).put fun k h1 h2 =>
        Or.inl ⟨rfl, h1, by simpa [enc32_length] using h2⟩).put fun k h1 h2 =>
        Or.inl ⟨rfl, h1, by simpa [enc32_length] using h2⟩).put fun k h1 h2 =>
      Or.inr ⟨rfl, h1, by simpa [enc32_length] using h2⟩
  · rw [combine_toBitVec]
    refine At.put (at_put (hr1.sub (o' := d + 3188) (n' := 4) (by omega) (by omega))
      (by rw [enc32_length])) ?_
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj
    simp only [enc32_length]
    omega
  · exact at_put (hr2.sub (o' := d + 8) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])

/-- `BZ_FINALISE_CRC` (`bzlib.c:825`) is the Oracle's `Crc.finalise` on `BitVec 32`. -/
theorem finalise_toBitVec (c : UInt32) :
    c.toBitVec ^^^ BitVec.ofInt 32 (-1) = (Bzip2.Oracle.Crc.finalise c).toBitVec := by
  rw [show BitVec.ofInt 32 (-1) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
  simp only [Bzip2.Oracle.Crc.finalise, UInt32.toBitVec_not]

/-- **The block's CRC check** (`bzlib.c:825-836`, blocks `bb46`, `bb61`, `bb68` and `bb75`), for a
`verbosity` below 2, so that neither `fprintf` of `bzlib.c:826-829` is called. The block CRC `bc`
at byte 3184 is finalised in place. If it is not the stored one `sc` (byte 3176) the call returns
`BZ_DATA_ERROR` (`bzlib.c:830-831`); otherwise byte 3188 gets `Crc.combine cc (finalise bc)`,
`s->state` gets `BZ_X_BLKHDR_1`, and the run is at `bb92` (`bzlib.c:841`). This is
`Decompress.loop`'s `crc` test and its `combinedCrc` update
(`oracle/Bzip2/Oracle/Stream/Decompress.lean:110-116`). -/
theorem blockCrc_run (E : Env) {m : Mem} {db d : Nat} (hr : Reg m db d 64144) (hal : d % 8 = 0)
    {cc bc sc : UInt32} {v : BitVec 32} (hv : v.toInt < 2)
    (hcc : At m db (d + 3188) (encode 32 cc.toBitVec))
    (hbc : At m db (d + 3184) (encode 32 bc.toBitVec))
    (hsc : At m db (d + 3176) (encode 32 sc.toBitVec))
    (hvb : At m db (d + 52) (encode 32 v)) :
    (Bzip2.Oracle.Crc.finalise bc ≠ sc → ∀ fuel : Nat,
      (Step.run (step E) (fuel + 3) (.bb46 (.mem db (d : Int)))).run m =
        (Step.run (step E) fuel (.bb125 (Bits.ofBitVec (BitVec.ofInt 32 (-4))))).run
          (putBytes m db (d + 3184) (encode 32 (Bzip2.Oracle.Crc.finalise bc).toBitVec))) ∧
    (Bzip2.Oracle.Crc.finalise bc = sc → ∃ m',
      (∀ fuel : Nat, (Step.run (step E) (fuel + 4) (.bb46 (.mem db (d : Int)))).run m =
        (Step.run (step E) fuel (.bb92 (.mem db (d : Int)))).run m') ∧
      Frame (fun b k => Bytes db (d + 3184) 4 b k ∨ Bytes db (d + 3188) 4 b k ∨
        Bytes db (d + 8) 4 b k) m m' ∧
      At m' db (d + 3184) (encode 32 (Bzip2.Oracle.Crc.finalise bc).toBitVec) ∧
      At m' db (d + 3188)
        (encode 32 (Bzip2.Oracle.Crc.combine cc (Bzip2.Oracle.Crc.finalise bc)).toBitVec) ∧
      At m' db (d + 8) (encode 32 (14 : BitVec 32)) ∧ Reg m' db d 64144) := by
  let f := Bzip2.Oracle.Crc.finalise bc
  let m1 := putBytes m db (d + 3184) (encode 32 f.toBitVec)
  have hr1 : Reg m1 db d 64144 := hr.put
  have gp : ∀ mm (o : Int), Reg mm db d 64144 → 0 ≤ o → o ≤ 64144 →
      (gep (.mem db (d : Int)) [o]).run mm = .ok (.mem db ((d : Int) + o), mm) :=
    fun mm o h h0 h1 => run_gep1 h o (by omega) (by omega) (by omega) (by omega)
  have disj : ∀ o, o + 4 ≤ 3184 ∨ 3188 ≤ o →
      Bzip2.Bridge.Fn.BZ2_decompress.Disj db (d + o) (encode 32 v).length db (d + 3184)
        (encode 32 f.toBitVec).length := fun o h => by
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj
    simp only [enc32_length]
    omega
  have lb : (load 32 (.mem db ((d : Int) + 3184)) 8).run m = .ok (Bits.ofBitVec bc.toBitVec, m) :=
    run_load32 hr (k := d + 3184) (by push_cast; rfl) hbc (by omega)
  have sb : (store (Bits.ofBitVec f.toBitVec) (.mem db ((d : Int) + 3184)) 8).run m =
      .ok ((), m1) :=
    run_store32 hr (k := d + 3184) (by push_cast; rfl) (by omega) (by omega) (by omega)
  have hvb1 : At m1 db (d + 52) (encode 32 v) := hvb.put (by
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj; simp only [enc32_length]; omega)
  have lv : (load 32 (.mem db ((d : Int) + 52)) 4).run m1 = .ok (Bits.ofBitVec v, m1) :=
    run_load32 hr1 (k := d + 52) (by push_cast; rfl) hvb1 (by omega)
  have hf1 : At m1 db (d + 3184) (encode 32 f.toBitVec) :=
    at_put (hr.sub (o' := d + 3184) (n' := 4) (by omega) (by omega)) (by rw [enc32_length])
  have lf : (load 32 (.mem db ((d : Int) + 3184)) 8).run m1 = .ok (Bits.ofBitVec f.toBitVec, m1) :=
    run_load32 hr1 (k := d + 3184) (by push_cast; rfl) hf1 (by omega)
  have hsc1 : At m1 db (d + 3176) (encode 32 sc.toBitVec) := hsc.put (by
    unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj; simp only [enc32_length]; omega)
  have ls : (load 32 (.mem db ((d : Int) + 3176)) 8).run m1 = .ok (Bits.ofBitVec sc.toBitVec, m1) :=
    run_load32 hr1 (k := d + 3176) (by push_cast; rfl) hsc1 (by omega)
  have v3 : (3 : BitVec 32).sle v = false := by
    have : (3 : BitVec 32).toInt = 3 := rfl
    simp only [BitVec.sle, decide_eq_false_iff_not]
    omega
  have v2 : (2 : BitVec 32).sle v = false := by
    have : (2 : BitVec 32).toInt = 2 := rfl
    simp only [BitVec.sle, decide_eq_false_iff_not]
    omega
  have ef : bc.toBitVec ^^^ BitVec.ofInt 32 (-1) = f.toBitVec := finalise_toBitVec bc
  have pre : ∀ (c : Bool) (n : Nat),
      (f.toBitVec != sc.toBitVec) = c →
      (Step.run (step E) (n + 3) (.bb46 (.mem db (d : Int)))).run m =
        (Step.run (step E) n (if c then .bb125 (Bits.ofBitVec (BitVec.ofInt 32 (-4)))
          else .bb75 (.mem db (d : Int)))).run m1 := by
    intro c n hc
    simp only [run_step_succ, step, bb46, bb61, bb68, run_bind, run_pure, bits_simp,
      gp m 3184 hr (by omega) (by omega), lb, ef, sb, gp m1 52 hr1 (by omega) (by omega), lv, v3,
      v2, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, gp m1 3184 hr1 (by omega) (by omega),
      lf, gp m1 3176 hr1 (by omega) (by omega), ls, hc]
    cases c <;> rfl
  refine ⟨fun hne fuel => ?_, fun heq => ?_⟩
  · have hc : (f.toBitVec != sc.toBitVec) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      exact hne (UInt32.toBitVec_inj.mp e)
    rw [pre true fuel hc]
    rfl
  · have hc : (f.toBitVec != sc.toBitVec) = false := by
      simp only [bne_eq_false_iff_eq]
      exact congrArg UInt32.toBitVec heq
    have hcc1 : At m1 db (d + 3188) (encode 32 cc.toBitVec) := hcc.put (by
      unfold Bzip2.Bridge.Fn.BZ2_decompress.Disj; simp only [enc32_length]; omega)
    obtain ⟨m', run75, F, h3188, h8, hr'⟩ := bb75_run E hr1 hal hcc1 hf1
    refine ⟨m', fun fuel => ?_, ?_, ?_, h3188, h8, hr'⟩
    · rw [show fuel + 4 = (fuel + 1) + 3 by omega,
        pre false (fuel + 1) hc]
      simp only [Bool.false_eq_true, ↓reduceIte, run_step_succ, step, run75]
    · refine ((Frame.refl _ m).put fun k h1 h2 => Or.inl ⟨rfl, h1, ?_⟩).trans
        (F.mono fun b k c => Or.inr c)
      simpa [enc32_length] using h2
    · refine F.at_ hf1 fun k h1 h2 c => ?_
      simp only [enc32_length] at h2
      rcases c with ⟨_, c1, c2⟩ | ⟨_, c1, c2⟩ <;> omega

/-- **The combined CRC check at the end of the stream** (`bzlib.c:843-849`, blocks `bb99`, `bb110`
and `bb125`): after `BZ2_decompress` returned `BZ_STREAM_END` (4), for a `verbosity` below 3, so
that the `fprintf` of `bzlib.c:844-846` is not called, the call returns `BZ_DATA_ERROR` (-4) if
`s->calculatedCombinedCRC` (byte 3188) is not `s->storedCombinedCRC` (byte 3180), and
`BZ_STREAM_END` otherwise, without writing memory. This is `Decompress.loop`'s test at the end of
the stream (`oracle/Bzip2/Oracle/Stream/Decompress.lean:125-128`). -/
theorem streamEnd_run (E : Env) {m : Mem} {db d : Nat} (hr : Reg m db d 64144)
    (hal : d % 8 = 0) {cc sc : UInt32} {v : BitVec 32} (hv : v.toInt < 3)
    (hcc : At m db (d + 3188) (encode 32 cc.toBitVec))
    (hsc : At m db (d + 3180) (encode 32 sc.toBitVec))
    (hvb : At m db (d + 52) (encode 32 v)) (fuel : Nat) :
    (Step.run (step E) (fuel + 3) (.bb99 (.mem db (d : Int)) (Bits.ofBitVec (4 : BitVec 32)))).run
        m = .ok (Bits.ofBitVec (if cc != sc then BitVec.ofInt 32 (-4) else 4), m) := by
  have gp : ∀ (o : Int), 0 ≤ o → o ≤ 64144 →
      (gep (.mem db (d : Int)) [o]).run m = .ok (.mem db ((d : Int) + o), m) :=
    fun o h0 h1 => run_gep1 hr o (by omega) (by omega) (by omega) (by omega)
  have lv : (load 32 (.mem db ((d : Int) + 52)) 4).run m = .ok (Bits.ofBitVec v, m) :=
    run_load32 hr (k := d + 52) (by push_cast; rfl) hvb (by omega)
  have lc : (load 32 (.mem db ((d : Int) + 3188)) 4).run m = .ok (Bits.ofBitVec cc.toBitVec, m) :=
    run_load32 hr (k := d + 3188) (by push_cast; rfl) hcc (by omega)
  have ls : (load 32 (.mem db ((d : Int) + 3180)) 4).run m = .ok (Bits.ofBitVec sc.toBitVec, m) :=
    run_load32 hr (k := d + 3180) (by push_cast; rfl) hsc (by omega)
  have v3 : (3 : BitVec 32).sle v = false := by
    have : (3 : BitVec 32).toInt = 3 := rfl
    simp only [BitVec.sle, decide_eq_false_iff_not]
    omega
  have hne : (cc.toBitVec != sc.toBitVec) = (cc != sc) := by
    cases h : cc != sc
    · simp only [bne_eq_false_iff_eq] at h ⊢
      exact congrArg UInt32.toBitVec h
    · simp only [bne_iff_ne, ne_eq] at h ⊢
      exact fun e => h (UInt32.toBitVec_inj.mp e)
  simp only [run_step_succ, step, bb99, bb110, bb125, run_bind, run_pure, bits_simp,
    gp 52 (by omega) (by omega), lv, v3, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
    gp 3188 (by omega) (by omega), lc, gp 3180 (by omega) (by omega), ls, hne, Bits.run_select]

end Bzip2.Bridge.Fn.BZ2_bzDecompress
