import fn.unRLE_obuf_to_output_SMALL.Values
import Bzip2.Bridge.Proofs.Stack

/-!
# `unRLE_obuf_to_output_SMALL`: one step of the walk, `BZ_GET_SMALL`

`BZ_GET_SMALL(cccc)` (`bzlib_private.h:475-479`) is

```c
if (s->tPos >= (UInt32)100000 * (UInt32)s->blockSize100k) return True;
cccc = BZ2_indexIntoF ( s->tPos, s->cftab );
s->tPos = GET_LL(s->tPos);
```

* `IndexIntoF E`: what the proof assumes of the call of `BZ2_indexIntoF` (`bzlib.c:687-698`),
  the binary search for the bucket of `cftab` that holds `indx`. `results/BZ2_indexIntoF.toml`
  proves (L1) that the call returns a value below 256 and leaves the memory alone; the bucket
  property is the binary search's invariant, `cftab[nb] <= indx < cftab[na]`. The callee has no
  `Spec.lean` (no Oracle function, `trial/oracle-map.tsv`), so the assumption is stated here.
* `bucket_eq`: in a nondecreasing table the bucket is unique, so the call gives the byte of the
  Oracle's `tt` entry (`LL.bucket`).
* `nib_and`, `link_eq`: `GET_LL(i)` (`bzlib_private.h:464-473`), on the bits the semantics gives
  the `ll4` byte, is the link of the Oracle's entry.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-- What the proof assumes of `E.call "BZ2_indexIntoF"`: from a memory `X` with room for its
stack (none), on a table of 257 32-bit words `c` at byte `off` of a live object `b`, four-byte
aligned, with `c 0 ≤ indx < c 256` as signed integers, it returns a bucket `r < 256` with
`c r ≤ indx < c (r + 1)`, and leaves the memory as it was. -/
def IndexIntoF (E : Env) : Prop :=
  ∀ (X : Mem) (b off : Nat) (obj : Obj) (indx : BitVec 32) (c : Nat → BitVec 32),
    StackRoom E X 0 → X[b]? = some obj → obj.live = true → off % 4 = 0 →
    off + 4 * 257 ≤ obj.bytes.size →
    (∀ j, j ≤ 256 → readBytes obj.bytes (off + 4 * j) 4 = encode 32 (c j)) →
    (c 0).sle indx = true → indx.slt (c 256) = true →
    ∃ r, r < 256 ∧
      (E.call "BZ2_indexIntoF" [.int 32 (Bits.ofBitVec indx), .ptr (.mem b (off : Int))]).run X =
        .ok (.int 32 (Bits.ofBitVec (BitVec.ofNat 32 r)), X) ∧
      (c r).sle indx = true ∧ indx.slt (c (r + 1)) = true

/-! ## Values -/

/-- In a nondecreasing table, the bucket that holds `i` is unique. -/
theorem bucket_eq {c : Nat → Nat} (hc : ∀ j < 256, c j ≤ c (j + 1)) {a b i : Nat}
    (ha : a < 256) (hb : b < 256) (ha1 : c a ≤ i) (ha2 : i < c (a + 1)) (hb1 : c b ≤ i)
    (hb2 : i < c (b + 1)) : a = b := by
  have mono : ∀ x y, x ≤ y → y ≤ 256 → c x ≤ c y := by
    intro x y hxy hy
    induction y with
    | zero => rw [Nat.le_zero.mp hxy]
    | succ y ih =>
      rcases Nat.lt_or_ge x (y + 1) with h | h
      · exact le_trans (ih (by omega) (by omega)) (hc y (by omega))
      · rw [show x = y + 1 by omega]
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := mono (a + 1) b (by omega) (by omega); omega
  · exact h
  · have := mono (b + 1) a (by omega) (by omega); omega

/-- The shift amount of `GET_LL4(i)`, `((i) << 2) & 0x4`, is `4 * (i % 2)`. -/
theorem shift_amt (t : Nat) :
    (BitVec.ofNat 32 t <<< 2) &&& (4 : BitVec 32) = BitVec.ofNat 32 (4 * (t % 2)) := by
  have e : ∀ y : BitVec 32, (y <<< 2) &&& (4 : BitVec 32) = (y &&& 1) <<< 2 := by
    intro y
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    interval_cases i <;> simp
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
  omega

theorem lshr_one (t : Nat) (ht : t < 2 ^ 32) :
    BitVec.ofNat 32 t >>> (1 : BitVec 32).toNat = BitVec.ofNat 32 (t / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, show (1 : BitVec 32).toNat = 1 from rfl,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega)]

/-- `GET_LL4(i)`: the nibble, shifted down and masked, is defined and holds `x`. -/
theorem nib_and (v d x : BitVec 8) (tag : Tag) (s : Nat) (hs : s = 0 ∨ s = 4)
    (hd : (d >>> s) &&& 15 = 15) (hv : (v >>> s) &&& 15 = x) (X : Mem) :
    ∃ Z, (lshr (Bits.setWidth ⟨v, d, tag⟩ 32) (Bits.ofBitVec (BitVec.ofNat 32 s))).run X =
        .ok (Z, X) ∧ Z &&& Bits.ofBitVec 15 = Bits.ofBitVec (x.setWidth 32) := by
  have hb : ∀ j < 4, d.getLsbD (s + j) = true := by
    intro j hj
    have := congrArg (fun z : BitVec 8 => z.getLsbD j) hd
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at this
    interval_cases j <;> simpa using this
  subst hv
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  rcases hs with rfl | rfl
  all_goals
    simp only [lshr, Bits.defd, Bits.setWidth, Bits.ofBitVec]
    simp only [↓reduceIte, BitVec.reduceAllOnes, BitVec.reduceHShiftLeft, pure_bind,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero,
      BitVec.ushiftRight_zero, BitVec.reduceNot, BitVec.or_zero, BitVec.ofNat_eq_ofNat,
      Nat.reduceMod, Nat.reduceLeDiff, BitVec.reduceHShiftRight]
    split
    all_goals
      refine ⟨_, rfl, ?_⟩
      show Bits.and _ _ = _
      simp only [Bits.and, Bits.mk.injEq, and_true]
      constructor
      all_goals
        ext i hi
        simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
          BitVec.getElem_ushiftRight, BitVec.getElem_setWidth, BitVec.getLsbD_and,
          BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
        interval_cases i <;> simp_all

/-! ## The call and `GET_LL` -/

theorem room_cur {E : Env} {m : Mem} (L : Lay) (ds zs : List (Nat × List Byte)) (out : List UInt8)
    (hs : StackRoom E m 0) : StackRoom E (cur m L ds zs out) 0 := by
  unfold StackRoom at *
  rw [Mem.stackUse_congr (m := m)]
  · exact hs
  · intro b
    simp [Mem.stackSize, cur, Array.getElem?_mapIdx]
    cases m[b]? <;> simp

/-- The link of an entry below `2 ^ 20` from its low 16 bits and its nibble (`GET_LL`). -/
theorem link_eq (y : BitVec 32) (hy : y.toNat < 2 ^ 20) :
    (y.setWidth 16).setWidth 32 ||| ((y >>> 16).setWidth 8).setWidth 32 <<< 16 = y := by
  have h : y >>> 20 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hb : ∀ i (hi : i < 32), 20 ≤ i → y[i] = false := by
    intro i hi h20
    have := congrArg (fun z : BitVec 32 => z.getLsbD (i - 20)) h
    simp only [BitVec.getLsbD_ushiftRight] at this
    rw [show 20 + (i - 20) = i by omega] at this
    simpa [BitVec.getLsbD_eq_getElem hi] using this
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.getElem_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp_all

theorem byte_of_bucket (e : UInt32) :
    BitVec.ofNat 8 (e &&& 0xff).toNat = ((e &&& 0xff).toUInt8).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem k0_of_bucket (e : UInt32) :
    BitVec.ofNat 32 (e &&& 0xff).toNat = BitVec.ofNat 32 ((e &&& 0xff).toUInt8).toNat := by
  congr 1
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and]
  have : e.toNat &&& (0xff : UInt32).toNat < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

theorem asInt_int (b : Bits 32) (X : Mem) : (Val.asInt 32 (.int 32 b)).run X = .ok (b, X) := rfl


theorem c_le {c : Nat → Nat} (hc : ∀ j < 256, c j ≤ c (j + 1)) :
    ∀ x y, x ≤ y → y ≤ 256 → c x ≤ c y := by
  intro x y hxy hy
  induction y with
  | zero => rw [Nat.le_zero.mp hxy]
  | succ y ih =>
    rcases Nat.lt_or_ge x (y + 1) with h | h
    · exact le_trans (ih (by omega) (by omega)) (hc y (by omega))
    · rw [show x = y + 1 by omega]

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

section call
variable {E : Env} {m : Mem} {L : Lay}

theorem gep_cf (h : LayOk E.glob m L) (ds zs : List (Nat × List Byte)) (out : List UInt8) :
    (gep (.mem L.sb ((L.so : Int) + 1096)) []).run (cur m L ds zs out) =
      .ok (.mem L.sb ((L.so : Int) + 1096), cur m L ds zs out) := by
  have := h.s_size
  rw [run_gep (cur_obj h.s_obj L ds zs out) h.s_live (by simp [inbounds]; omega)]
  simp

/-- `BZ2_indexIntoF(s->tPos, s->cftab)` (`bzlib_private.h:478`): the byte of entry `t`. -/
theorem call_F (hF : IndexIntoF E) (h : LayOk E.glob m L) (hs : StackRoom E m 0)
    {tt : Array UInt32} {nb : Nat} {c : Nat → Nat} (htt : LL L tt nb c) (hnb : nb < 2 ^ 31)
    (t : Nat) (ht : t < nb) {ds : List (Nat × List Byte)} (hc : Clear ds 1096 1028)
    (zs : List (Nat × List Byte)) (out : List UInt8) :
    (E.call "BZ2_indexIntoF" [.int 32 (Bits.ofBitVec (BitVec.ofNat 32 t)),
        .ptr (.mem L.sb ((L.so : Int) + 1096))]).run (cur m L ds zs out) =
      .ok (.int 32 (Bits.ofBitVec (BitVec.ofNat 32 (tt[t]! &&& 0xff).toNat)),
        cur m L ds zs out) := by
  have hsz := h.s_size
  have hal := h.s_align
  have mono := c_le htt.c_mono
  have ctop := htt.c_top
  have hcb := htt.bucket t ht
  have hb : (tt[t]! &&& 0xff).toNat < 256 := by
    rw [UInt32.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hcj : ∀ j ≤ 256, c j < 2 ^ 31 := fun j hj => by
    have := mono j 256 hj (le_refl _); omega
  have e := hF (cur m L ds zs out) L.sb (L.so + 1096) _ (BitVec.ofNat 32 t)
    (fun j => BitVec.ofNat 32 (c j)) (room_cur L ds zs out hs) (cur_obj h.s_obj L ds zs out)
    h.s_live (by omega) (by simp; omega) ?_ ?_ ?_
  · obtain ⟨r, hr, hrun, h1, h2⟩ := e
    rw [sle_ofNat32 _ _ (hcj r (by omega)) (by omega), decide_eq_true_eq] at h1
    rw [slt_ofNat32 _ _ (by omega) (hcj (r + 1) (by omega)), decide_eq_true_eq] at h2
    have := bucket_eq htt.c_mono hr hb h1 h2 hcb.1 hcb.2
    rw [← this]
    simpa using hrun
  · intro j hj
    rw [show L.so + 1096 + 4 * j = L.so + (1096 + 4 * j) by omega,
      cur_read_s h ds zs out _ 4 (by omega),
      readBytes_put_out _ _ _ _ _ (fun f hf => by have := hc f hf; omega) (by omega),
      show L.so + (1096 + 4 * j) = L.so + 1096 + 4 * j by omega, htt.c_words j hj]
  · rw [sle_ofNat32 _ _ (hcj 0 (by omega)) (by omega), decide_eq_true_eq]
    exact le_trans (mono 0 _ (Nat.zero_le _) (by omega)) hcb.1
  · rw [slt_ofNat32 _ _ (by omega) (hcj 256 (le_refl _)), decide_eq_true_eq]
    exact lt_of_lt_of_le hcb.2 (mono _ 256 (by omega) (le_refl _))

end call

theorem link_of (e : UInt32) (he : (e >>> 8).toNat < 2 ^ 20) :
    ((e >>> 8).toBitVec.setWidth 16).setWidth 32 |||
      (((e >>> 8).toBitVec >>> 16).setWidth 8).setWidth 32 <<< 16 =
      BitVec.ofNat 32 (e >>> 8).toNat := by
  rw [link_eq _ he]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem link_lt {tt : Array UInt32} {nb : Nat} (hl : ∀ i < nb, (tt[i]! >>> 8).toNat < nb)
    (hnb : nb ≤ 2 ^ 20) (t : Nat) (ht : t < nb) : (tt[t]! >>> 8).toNat < 2 ^ 20 := by
  have := hl t ht
  omega


end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
