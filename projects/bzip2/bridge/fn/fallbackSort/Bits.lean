import fn.fallbackSort.Lifted
import fn.fallbackSimpleSort.Words
import fn.fallbackQSort3.Mem

/-!
# `fallbackSort`: `bhtab`, one bit at a time

`bhtab` is an array of `UInt32` used as a bit array (`SET_BH`, `CLEAR_BH`, `ISSET_BH`, `WORD_BH`,
`blocksort.c:205-209`). `blocksort.c:244` zeroes words `0 .. nBhtab - 1` only, with
`nBhtab = 2 + nblock / 32`. When `nblock % 32 ≠ 0`, the sentinel loop (`blocksort.c:254-257`) also
sets and clears bits of word `nBhtab`, which may be undefined. The semantics keeps definedness
bit by bit, so `Marks hb W T` says of each bit of the first `W` words whether it is defined, and
its value: `T i = some b`, or `T i = none`.

* `bit_test`: `ISSET_BH` of a defined bit has a defined result.
* `tb_or`, `tb_clear`: what `SET_BH` and `CLEAR_BH` do to a word.
* `word_eq`: a whole word whose bits are all defined compares.
* `decode_bytes`: a word stored with its mask loads with the same bits.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackSimpleSort (writeBytes_size writeBytes_get!)

/-- Bit `j` of a word: its value if it is defined. -/
def tb (b : Bits 32) (j : Nat) : Option Bool :=
  if b.mask.getLsbD j then some (b.val.getLsbD j) else none

/-- The word with bit `s` set alone, `(UInt32)1 << s`. -/
def bitw (s : Nat) : BitVec 32 := (1 : BitVec 32) <<< s

theorem bitw_get (s j : Nat) (hj : j < 32) : (bitw s).getLsbD j = decide (j = s) := by
  unfold bitw
  rw [BitVec.getLsbD_shiftLeft]
  by_cases h : j < s
  · simp [h, hj]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    rw [show (1 : BitVec 32) = 1#32 from rfl, BitVec.getLsbD_one]
    simp; omega

/-- `(zz) & 31`. -/
theorem and31 (k : Nat) : BitVec.ofNat 32 k &&& (31 : BitVec 32) = BitVec.ofNat 32 (k % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (31 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem run_shl1 (s : Nat) (hs : s < 32) (M : Mem) :
    (shl false false (Bits.ofBitVec (BitVec.ofNat 32 1)) (Bits.ofBitVec (BitVec.ofNat 32 s))).run M
      =
      .ok (Bits.ofBitVec (bitw s), M) := by
  have e : (BitVec.ofNat 32 s).toNat = s := by simp only [BitVec.toNat_ofNat]; omega
  rw [run_shl (by rw [e]; exact hs), e]; rfl

theorem run_ashr5 (k : Nat) (hk : k < 2 ^ 31) (M : Mem) :
    (ashr (Bits.ofBitVec (BitVec.ofNat 32 k)) (Bits.ofBitVec (5 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (k / 32)), M) := by
  rw [run_ashr (by decide)]
  congr 3
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, fallbackQSort3.toInt_ofNat32 k hk,
    fallbackQSort3.toInt_ofNat32 _ (by omega), show (5 : BitVec 32).toNat = 5 from rfl,
    Int.shiftRight_eq_div_pow]
  norm_cast

/-! ## One word -/

theorem and_mask (a b : Bits 32) : (a &&& b).mask =
    (a.mask &&& b.mask) ||| (a.mask &&& ~~~a.val) ||| (b.mask &&& ~~~b.val) := rfl

theorem and_val (a b : Bits 32) : (a &&& b).val = (a.val &&& b.val) &&& (a &&& b).mask := rfl

theorem or_mask (a b : Bits 32) : (a ||| b).mask =
    (a.mask &&& b.mask) ||| (a.mask &&& a.val) ||| (b.mask &&& b.val) := rfl

theorem or_val (a b : Bits 32) : (a ||| b).val = (a.val ||| b.val) &&& (a ||| b).mask := rfl

/-- `ISSET_BH`: a defined bit tests as its value, whatever the other bits of the word are. -/
theorem bit_test (a : Bits 32) (s : Nat) (hs : s < 32) (v : Bool) (h : tb a s = some v) :
    Bits.ne (a &&& Bits.ofBitVec (bitw s)) (Bits.ofBitVec 0) = Bits.ofBool v := by
  have hm : a.mask.getLsbD s = true ∧ a.val.getLsbD s = v := by
    unfold tb at h; split at h <;> simp_all
  have h1 : (a &&& Bits.ofBitVec (bitw s)).mask = BitVec.allOnes 32 := by
    rw [and_mask]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, Bits.ofBitVec_mask,
      Bits.ofBitVec_val, BitVec.getLsbD_allOnes, bitw_get s j hj, hj, decide_true, Bool.true_and]
    by_cases e : j = s
    · subst e; simp [hm.1]
    · simp [e]
  have h2 : ((a &&& Bits.ofBitVec (bitw s)).val != 0) = v := by
    rw [and_val, h1, BitVec.and_allOnes, Bits.ofBitVec_val]
    cases v with
    | false =>
      have : a.val &&& bitw s = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [BitVec.getLsbD_and, bitw_get s j hj]
        by_cases e : j = s
        · subst e; simp [hm.2]
        · simp [e]
      simp [this]
    | true =>
      have : a.val &&& bitw s ≠ 0 := by
        intro e
        have := congrArg (fun x => x.getLsbD s) e
        simp [BitVec.getLsbD_and, bitw_get s s hs, hm.2] at this
      simpa using this
  unfold Bits.ne Bits.icmp
  rw [ite_pos ⟨h1, rfl⟩]
  exact congrArg Bits.ofBool h2

/-- `SET_BH` on a word. -/
theorem tb_or (a : Bits 32) (s j : Nat) (hj : j < 32) :
    tb (a ||| Bits.ofBitVec (bitw s)) j = if j = s then some true else tb a j := by
  unfold tb
  rw [or_val, or_mask]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, Bits.ofBitVec_mask,
      Bits.ofBitVec_val, BitVec.getLsbD_allOnes, bitw_get s j hj, hj, decide_true, Bool.true_and]
  by_cases e : j = s
  · simp [e]
  · cases a.mask.getLsbD j <;> cases a.val.getLsbD j <;> simp [e]

/-- `CLEAR_BH` on a word. -/
theorem tb_clear (a : Bits 32) (s j : Nat) (hj : j < 32) :
    tb (a &&& Bits.ofBitVec (bitw s ^^^ BitVec.ofInt 32 (-1))) j =
      if j = s then some false else tb a j := by
  have hx : (bitw s ^^^ BitVec.ofInt 32 (-1)).getLsbD j = !decide (j = s) := by
    rw [BitVec.getLsbD_xor, bitw_get s j hj, show BitVec.ofInt 32 (-1) = BitVec.allOnes 32 from rfl,
      BitVec.getLsbD_allOnes]
    simp [hj]
  unfold tb
  rw [and_val, and_mask]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, Bits.ofBitVec_mask,
      Bits.ofBitVec_val, BitVec.getLsbD_allOnes, hx, hj, decide_true, Bool.true_and]
  by_cases e : j = s
  · simp [e]
  · cases a.mask.getLsbD j <;> cases a.val.getLsbD j <;> simp [e]

/-- A word whose bits are all defined compares (`WORD_BH(k) == c`). -/
theorem word_eq (a : Bits 32) (c : BitVec 32) (h : ∀ j < 32, tb a j ≠ none) :
    Bits.eq a (Bits.ofBitVec c) = Bits.ofBool (a.val == c) := by
  have hm : a.mask = BitVec.allOnes 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have := h j hj
    unfold tb at this
    rw [BitVec.getLsbD_allOnes]
    cases e : a.mask.getLsbD j <;> simp_all
  unfold Bits.eq Bits.icmp
  rw [ite_pos ⟨hm, rfl⟩]; rfl

theorem tb_val {a : Bits 32} {j : Nat} {v : Bool} (h : tb a j = some v) :
    a.val.getLsbD j = v := by
  unfold tb at h; split at h <;> simp_all

theorem tb_ofBitVec (v : BitVec 32) (j : Nat) (hj : j < 32) :
    tb (Bits.ofBitVec v) j = some (v.getLsbD j) := by
  unfold tb
  rw [Bits.ofBitVec_mask, BitVec.getLsbD_allOnes]
  simp only [hj, decide_true, ↓reduceIte, Bits.ofBitVec_val]

/-! ## Bytes -/

theorem Byte.of_bits (v d : BitVec 8) : (Byte.of v d).bits = some (v &&& d, d) := by
  unfold Byte.of
  split
  · rename_i h; subst h
    simp only [Byte.bits, Option.some.injEq, Prod.mk.injEq, and_true]
    exact (BitVec.and_allOnes).symm
  · split
    · rename_i h; subst h; simp [Byte.bits]
    · rfl

theorem four_bytes (x : BitVec 32) :
    BitVec.ofNat 32 ((x.extractLsb' 0 8).toNat + 256 * ((x.extractLsb' 8 8).toNat +
      256 * ((x.extractLsb' 16 8).toNat + 256 * (x.extractLsb' 24 8).toNat))) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem addressTag_of (v d : BitVec 8) (l : List Byte) : addressTag (Byte.of v d :: l) = .none := by
  unfold Byte.of
  split
  · rfl
  · split <;> rfl

/-- The bytes of an untagged word, defined or not. -/
theorem bytes_none (a : Bits 32) (ht : a.tag = .none) : a.bytes =
    [Byte.of (a.val.extractLsb' 0 8) (a.mask.extractLsb' 0 8),
     Byte.of (a.val.extractLsb' 8 8) (a.mask.extractLsb' 8 8),
     Byte.of (a.val.extractLsb' 16 8) (a.mask.extractLsb' 16 8),
     Byte.of (a.val.extractLsb' 24 8) (a.mask.extractLsb' 24 8)] := by
  simp [Bits.bytes, ht, List.range_succ]

/-- **A word stored with its mask loads with the same bits.** -/
theorem decode_bytes (a : Bits 32) (ht : a.tag = .none) :
    Bits.decode 32 a.bytes = some ⟨a.val &&& a.mask, a.mask, .none⟩ := by
  rw [bytes_none a ht]
  simp only [Bits.decode, decodeNat2, Byte.of_bits, addressTag_of, Option.map_some,
    ← BitVec.extractLsb'_and, Nat.mul_zero, Nat.add_zero, four_bytes]

theorem tb_masked (a : Bits 32) (j : Nat) : tb ⟨a.val &&& a.mask, a.mask, .none⟩ j = tb a j := by
  unfold tb
  simp only [BitVec.getLsbD_and]
  cases a.mask.getLsbD j <;> simp

theorem readBytes_writeBytes_list (a : Array Byte) (o : Nat) (b0 b1 b2 b3 : Byte)
    (h : o + 4 ≤ a.size) :
    readBytes (writeBytes a o [b0, b1, b2, b3]) o 4 = [b0, b1, b2, b3] := by
  rw [readBytes_four _ _ (by rw [writeBytes_size]; exact h)]
  have g := fun i hi => writeBytes_get! a o [b0, b1, b2, b3] i hi
  rw [g o (by omega), g (o + 1) (by omega), g (o + 2) (by omega), g (o + 3) (by omega)]
  simp

theorem readBytes_writeBytes_ne (a : Array Byte) (o p : Nat) (l : List Byte) (hl : l.length = 4)
    (h : p + 4 ≤ a.size) (hne : o + 4 ≤ p ∨ p + 4 ≤ o) :
    readBytes (writeBytes a o l) p 4 = readBytes a p 4 := by
  rw [readBytes_four _ _ (by rw [writeBytes_size]; exact h), readBytes_four _ _ h]
  have g := fun i hi => writeBytes_get! a o l i hi
  rw [g p (by omega), g (p + 1) (by omega), g (p + 2) (by omega), g (p + 3) (by omega),
    hl, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

theorem bytes_length (a : Bits 32) : a.bytes.length = 4 := by simp [Bits.bytes]

/-! ## The bit array -/

/-- `hb`'s first `W` words hold the bits `T`: `T i = some b` a defined bit, `none` an undefined
one. -/
def Marks (hb : Array Byte) (W : Nat) (T : Nat → Option Bool) : Prop :=
  ∀ w < W, ∃ a : Bits 32, Bits.decode 32 (readBytes hb (4 * w) 4) = some a ∧
    ∀ j < 32, tb a j = T (32 * w + j)

/-- `T` with bit `i` set to `v`. -/
def mark (T : Nat → Option Bool) (i : Nat) (v : Bool) : Nat → Option Bool :=
  fun x => if x = i then some v else T x

/-- A store of word `w` with its mask. -/
theorem Marks.store {hb : Array Byte} {W : Nat} {T T' : Nat → Option Bool} (h : Marks hb W T)
    (hs : 4 * W ≤ hb.size) {w : Nat} (hw : w < W) (a : Bits 32) (ht : a.tag = .none)
    (ha : ∀ j < 32, tb a j = T' (32 * w + j)) (ho : ∀ i, i / 32 ≠ w → T' i = T i) :
    Marks (writeBytes hb (4 * w) a.bytes) W T' := by
  intro w' hw'
  by_cases e : w' = w
  · subst e
    refine ⟨⟨a.val &&& a.mask, a.mask, .none⟩, ?_, fun j hj => by rw [tb_masked, ha j hj]⟩
    have hd := decode_bytes a ht
    rw [bytes_none a ht] at hd ⊢
    rw [readBytes_writeBytes_list _ _ _ _ _ _ (by omega), hd]
  · obtain ⟨b, h1, h2⟩ := h w' hw'
    refine ⟨b, ?_, fun j hj => by rw [h2 j hj, ho _ (by omega)]⟩
    rw [readBytes_writeBytes_ne _ _ _ _ (bytes_length a) (by omega) (by omega), h1]

end Bzip2.Bridge.Fn.fallbackSort
