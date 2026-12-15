import Bzip2.Bridge.Proofs.Ops

/-!
# `BZ2_hbCreateDecodeTables`: integer arrays at an offset inside an object

`BZ2_decompress` passes `BZ2_hbCreateDecodeTables` four rows of two-dimensional arrays that are
fields of one `DState` (`&(s->limit[t][0])`, `&(s->base[t][0])`, `&(s->perm[t][0])`,
`&(s->len[t][0])`, `decompress.c:345-351`): four arrays at different offsets of one object. This
module describes such arrays in the bridge's byte memory, for any object and offset:

* `putBytes m b o bs`: `m` with the bytes `bs` written from byte `o` of object `b`, as a store
  writes them (`storeBytes`), every other byte unchanged;
* `enc32s vs`: the bytes of the `Int32` array `vs`, little-endian, one value after another;
* the arithmetic facts the lifted code's operations need: `BitVec` comparisons and overflow
  checks of loop counters (`BitVec.ofNat 32 n`, `n < 2 ^ 31`) and of table values
  (`BitVec.ofInt 32 x`, `x` within `Int32`'s range, `Fits`), as in round 0's proof.

These lemmas are not about `BZ2_hbCreateDecodeTables`; they belong in the shared library
(`bridge/Bzip2/Bridge/Proofs/`), which a function task may not change: see the results record's
notes.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Bridge

/-! ### `Int32` comparisons and arithmetic -/


theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem sle_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  rw [BitVec.sle, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem slt_ofNat32_23 (j : Nat) (hj : j < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (23 : BitVec 32) = decide (j < 23) :=
  slt_ofNat32 j 23 hj (by norm_num)

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem saddOverflow_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.saddOverflow, h1, toInt_ofNat32 v (by omega), toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ssubOverflow_one (v : Nat) (h : 1 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.ssubOverflow, h1, toInt_ofNat32 v h2, toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem ofNat_sub_one32 (v : Nat) (h : 1 ≤ v) :
    BitVec.ofNat 32 v - 1 = BitVec.ofNat 32 (v - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem one32 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl

/-- A length byte, widened to 32 bits, compared with a length. -/
theorem byte_eq (x : UInt8) (n : Nat) (hn : n < 2 ^ 31) :
    (x.toBitVec.setWidth 32 == BitVec.ofNat 32 n) = (x.toNat == n) := by
  have hx := x.toNat_lt
  by_cases e : x.toNat = n
  · subst e
    simp only [BEq.rfl, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp
  · have : x.toBitVec.setWidth 32 ≠ BitVec.ofNat 32 n := by
      intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
    simp [this, e]

theorem setWidth_byte (x : UInt8) : x.toBitVec.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-! ### Values of the tables, as `Int`s in `Int32`'s range -/

/-- `x` fits an `Int32`. -/
def Fits (x : Int) : Prop := -2 ^ 31 ≤ x ∧ x < 2 ^ 31

theorem toInt_ofInt32 (x : Int) (h : Fits x) : (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le h.1 h.2

theorem saddOverflow_ofInt (x y : Int) (hx : Fits x) (hy : Fits y) (hxy : Fits (x + y)) :
    BitVec.saddOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = false := by
  rw [BitVec.saddOverflow, toInt_ofInt32 x hx, toInt_ofInt32 y hy]
  unfold Fits at hxy; simp; omega

theorem ssubOverflow_ofInt (x y : Int) (hx : Fits x) (hy : Fits y) (hxy : Fits (x - y)) :
    BitVec.ssubOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = false := by
  rw [BitVec.ssubOverflow, toInt_ofInt32 x hx, toInt_ofInt32 y hy]
  unfold Fits at hxy; simp; omega

theorem ofInt_add32 (x y : Int) : BitVec.ofInt 32 x + BitVec.ofInt 32 y = BitVec.ofInt 32 (x + y) :=
  (BitVec.ofInt_add x y).symm

theorem ofInt_sub32 (x y : Int) :
    BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem one_eq_ofInt : (1 : BitVec 32) = BitVec.ofInt 32 1 := rfl

theorem zero_eq_ofInt : (0 : BitVec 32) = BitVec.ofInt 32 0 := rfl

theorem ofInt_shl_one32 (x : Int) :
    BitVec.ofInt 32 x <<< (1 : BitVec 32).toNat = BitVec.ofInt 32 (x * 2) := by
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [h1, BitVec.ofInt_mul]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul]
  have h2 : (BitVec.ofInt 32 2).toNat = 2 := rfl
  rw [h2, Nat.shiftLeft_eq, pow_one]


theorem run_sub_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.ssubOverflow a b) :
    (sub true false a b).run m = .ok (a - b, m) := by
  simp [sub, h]
  rfl

theorem saddOverflow_ofInt_one (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofInt 32 x) 1 = false := by
  rw [one_eq_ofInt]
  exact saddOverflow_ofInt x 1 ⟨h0, by omega⟩ ⟨by norm_num, by norm_num⟩ ⟨by omega, h1⟩

theorem ofInt_add_one32 (x : Int) : BitVec.ofInt 32 x + 1 = BitVec.ofInt 32 (x + 1) := by
  rw [one_eq_ofInt, ofInt_add32]

theorem ssubOverflow_ofInt_one (x : Int) (h0 : -2 ^ 31 ≤ x - 1) (h1 : x < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofInt 32 x) 1 = false := by
  rw [one_eq_ofInt]
  exact ssubOverflow_ofInt x 1 ⟨by omega, h1⟩ ⟨by norm_num, by norm_num⟩ ⟨h0, by omega⟩

theorem ofInt_sub_one32 (x : Int) : BitVec.ofInt 32 x - 1 = BitVec.ofInt 32 (x - 1) := by
  rw [one_eq_ofInt, ofInt_sub32]

/-! ### Bytes written into an object -/

/-- `m` with the bytes `bs` written from byte `o` of object `b`, as a store writes them
(`storeBytes`); `m` itself if there is no object `b`. -/
def putBytes (m : Mem) (b o : Nat) (bs : List Byte) : Mem :=
  m.mapIdx fun b' obj => if b' = b then { obj with bytes := writeBytes obj.bytes o bs } else obj

/-- The bytes of the `Int32` array `vs`: each value's four little-endian bytes, in order. -/
def enc32s (vs : List (BitVec 32)) : List Byte := vs.flatMap (encode 32)

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

theorem writeBytes_get! (a : Array Byte) (o : Nat) (bs : List Byte) (i : Nat) (hi : i < a.size) :
    (writeBytes a o bs)[i]! = if o ≤ i ∧ i < o + bs.length then bs[i - o]! else a[i]! := by
  induction bs generalizing a o with
  | nil => simp [writeBytes]
  | cons b bs ih =>
    simp only [writeBytes]
    rw [ih _ _ (by simpa using hi), get!_set! _ _ _ _ hi]
    simp only [List.length_cons]
    by_cases h1 : o + 1 ≤ i ∧ i < o + 1 + bs.length
    · rw [ite_pos h1, ite_pos (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, i - o = d + 1 := ⟨i - o - 1, by omega⟩
      rw [hd, List.getElem!_cons_succ, show i - (o + 1) = d by omega]
    · rw [ite_neg h1]
      by_cases h2 : o = i
      · subst h2; simp
      · rw [ite_neg h2, ite_neg (by omega)]

theorem writeBytes_append (a : Array Byte) (o : Nat) (xs ys : List Byte) :
    writeBytes a o (xs ++ ys) = writeBytes (writeBytes a o xs) (o + xs.length) ys := by
  induction xs generalizing a o with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, writeBytes, ih, List.length_cons]
    congr 1; omega

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

theorem enc32s_length (vs : List (BitVec 32)) : (enc32s vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [enc32s, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, encode32_length]
    omega

theorem enc32s_append (xs ys : List (BitVec 32)) : enc32s (xs ++ ys) = enc32s xs ++ enc32s ys := by
  simp [enc32s, List.flatMap_append]

theorem enc32s_get! (vs : List (BitVec 32)) (p : Nat) (hp : p < 4 * vs.length) :
    (enc32s vs)[p]! = (encode 32 vs[p / 4]!)[p % 4]! := by
  induction vs generalizing p with
  | nil => simp at hp
  | cons v vs ih =>
    simp only [enc32s, List.flatMap_cons] at ih ⊢
    by_cases h : p < 4
    · rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by rw [encode32_length]; exact h)]
      rw [show p / 4 = 0 by omega, show p % 4 = p by omega, List.getElem!_cons_zero,
        List.getElem!_eq_getElem?_getD]
    · rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_append_right (by rw [encode32_length]; omega),
        encode32_length, ← List.getElem!_eq_getElem?_getD, ih (p - 4) (by simp at hp; omega)]
      rw [show p / 4 = (p - 4) / 4 + 1 by omega, List.getElem!_cons_succ,
        show p % 4 = (p - 4) % 4 by omega]

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem decode8_val (b : BitVec 8) : decode 8 [.val b] = some b := by
  simp [decode, decodeNat]

theorem putBytes_get? (m : Mem) (b o : Nat) (bs : List Byte) (b' : Nat) :
    (putBytes m b o bs)[b']? = (m[b']?).map fun obj =>
      if b' = b then { obj with bytes := writeBytes obj.bytes o bs } else obj := by
  simp [putBytes, Array.getElem?_mapIdx]

theorem set!_eq_putBytes {m : Mem} {b : Nat} {obj : Obj} (h : m[b]? = some obj) (o : Nat)
    (bs : List Byte) :
    m.set! b { obj with bytes := writeBytes obj.bytes o bs } = putBytes m b o bs := by
  apply Array.ext_getElem?
  intro i
  rw [putBytes_get?]
  have hb : b < m.size := by
    rcases Nat.lt_or_ge b m.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at h
  have hm : m[b] = obj := by simpa [hb] using h
  by_cases hi : i = b
  · subst hi; simp [Array.set!, hb, hm]
  · simp [Array.set!, hi, Ne.symm hi]


theorem getElem!_set_list {α : Type} [Inhabited α] (l : List α) (k q : Nat) (v : α) :
    (l.set k v)[q]! = if q = k ∧ k < l.length then v else l[q]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : q = k
  · subst h
    by_cases h2 : q < l.length
    · simp [h2]
    · simp [h2]
  · simp [Ne.symm h, h]

theorem getElem!_append_one {α : Type} [Inhabited α] (l : List α) (q : Nat) (v : α)
    (hq : q ≤ l.length) : (l ++ [v])[q]! = if q < l.length then l[q]! else v := by
  simp only [List.getElem!_eq_getElem?_getD]
  by_cases h : q < l.length
  · simp [h, List.getElem?_append_left h]
  · simp [h, List.getElem?_append_right (by omega : l.length ≤ q), show q - l.length = 0 by omega]

theorem wr_get! (c : Prop) [Decidable c] (a : Array Byte) (o : Nat) (xs : List Byte) (i : Nat)
    (hi : i < a.size) : (if c then writeBytes a o xs else a)[i]! =
      if c ∧ o ≤ i ∧ i < o + xs.length then xs[i - o]! else a[i]! := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, true_and]; exact writeBytes_get! a o xs i hi
  · simp [hc]

theorem wr_size (c : Prop) [Decidable c] (a : Array Byte) (o : Nat) (xs : List Byte) :
    (if c then writeBytes a o xs else a).size = a.size := by
  split_ifs <;> simp [writeBytes_size]

theorem getElem!_list_out {α : Type} [Inhabited α] (l : List α) (i : Nat) (h : l.length ≤ i) :
    l[i]! = default := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem enc32s_set_get! (xs : List (BitVec 32)) (k : Nat) (v : BitVec 32) (p : Nat)
    (hk : k < xs.length) :
    (enc32s (xs.set k v))[p]! =
      if 4 * k ≤ p ∧ p < 4 * k + 4 then (encode 32 v)[p - 4 * k]! else (enc32s xs)[p]! := by
  by_cases hp : p < 4 * xs.length
  · rw [enc32s_get! _ _ (by simpa using hp), enc32s_get! _ _ hp, getElem!_set_list]
    by_cases h : 4 * k ≤ p ∧ p < 4 * k + 4
    · rw [ite_pos ⟨by omega, hk⟩, ite_pos h, show p % 4 = p - 4 * k by omega]
    · rw [ite_neg (by omega), ite_neg h]
  · rw [getElem!_list_out _ _ (by simp [enc32s_length]; omega), ite_neg (by omega),
      getElem!_list_out _ _ (by simp [enc32s_length]; omega)]

theorem enc32s_app_get! (xs : List (BitVec 32)) (v : BitVec 32) (p : Nat) :
    (enc32s (xs ++ [v]))[p]! =
      if 4 * xs.length ≤ p then (encode 32 v)[p - 4 * xs.length]! else (enc32s xs)[p]! := by
  by_cases hp : p < 4 * xs.length + 4
  · rw [enc32s_get! _ _ (by simp; omega), getElem!_append_one _ _ _ (by omega)]
    by_cases h : 4 * xs.length ≤ p
    · rw [ite_neg (by omega), ite_pos h, show p % 4 = p - 4 * xs.length by omega]
    · rw [ite_pos (by omega), ite_neg h, enc32s_get! _ _ (by omega)]
  · rw [getElem!_list_out _ _ (by simp [enc32s_length]; omega), ite_pos (by omega),
      getElem!_list_out _ _ (by simp [encode32_length]; omega)]

theorem readBytes_encode32 (a : Array Byte) (o : Nat) (x : BitVec 32) (ho : o + 4 ≤ a.size)
    (h : ∀ r < 4, a[o + r]! = (encode 32 x)[r]!) : readBytes a o 4 = encode 32 x := by
  rw [readBytes_four _ _ ho]
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, encode32]
  rfl

/-- The `n1` bytes from byte `o1` of object `b1` and the `n2` bytes from byte `o2` of object
`b2` do not overlap. -/
def Apart (b1 o1 n1 b2 o2 n2 : Nat) : Prop := b1 ≠ b2 ∨ o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
