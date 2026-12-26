import Bzip2.Bridge.Proofs.Ops

/-!
# `prepare_new_block`: general facts about bytes, memory and `Int32`s

What the proof needs beyond `Bzip2.Bridge.Proofs.Ops`, none of it about `prepare_new_block`:

* bytes: `writeBytes_size`, `writeBytes_get!` (a store, byte by byte), `readBytes_eq` and
  `readBytes_congr` (a load reads the bytes it covers and nothing else), `encode8`,
  `encode32_length`, `encode32_get!`, `decode_encode32`, `readBytes_four_eq`;
* memory: `lt_size_of_get?`, `set!_self`, `get?_set!_self`, `set!_set!_self`;
* `Int32` facts as `Nat` facts, as in round 0's proof: `toInt_ofNat32`, `slt_ofNat32`,
  `toInt_signExtend_ofNat32`, `saddOverflow_one`, `ofNat_add_one32`.

They belong in the shared library (`bridge/Bzip2/Bridge/Proofs/`), which a function task may not
change; the results record lists them under follow-ups. The same lemmas are in
`fn/add_pair_to_block/Mem.lean` and `fn/add_pair_to_block/Layout.lean` (and some in
`fn/BZ2_hbAssignCodes/Proof.lean`), which this function may not import (they are not its
callees).
-/

namespace Bzip2.Bridge.Fn.prepare_new_block

open Bzip2.Bridge

/-! ## Bytes -/

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

/-- A store, byte by byte: the bytes from `o` are `bs`, the others as they were. -/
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

/-- A load reads the bytes it covers, one by one. -/
theorem readBytes_eq (a : Array Byte) (o n : Nat) (h : o + n ≤ a.size) :
    readBytes a o n = (List.range n).map fun i => a[o + i]! := by
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList, List.getElem_map, List.getElem_range]
    rw [getElem!_pos a (o + i) (by omega)]

/-- Two arrays that agree on the bytes `[o, o + n)` read the same there. -/
theorem readBytes_congr (a b : Array Byte) (o n : Nat) (ha : o + n ≤ a.size)
    (hb : o + n ≤ b.size) (h : ∀ i < n, a[o + i]! = b[o + i]!) :
    readBytes a o n = readBytes b o n := by
  rw [readBytes_eq a o n ha, readBytes_eq b o n hb]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem encode8 (v : BitVec 8) : encode 8 v = [.val v] := by
  simp [encode]

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

theorem encode32_get! (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (encode 32 v)[k]! = .val (v.extractLsb' (8 * k) 8) := by
  rw [encode32]
  interval_cases k <;> rfl

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-- The bytes of a 32-bit value, read back from an array that holds them. -/
theorem readBytes_four_eq (a : Array Byte) (o : Nat) (v : BitVec 32) (ho : o + 4 ≤ a.size) :
    readBytes a o 4 = encode 32 v ↔ ∀ k < 4, a[o + k]! = .val (v.extractLsb' (8 * k) 8) := by
  rw [readBytes_eq a o 4 ho, encode32]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true, Nat.add_zero]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ k hk
    interval_cases k
    · simpa using h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨by simpa using h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩

/-! ## Memory -/

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

theorem set!_self {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : m.set! b o = m := by
  have hlt := lt_size_of_get? h
  have : m[b] = o := by simpa [hlt] using h
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    by_cases hi : b = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

theorem get?_set!_self {m : Mem} {b : Nat} (hb : b < m.size) (o : Obj) :
    (m.set! b o)[b]? = some o := by
  simp [Array.set!, hb]

theorem set!_set!_self (m : Mem) (b : Nat) (o o' : Obj) :
    (m.set! b o).set! b o' = m.set! b o' := by
  simp [Array.set!]

/-! ## `Int32` facts as `Nat` facts -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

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

end Bzip2.Bridge.Fn.prepare_new_block
