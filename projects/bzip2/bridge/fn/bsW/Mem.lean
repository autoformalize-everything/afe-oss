import Bzip2.Bridge.Proofs.Ops

/-!
# `bsW`: general facts about bytes, operations and `Int32`s

What the proof needs beyond `Bzip2.Bridge.Proofs.Ops`, none of it about `bsW`:

* bytes: `writeBytes_size`, `writeBytes_get!` (a store, byte by byte), `readBytes_eq` and
  `readBytes_congr` (a load reads the bytes it covers and nothing else), `encode8`,
  `encode32_length`, `encode32_get!`, `decode_encode32`, `decodePtr_encodePtr`,
  `readBytes_four_eq`;
* operations: `run_loadPtr`, `run_lshr`, `run_sub_nsw`, next to `Ops.lean`'s `run_load`,
  `run_shl`, `run_add_nsw`;
* `Int32` facts as `Nat` facts: `toInt_ofNat32`, `sle_ofNat32`, `saddOverflow_ofNat32`,
  `ssubOverflow_ofNat32`, `ofNat_add32`, `ofNat_sub32`, ...

They belong in the shared library (`bridge/Bzip2/Bridge/Proofs/`), which a function task may not
change; the results record lists them under follow-ups. Most are restated from
`fn/add_pair_to_block/Mem.lean` (with the same proofs), which this function may not import (it is
not a callee).
-/

namespace Bzip2.Bridge.Fn.bsW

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

theorem decodePtr_encodePtr (p : Ptr) : decodePtr (encodePtr p) = some p := by
  simp [encodePtr, decodePtr, List.range_succ]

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

/-! ## Operations -/

theorem run_loadPtr {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {p : Ptr}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : decodePtr (readBytes obj.bytes o.toNat 8) = some p) :
    (loadPtr (.mem b o) align).run m = .ok (p, m) := by
  unfold loadPtr
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  simp only [hv]
  rfl

theorem run_lshr {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (lshr a b).run m = .ok (a >>> b.toNat, m) := by
  simp [lshr, show ¬ w ≤ b.toNat by omega]
  rfl

theorem run_sub_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.ssubOverflow a b) :
    (sub true false a b).run m = .ok (a - b, m) := by
  simp [sub, h]
  rfl

/-! ## `Int32` facts as `Nat` facts -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem toNat_ofNat32 (j : Nat) (h : j < 2 ^ 32) : (BitVec.ofNat 32 j).toNat = j := by
  simp only [BitVec.toNat_ofNat]
  omega

/-- `a ≤ b` on two non-negative `Int32`s. -/
theorem sle_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

/-- `a + b` does not overflow as a signed 32-bit sum. -/
theorem saddOverflow_ofNat32 (a b : Nat) (h : a + b < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32 a (by omega), toInt_ofNat32 b (by omega)]
  simp
  omega

/-- `a - b` does not overflow as a signed 32-bit difference, for `b ≤ a`. -/
theorem ssubOverflow_ofNat32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
  rw [BitVec.ssubOverflow, toInt_ofNat32 a ha, toInt_ofNat32 b (by omega)]
  simp
  omega

theorem ofNat_add32 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ofNat_sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! The literals `1`, `8` and `32` of the lifted code are not syntactically `BitVec.ofNat 32 _`:
the forms the lifted code uses. -/

theorem sle_eight (l : Nat) (hl : l < 2 ^ 31) :
    BitVec.sle (8 : BitVec 32) (BitVec.ofNat 32 l) = decide (8 ≤ l) :=
  sle_ofNat32 8 l (by omega) hl

theorem saddOverflow_one (a : Nat) (h : a + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 a) 1 = false :=
  saddOverflow_ofNat32 a 1 h

theorem ofNat_add_one32 (a : Nat) : BitVec.ofNat 32 a + 1 = BitVec.ofNat 32 (a + 1) :=
  ofNat_add32 a 1

theorem ssubOverflow_eight (l : Nat) (h : 8 ≤ l) (hl : l < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofNat 32 l) 8 = false :=
  ssubOverflow_ofNat32 l 8 h hl

theorem ofNat_sub_eight32 (l : Nat) (h : 8 ≤ l) (hl : l < 2 ^ 32) :
    BitVec.ofNat 32 l - 8 = BitVec.ofNat 32 (l - 8) :=
  ofNat_sub32 l 8 h hl

theorem ssubOverflow_thirtytwo (r : Nat) (h : r ≤ 32) :
    BitVec.ssubOverflow (32 : BitVec 32) (BitVec.ofNat 32 r) = false :=
  ssubOverflow_ofNat32 32 r h (by omega)

theorem thirtytwo_sub32 (r : Nat) (h : r ≤ 32) :
    (32 : BitVec 32) - BitVec.ofNat 32 r = BitVec.ofNat 32 (32 - r) :=
  ofNat_sub32 32 r h (by omega)

end Bzip2.Bridge.Fn.bsW
