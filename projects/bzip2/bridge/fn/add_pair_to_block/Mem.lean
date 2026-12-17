import Bzip2.Bridge.Proofs.Ops

/-!
# `add_pair_to_block`: general facts about bytes, operations and `Int32`s

What the proof needs beyond `Bzip2.Bridge.Proofs.Ops`, none of it about `add_pair_to_block`:

* bytes: `writeBytes_size`, `writeBytes_get!` (a store, byte by byte), `readBytes_eq` and
  `readBytes_congr` (a load reads the bytes it covers and nothing else), `encode8`,
  `encode32_get!`, `decode_encode32`, `decodePtr_encodePtr`;
* operations: `run_loadPtr`, `run_lshr`, `run_sub_nsw`, next to `Ops.lean`'s `run_load`,
  `run_shl`, `run_add_nsw`;
* `Int32` facts as `Nat` facts, as in round 0's proof: `toInt_ofNat32`, `slt_ofNat32`,
  `saddOverflow_one`, `ssubOverflow_four`, ...

They belong in the shared library (`bridge/Bzip2/Bridge/Proofs/`), which a function task may not
change; the results record lists them under follow-ups. `writeBytes_get!`, `writeBytes_size`,
`decode_encode32`, `run_sub_nsw` and the `Int32` facts are also in
`fn/BZ2_hbCreateDecodeTables/Mem.lean` and `fn/BZ2_hbAssignCodes/Proof.lean`, which this
function may not import (they are not its callees).
-/

namespace Bzip2.Bridge.Fn.add_pair_to_block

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

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem toInt_setWidth64_ofNat32 (j : Nat) (h : j < 2 ^ 32) :
    ((BitVec.ofNat 32 j).setWidth 64).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem saddOverflow_one (v : Nat) (h : v + 1 < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) 1 = false := by
  have h1 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl
  rw [BitVec.saddOverflow, h1, toInt_ofNat32 v (by omega), toInt_ofNat32 1 (by omega)]
  simp
  omega

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ssubOverflow_four (v : Nat) (h : 4 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofNat 32 v) 4 = false := by
  have h4 : (4 : BitVec 32) = BitVec.ofNat 32 4 := rfl
  rw [BitVec.ssubOverflow, h4, toInt_ofNat32 v h2, toInt_ofNat32 4 (by omega)]
  simp
  omega

theorem ofNat_sub_four32 (v : Nat) (h : 4 ≤ v) :
    BitVec.ofNat 32 v - 4 = BitVec.ofNat 32 (v - 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem ofNat32_beq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
      intro h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact e this
    simp [this, e]

theorem setWidth8_ofNat32 (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end Bzip2.Bridge.Fn.add_pair_to_block
