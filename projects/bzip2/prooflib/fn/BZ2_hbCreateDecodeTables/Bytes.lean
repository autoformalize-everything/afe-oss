module

public import ProofLib

/-!
# The arrays of `BZ2_hbCreateDecodeTables` in memory, and byte-level facts about them

* `wordsBytes`, `intBytes`, `natBytes`, `lenBytes`: how the C arrays `Int32 limit[]`, `base[]`,
  `perm[]` and `UChar length[]` sit in memory (32-bit little-endian words, one byte per length).
  `Int32` entries are `Int`s (`limit`, `base`) or `Nat`s (`perm`) mod `2 ^ 32`.
* Element `k` of an `Int32[]` is bytes `[4 k, 4 k + 4)`; two adjacent elements are the 8 bytes an
  `ldp`/`stp` of two `w` registers reads or writes (the decompiler lifts those to one 64-bit
  access). Element `j` of `UChar length[]` is byte `j` of `lenBytes`.

`wordsBytes_take`, `wordsBytes_drop` and `wordsBytes_set` generalise round 0's `codeBytes` facts
(`fn/BZ2_hbAssignCodes/Bytes.lean`) from `Array Nat` to a list of words.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64

/-- 32-bit words in memory, little-endian. -/
@[expose] def wordsBytes (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap leBytes32

/-- `Int32 limit[]` and `base[]` in memory: each entry mod `2 ^ 32` (two's complement). -/
@[expose] def intBytes (xs : Array Int) : List (BitVec 8) :=
  wordsBytes (xs.toList.map (BitVec.ofInt 32))

/-- `Int32 perm[]` in memory: each entry mod `2 ^ 32`. -/
@[expose] def natBytes (xs : Array Nat) : List (BitVec 8) :=
  wordsBytes (xs.toList.map (BitVec.ofNat 32))

/-- `UChar length[]` in memory: one byte per entry. -/
@[expose] def lenBytes (L : Array UInt8) : List (BitVec 8) := L.toList.map UInt8.toBitVec

theorem leBytes32_length (w : BitVec 32) : (leBytes32 w).length = 4 := rfl

@[simp] theorem wordsBytes_nil : wordsBytes [] = [] := rfl

@[simp] theorem wordsBytes_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    wordsBytes (w :: ws) = leBytes32 w ++ wordsBytes ws := by
  simp [wordsBytes]

theorem wordsBytes_append (xs ys : List (BitVec 32)) :
    wordsBytes (xs ++ ys) = wordsBytes xs ++ wordsBytes ys := by
  simp [wordsBytes, List.flatMap_append]

theorem wordsBytes_length (ws : List (BitVec 32)) : (wordsBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [wordsBytes_cons, List.length_append, ih, leBytes32_length,
      List.length_cons]; omega

theorem wordsBytes_take (ws : List (BitVec 32)) :
    ∀ k, (wordsBytes ws).take (4 * k) = wordsBytes (ws.take k) := by
  induction ws with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [wordsBytes_cons, List.take_succ_cons]
      rw [show 4 * (k + 1) = (leBytes32 w).length + 4 * k by rw [leBytes32_length]; omega]
      rw [List.take_length_add_append, ih]

theorem wordsBytes_drop (ws : List (BitVec 32)) :
    ∀ k, (wordsBytes ws).drop (4 * k) = wordsBytes (ws.drop k) := by
  induction ws with
  | nil => intro k; simp
  | cons w ws ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [wordsBytes_cons, List.drop_succ_cons]
      rw [show 4 * (k + 1) = (leBytes32 w).length + 4 * k by rw [leBytes32_length]; omega]
      rw [List.drop_length_add_append, ih]

/-- Word `k` is bytes `[4 k, 4 k + 4)`. -/
theorem wordsBytes_get (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ((wordsBytes ws).drop (4 * k)).take 4 = leBytes32 ws[k] := by
  rw [wordsBytes_drop, List.drop_eq_getElem_cons hk, wordsBytes_cons]
  exact List.take_left' (leBytes32_length _)

/-- Words `k` and `k + 1` are bytes `[4 k, 4 k + 8)`. -/
theorem wordsBytes_get2 (ws : List (BitVec 32)) (k : Nat) (hk : k + 1 < ws.length) :
    ((wordsBytes ws).drop (4 * k)).take 8 = leBytes32 ws[k] ++ leBytes32 ws[k + 1] := by
  rw [wordsBytes_drop, List.drop_eq_getElem_cons (by omega), wordsBytes_cons,
    List.drop_eq_getElem_cons (by simpa using hk), wordsBytes_cons]
  rw [← List.append_assoc]
  exact List.take_left' (by simp)

/-- Storing the word `v` at element `k`. -/
theorem wordsBytes_set (ws : List (BitVec 32)) (k : Nat) (v : BitVec 32) (hk : k < ws.length) :
    (wordsBytes ws).take (4 * k) ++ leBytes32 v ++ (wordsBytes ws).drop (4 * k + 4) =
      wordsBytes (ws.set k v) := by
  rw [show 4 * k + 4 = 4 * (k + 1) by omega, wordsBytes_take, wordsBytes_drop,
    List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte, wordsBytes_append, wordsBytes_cons, List.append_assoc]

/-- A 64-bit load of two little-endian words: the high word is the second one. -/
theorem word64_pair (a b : BitVec 32) :
    word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = b ++ a := by
  have ha := AtomSep.word32OfBytesLE_leBytes32 a
  have hb := AtomSep.word32OfBytesLE_leBytes32 b
  simp only [word64OfBytesLE, word32OfBytesLE, leBytes32, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.zero_add] at ha hb ⊢
  rw [ha, hb]

theorem pair_lo (lo hi : BitVec 32) :
    (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  simp [hi']
  omega

theorem pair_hi (lo hi : BitVec 32) :
    (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  simp [h1, h2]
  intro _
  exact hi'

/-- A 64-bit store of `lo ||| hi << 32` writes the two words `lo`, `hi`. -/
theorem leBytes64_pair (lo hi : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
      leBytes32 lo ++ leBytes32 hi := by
  rw [AtomSep.leBytes64_eq_append32, pair_lo, pair_hi]

theorem lenBytes_length (L : Array UInt8) : (lenBytes L).length = L.size := by
  simp [lenBytes]

/-- Byte `j` of `length` is `L[j]`. -/
theorem lenBytes_get (L : Array UInt8) (j : Nat) (hj : j < L.size) :
    ((lenBytes L).drop j).take 1 = [L[j]!.toBitVec] := by
  simp only [lenBytes]
  rw [← List.map_drop, ← List.map_take]
  have hj' : j < L.toList.length := by simpa using hj
  rw [List.drop_eq_getElem_cons hj']
  simp [getElem!_pos L j hj]

theorem intBytes_length (xs : Array Int) : (intBytes xs).length = 4 * xs.size := by
  simp [intBytes, wordsBytes_length]

theorem natBytes_length (xs : Array Nat) : (natBytes xs).length = 4 * xs.size := by
  simp [natBytes, wordsBytes_length]

/-- Entry `k` of `Int32 x[]` is bytes `[4 k, 4 k + 4)`. -/
theorem intBytes_get (xs : Array Int) (k : Nat) (hk : k < xs.size) :
    ((intBytes xs).drop (4 * k)).take 4 = leBytes32 (BitVec.ofInt 32 xs[k]!) := by
  rw [intBytes, wordsBytes_get _ k (by simpa using hk)]
  simp [getElem!_pos xs k hk]

/-- Entries `k`, `k + 1` of `Int32 x[]` are bytes `[4 k, 4 k + 8)`. -/
theorem intBytes_get2 (xs : Array Int) (k : Nat) (hk : k + 1 < xs.size) :
    ((intBytes xs).drop (4 * k)).take 8 =
      leBytes32 (BitVec.ofInt 32 xs[k]!) ++ leBytes32 (BitVec.ofInt 32 xs[k + 1]!) := by
  rw [intBytes, wordsBytes_get2 _ k (by simpa using hk)]
  simp [getElem!_pos xs k (by omega), getElem!_pos xs (k + 1) hk]

/-- Storing `v` mod `2 ^ 32` at entry `k` of `Int32 x[]`. -/
theorem intBytes_set (xs : Array Int) (k : Nat) (v : Int) (hk : k < xs.size) :
    (intBytes xs).take (4 * k) ++ leBytes32 (BitVec.ofInt 32 v) ++ (intBytes xs).drop (4 * k + 4) =
      intBytes (xs.setIfInBounds k v) := by
  rw [intBytes, wordsBytes_set _ k _ (by simpa using hk), intBytes]
  congr 1
  simp [Array.toList_setIfInBounds, List.map_set]

/-- Entry `k` of `Int32 perm[]` is bytes `[4 k, 4 k + 4)`. -/
theorem natBytes_get (xs : Array Nat) (k : Nat) (hk : k < xs.size) :
    ((natBytes xs).drop (4 * k)).take 4 = leBytes32 (BitVec.ofNat 32 xs[k]!) := by
  rw [natBytes, wordsBytes_get _ k (by simpa using hk)]
  simp [getElem!_pos xs k hk]

/-- Storing `v` mod `2 ^ 32` at entry `k` of `Int32 perm[]`. -/
theorem natBytes_set (xs : Array Nat) (k : Nat) (v : Nat) (hk : k < xs.size) :
    (natBytes xs).take (4 * k) ++ leBytes32 (BitVec.ofNat 32 v) ++ (natBytes xs).drop (4 * k + 4) =
      natBytes (xs.setIfInBounds k v) := by
  rw [natBytes, wordsBytes_set _ k _ (by simpa using hk), natBytes]
  congr 1
  simp [Array.toList_setIfInBounds, List.map_set]

/-- `a + 4 k + 4 = a + 4 (k + 1)`: a pointer stepping over one `Int32`. -/
theorem addr_step4 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (4 * k) + 4#64 = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 2

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
