module

public import fn.BZ2_hbAssignCodes.Spec

/-!
# Byte-level facts about `codeBytes` and `lengthBytes`

Element `j` of `Int32 code[]` is bytes `[4 j, 4 j + 4)` of `codeBytes`; storing a word there is
`Array.set!`. Element `j` of `UChar length[]` is byte `j` of `lengthBytes`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Bytes

open Arm64 Bzip2ProofLib.Spec

theorem leBytes32_length (w : BitVec 32) : (leBytes32 w).length = 4 := rfl

private theorem flatMap4_length (l : List Nat) :
    (l.flatMap fun v => leBytes32 (BitVec.ofNat 32 v)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, leBytes32_length,
      List.length_cons]; omega

theorem codeBytes_length (c : Array Nat) : (codeBytes c).length = 4 * c.size := by
  simp only [codeBytes, flatMap4_length, Array.length_toList]

private theorem flatMap4_take (l : List Nat) :
    ∀ j, (l.flatMap fun v => leBytes32 (BitVec.ofNat 32 v)).take (4 * j) =
      (l.take j).flatMap fun v => leBytes32 (BitVec.ofNat 32 v) := by
  induction l with
  | nil => intro j; simp
  | cons x xs ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.take_succ_cons]
      rw [show 4 * (j + 1) = (leBytes32 (BitVec.ofNat 32 x)).length + 4 * j by
        rw [leBytes32_length]; omega]
      rw [List.take_length_add_append, ih]

private theorem flatMap4_drop (l : List Nat) :
    ∀ j, (l.flatMap fun v => leBytes32 (BitVec.ofNat 32 v)).drop (4 * j) =
      (l.drop j).flatMap fun v => leBytes32 (BitVec.ofNat 32 v) := by
  induction l with
  | nil => intro j; simp
  | cons x xs ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.drop_succ_cons]
      rw [show 4 * (j + 1) = (leBytes32 (BitVec.ofNat 32 x)).length + 4 * j by
        rw [leBytes32_length]; omega]
      rw [List.drop_length_add_append, ih]

/-- Storing the word `v` at element `j` of `code`. -/
theorem codeBytes_write (c : Array Nat) (j v : Nat) (hj : j < c.size) :
    (codeBytes c).take (4 * j) ++ leBytes32 (BitVec.ofNat 32 v) ++
        (codeBytes c).drop (4 * j + 4) = codeBytes (c.set! j v) := by
  simp only [codeBytes, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  rw [show 4 * j + 4 = 4 * (j + 1) by omega, flatMap4_take, flatMap4_drop]
  have hj' : j < c.toList.length := by simpa using hj
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hj')]
  simp [List.flatMap_append, List.append_assoc]

/-- Byte `j` of `length` is `L[j]` mod `256`. -/
theorem lengthBytes_get (L : Array Nat) (j : Nat) (hj : j < L.size) :
    ((lengthBytes L).drop j).take 1 = [BitVec.ofNat 8 L[j]!] := by
  simp only [lengthBytes]
  rw [← List.map_drop, ← List.map_take]
  have hj' : j < L.toList.length := by simpa using hj
  rw [List.drop_eq_getElem_cons hj']
  simp [getElem!_pos L j hj]

theorem lengthBytes_length (L : Array Nat) : (lengthBytes L).length = L.size := by
  simp [lengthBytes]

end Bzip2ProofLib.Bytes
