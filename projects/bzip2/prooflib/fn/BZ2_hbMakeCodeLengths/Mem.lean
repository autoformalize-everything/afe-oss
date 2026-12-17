module

public import ProofLib

/-!
# Memory of `BZ2_hbMakeCodeLengths`: 32-bit word arrays and bytes

* `wordsBytes ws`: the words `ws` as little-endian bytes; `natBytes F`: an `Int32[]` holding the
  naturals `F` mod `2 ^ 32` (the counts `freq[]`). Word `k` is bytes `[4 k, 4 k + 4)`
  (`wordsBytes_get`); storing a word is `List.set` (`wordsBytes_set`). These are copies of
  `fn/BZ2_hbCreateDecodeTables/Bytes.lean` (a task may not import or edit another function's
  directory for its own use beyond its callees; the shared library does not have them yet).
* The frame of the function: one `alloca` of 5176 bytes (`Decomp.lean`, `allocas := [5176]`,
  `sp + 0x18`), which holds `parent[516]` at offset 0, `weight[516]` at 2064 and `heap[260]` at
  4128 (`huffman.c:75-77`, `BZ_MAX_ALPHA_SIZE = 258`), then 8 bytes of padding.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64

/-- 32-bit words in memory, little-endian. -/
@[expose] def wordsBytes (ws : List (BitVec 32)) : List (BitVec 8) := ws.flatMap leBytes32

/-- `Int32 x[]` holding the naturals `xs` mod `2 ^ 32`. -/
@[expose] def natBytes (xs : Array Nat) : List (BitVec 8) :=
  wordsBytes (xs.toList.map (BitVec.ofNat 32))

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

/-- Word `k` is bytes `[4 k, 4 k + 4)`, with `getElem!`. -/
theorem wordsBytes_get! (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ((wordsBytes ws).drop (4 * k)).take 4 = leBytes32 ws[k]! := by
  rw [wordsBytes_get ws k hk, getElem!_pos ws k hk]

/-- Storing the word `v` at element `k`. -/
theorem wordsBytes_set (ws : List (BitVec 32)) (k : Nat) (v : BitVec 32) (hk : k < ws.length) :
    (wordsBytes ws).take (4 * k) ++ leBytes32 v ++ (wordsBytes ws).drop (4 * k + 4) =
      wordsBytes (ws.set k v) := by
  rw [show 4 * k + 4 = 4 * (k + 1) by omega, wordsBytes_take, wordsBytes_drop,
    List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte, wordsBytes_append, wordsBytes_cons, List.append_assoc]

theorem natBytes_length (xs : Array Nat) : (natBytes xs).length = 4 * xs.size := by
  simp [natBytes, wordsBytes_length]

/-- Entry `k` of `Int32 x[]` is bytes `[4 k, 4 k + 4)`. -/
theorem natBytes_get (xs : Array Nat) (k : Nat) (hk : k < xs.size) :
    ((natBytes xs).drop (4 * k)).take 4 = leBytes32 (BitVec.ofNat 32 xs[k]!) := by
  rw [natBytes, wordsBytes_get _ k (by simpa using hk)]
  simp [getElem!_pos xs k hk]

/-! ## Bytes of a word list split in three: the frame's arrays -/

/-- Bytes split at a multiple of 4 are the words split there. -/
theorem wordsBytes_split (ws : List (BitVec 32)) (k : Nat) :
    wordsBytes ws = wordsBytes (ws.take k) ++ wordsBytes (ws.drop k) := by
  rw [← wordsBytes_append, List.take_append_drop]

/-- Bytes of length `4 n` are the bytes of `n` words. -/
theorem exists_wordsBytes (bs : List (BitVec 8)) :
    ∀ n, bs.length = 4 * n → ∃ ws : List (BitVec 32), ws.length = n ∧ wordsBytes ws = bs := by
  intro n
  induction n generalizing bs with
  | zero =>
    intro h
    refine ⟨[], rfl, ?_⟩
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at h
    simp [h]
  | succ n ih =>
    intro h
    match bs, h with
    | b0 :: b1 :: b2 :: b3 :: rest, h =>
      simp only [List.length_cons] at h
      obtain ⟨ws, hl, hw⟩ := ih rest (by omega)
      refine ⟨(b3 ++ b2 ++ b1 ++ b0) :: ws, by simp [hl], ?_⟩
      rw [wordsBytes_cons, hw]
      have : leBytes32 (b3 ++ b2 ++ b1 ++ b0) = [b0, b1, b2, b3] := by
        unfold leBytes32
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide
      rw [this]
      rfl

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
