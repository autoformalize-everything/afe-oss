import Mathlib.Tactic.Linarith
import Bzip2.Oracle.Compress.Huffman

/-!
# The Oracle's loops as folds

The same definitions as PR #62 (`bridge/Bzip2/Bridge/Proofs/HbAssignCodes.lean`) and
`Bzip2.Proofs.Huffman.Codes.assignStep`, copied in round 0, when this library could not import
the `v4.36.0` project (it can since the Lean 4.36 port): `innerFold` is the inner loop over symbols `j ..< j + r` for length `n`,
`outerFold` the outer loop over lengths `n ..< n + s`, each from any codes and `vec`.
-/

namespace Bzip2LeanMLIR

/-- One symbol of the inner loop of `assignCodes` for length `n`
(`Bzip2.Proofs.Huffman.Codes.assignStep`). -/
def assignStep (length : Array Nat) (n : Nat) (b : Array Nat × Nat) (i : Nat) :
    Array Nat × Nat :=
  if (length[i]! == n) = true then (b.1.set! i b.2, b.2 + 1) else b

/-- The inner loop over symbols `j ..< j + r`. -/
def innerFold (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' j r).foldl (assignStep L n) b

/-- The outer loop over lengths `n ..< n + s`, `a` symbols each. -/
def outerFold (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) : Array Nat × Nat :=
  (List.range' n s).foldl (fun b n => let r := innerFold L n 0 a b; (r.1, r.2 <<< 1)) b

theorem innerFold_zero (L : Array Nat) (n j : Nat) (b : Array Nat × Nat) :
    innerFold L n j 0 b = b := rfl

theorem innerFold_succ (L : Array Nat) (n j r : Nat) (b : Array Nat × Nat) :
    innerFold L n j (r + 1) b = innerFold L n (j + 1) r (assignStep L n b j) := by
  simp [innerFold, List.range'_succ]

theorem outerFold_zero (L : Array Nat) (a n : Nat) (b : Array Nat × Nat) :
    outerFold L a n 0 b = b := rfl

theorem outerFold_succ (L : Array Nat) (a n s : Nat) (b : Array Nat × Nat) :
    outerFold L a n (s + 1) b =
      outerFold L a (n + 1) s ((innerFold L n 0 a b).1, (innerFold L n 0 a b).2 <<< 1) := by
  simp [outerFold, List.range'_succ]

theorem innerFold_size (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).1.size = b.1.size := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih =>
    intro j b
    rw [innerFold_succ, ih]
    unfold assignStep
    split <;> simp

theorem innerFold_vec (L : Array Nat) (n : Nat) :
    ∀ r j (b : Array Nat × Nat), (innerFold L n j r b).2 ≤ b.2 + r := by
  intro r
  induction r with
  | zero => intro j b; simp [innerFold]
  | succ r ih =>
    intro j b
    rw [innerFold_succ]
    refine (ih _ _).trans ?_
    unfold assignStep
    split <;> simp; omega

end Bzip2LeanMLIR
