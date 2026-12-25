import fn.BZ2_indexIntoF.Stack

/-!
The arithmetic invariant for the binary search in `bzlib.c:687-698`.  The
remaining L1 proof must connect this invariant to the lifted `bb4` operations
and to defined loads from the caller's `cftab`.
-/

namespace Bzip2.Bridge.Fn.BZ2_indexIntoF

/-- Every nonterminal iteration reads a midpoint strictly inside its current
interval.  In the terminal case it reads the lower endpoint. -/
theorem midpoint_bounds (lo hi : Nat) (hlo : lo < hi) (_hhi : hi ≤ 256) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 < hi ∧
      (hi - lo > 1 → lo < (lo + hi) / 2) := by
  constructor
  · omega
  constructor
  · omega
  · intro hgap
    omega

/-- Both outcomes of a nonterminal comparison strictly reduce the interval
width, and preserve the initial range. -/
theorem midpoint_progress (lo hi : Nat) (hlo : lo < hi) (hhi : hi ≤ 256)
    (hgap : 1 < hi - lo) (takeLower : Bool) :
    let mid := (lo + hi) / 2
    let nextLo := if takeLower then mid else lo
    let nextHi := if takeLower then hi else mid
    nextLo < nextHi ∧ nextHi ≤ 256 ∧ nextHi - nextLo < hi - lo := by
  have hb := midpoint_bounds lo hi hlo hhi
  dsimp
  cases takeLower <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals omega

end Bzip2.Bridge.Fn.BZ2_indexIntoF
