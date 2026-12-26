import Bzip2.Proofs.Compress.Fallback.Insertion

/-!
# The Oracle's insertion loops in the C iteration order

The inner loop tests the next key before each shift. The outer loop counts down
from the last insertion index, so we describe its remaining work by a count.
-/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Proofs.Compress.Fallback.Insertion
open Bzip2.Proofs.Compress.Fallback.Arrays (forIn_range_inv)
open private simpleSort from Bzip2.Oracle.Compress.FallbackSort

theorem shiftLoop_step (p eclass : Array Nat) (hi g ec j : Nat) :
    shiftLoop p eclass hi g ec j =
      if j ≤ hi ∧ eclass[p[j]!]! < ec then
        shiftLoop (p.set! (j - g) p[j]!) eclass hi g ec (j + g)
      else (p, j) := by
  let body := fun (_ : Unit) (s : Array Nat × Nat) =>
    if (decide (s.2 ≤ hi) && decide (ec > eclass[s.1[s.2]!]!)) = true then
      pure (f := Id) (ForInStep.yield (s.1.set! (s.2 - g) s.1[s.2]!, s.2 + g))
    else pure (ForInStep.done s)
  change Lean.Loop.forIn Lean.Loop.mk (p, j) body = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  have hb : body () (p, j) = if j ≤ hi ∧ eclass[p[j]!]! < ec then
      pure (f := Id) (ForInStep.yield (p.set! (j - g) p[j]!, j + g))
    else pure (ForInStep.done (p, j)) := by
    simp only [body, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
  rw [hb]
  split <;> rfl

/-- Insert at `lo + n - 1` down to `lo`, with gap `g`. -/
def pass (eclass : Array Nat) (lo hi g : Nat) : Nat → Array Nat → Array Nat
  | 0, p => p
  | n + 1, p => pass eclass lo hi g n (shift p eclass hi g (lo + n))

theorem forIn_pass (p eclass : Array Nat) (lo hi g n : Nat)
    (hn : n = 0 ∨ lo + n + g = hi + 1) :
    Id.run (forIn [0:n] p fun off q =>
      pure (ForInStep.yield (shift q eclass hi g (hi - g - off)))) =
      pass eclass lo hi g n p := by
  have h := forIn_range_inv
    (fun off q => pure (ForInStep.yield (shift q eclass hi g (hi - g - off))))
    (fun off q => pass eclass lo hi g (n - off) q = pass eclass lo hi g n p) n
    (by
      intro off q hoff hq
      refine ⟨_, rfl, ?_⟩
      rw [show n - off = n - (off + 1) + 1 by omega, pass,
        show lo + (n - (off + 1)) = hi - g - off by omega] at hq
      exact hq) p rfl
  rw [Nat.sub_self, pass] at h
  exact h

theorem simpleSort_passes (p eclass : Array Nat) (lo hi : Nat) :
    simpleSort p eclass lo hi =
      pass eclass lo hi 1 (hi - lo) (pass eclass lo hi 4 (hi - lo - 3) p) := by
  rw [simpleSort_eq]
  have e : simple p eclass lo hi = if hi - lo > 3 then
      Id.run (forIn [0:hi - lo] (Id.run (forIn [0:hi - lo - 3] p fun off q =>
          pure (ForInStep.yield (shift q eclass hi 4 (hi - 4 - off))))) fun off q =>
        pure (ForInStep.yield (shift q eclass hi 1 (hi - 1 - off))))
      else Id.run (forIn [0:hi - lo] p fun off q =>
        pure (ForInStep.yield (shift q eclass hi 1 (hi - 1 - off)))) := rfl
  rw [e]
  split
  · rw [forIn_pass _ _ lo _ _ _ (by omega), forIn_pass _ _ lo _ _ _ (by omega)]
  · rw [forIn_pass _ _ lo _ _ _ (by omega), show hi - lo - 3 = 0 by omega, pass]

end Bzip2.Bridge.Fn.fallbackSimpleSort
