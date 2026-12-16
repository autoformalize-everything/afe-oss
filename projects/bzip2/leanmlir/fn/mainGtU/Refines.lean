import mainGtU.Run

/-!
# `mainGtU` refines the Oracle's `gt` (L2)

`mainGtU_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run by the track's
CFG semantics, and the Oracle's `gt` (`Bzip2.Oracle.Compress.MainSort`, private: `open private`).
The C's arguments `(i1, i2, block, quadrant, nblock, budget)` are `args a b pB pQ n pU`; the
memory holds the bytes `B` from `block` (`Blk`), the `UInt16`s `Q` from `quadrant` (`Quad`) and
the `Int32` `budget` at `budget` (`Bud`). Then the run has no UB and returns (`sem` is UB on a run
that never returns) the byte of `(gt B Q n a b budget).1`, the budget afterwards is
`(gt B Q n a b budget).2`, and nothing but the budget's four bytes changed (`Frame`).

The proof is `Run.lean`'s `pre0` from the state on entry: the first twelve comparisons, then the
rounds by induction on `k`. The Oracle's `gt` is `cont12` of its first twelve comparisons
(`gt_cont12`, `Oracle.lean`).
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open LeanMLIR Bzip2LeanMLIR.CFG

open private gt from Bzip2.Oracle.Compress.MainSort

/-- `mainGtU` (`blocksort.c:345-469`) refines the Oracle's `gt`: from a memory where `block`,
`quadrant` and `budget` hold the bytes `B`, the quadrant values `Q` and the `Int32` `budget`, with
`i1 = a` and `i2 = b` at most `nblock + 14` (the callers pass `ptr[j-h] + d` and `v + d` with
`d ≤ 15`, `blocksort.c:514-516`) and `I.Ok`'s bounds, the run returns the byte of
`(gt B Q nblock a b budget).1`, leaves the budget `(gt B Q nblock a b budget).2` and changes
nothing else, provided that budget is at least `-2^31` (each round's `(*budget)--`,
`blocksort.c:464`, is a signed decrement). -/
theorem mainGtU_refines (X : Env) (I : Inp) (hI : I.Ok) (s : GlobalState) (a b : Nat)
    (budget : Int) (hB : Blk s I.pB I.B) (hQ : Quad s I.pQ I.Q) (hU : Bud s I.pU budget)
    (hb1 : -2 ^ 31 ≤ budget) (hb2 : budget < 2 ^ 31) (ha : a ≤ I.n + 14) (hb : b ≤ I.n + 14)
    (hlo : -2 ^ 31 ≤ (gt I.B I.Q I.n a b budget).2) :
    ∃ s', (sem X (args a b I.pB I.pQ I.n I.pU) : StateT GlobalState PoisonOr _) s =
        .value (retv (gt I.B I.Q I.n a b budget).1, s') ∧
      Bud s' I.pU (gt I.B I.Q I.n a b budget).2 ∧ Frame s s' (BudW I) := by
  rw [gt_cont12] at hlo ⊢
  obtain ⟨m, s', h1, h2, h3⟩ := pre0 (X := X) hI
    (st := fn.init (env X) (args a b I.pB I.pQ I.n I.pU)) ⟨rfl, rfl, rfl, rfl⟩
    ⟨hB, hQ, hU, Frame.refl s _, hb1, hb2⟩ rfl rfl (by omega) (by omega) hlo
  exact ⟨s', Fn.run_of_runFuel (env X) fn _ s s' m _ h1, h2, h3⟩

end Bzip2LeanMLIR.Fn.mainGtU
