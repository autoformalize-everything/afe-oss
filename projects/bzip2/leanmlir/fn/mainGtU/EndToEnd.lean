import mainGtU.Refines
import Bzip2.Proofs.Compress.MainSort.Gt
import Bzip2.Proofs.Compress.Fallback.Sort

/-!
# `mainGtU` end to end (L4)

`mainGtU_spec` chains `mainGtU_refines` (L2) to the specification through the project's
`Oracle ⊑ Spec` theorem for `gt`, `Bzip2.Proofs.Compress.MainSort.Gt.gt_sound`
(`Basic.GtSound`): for a block `w` of 10000 bytes or more, `block` its copy with the 34 bytes after
the end (`Ext`), `quadrant` values the sort may rely on (`QuadOk`) and two starts `x`, `y` whose
rotations agree on the first `d ≤ 15` bytes, the C, called at `x + d` and `y + d` as
`mainSimpleSort` does (`blocksort.c:514`), answers "greater" only if the rotation at `x` is not
below the one at `y` in the specification's order of rotations (`Bzip2.Spec.Bwt.le`, the order
`Bzip2.Spec.Bwt.sortedRotations` sorts by), "not greater" only if it is not above, and only lowers
the budget. `Fallback.Sort.key_rotation` turns the project's `rot` into the specification's
`Bzip2.Spec.Bwt.key (Bzip2.Spec.Bwt.rotation …)`.
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Proofs.Compress.MainSort.Basic Bzip2.Proofs.Bwt.Prefixes

open private gt from Bzip2.Oracle.Compress.MainSort

/-- Rotations in the project's order (`rot`) are in the specification's (`Bzip2.Spec.Bwt.le`). -/
theorem le_of_rot_le {w : ByteArray} {x y : Nat} (h : rot w x ≤ rot w y) :
    Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList x)
      (Bzip2.Spec.Bwt.rotation w.data.toList y) := by
  show ¬ Bzip2.Spec.Bwt.key _ < Bzip2.Spec.Bwt.key _
  rw [Bzip2.Proofs.Compress.Fallback.Sort.key_rotation,
    Bzip2.Proofs.Compress.Fallback.Sort.key_rotation]
  exact not_lt.2 h

/-- `mainGtU` (`blocksort.c:345-469`) end to end: for the block `w` (`nblock = w.size ≥ 10000`
bytes), `block` holding `w` and its first 34 bytes again (`Ext`), `quadrant` holding quadrant
values the sort may rely on (`QuadOk`), and two starts `x`, `y < nblock` whose rotations agree
on their first `d ≤ 15` bytes, the call `mainGtU(x + d, y + d, block, quadrant, nblock, budget)`
has no UB and returns `c` (as a byte), with the budget `bud'` afterwards and nothing else
changed, where `c = true` only if the rotation at `y` is not above the one at `x` and
`c = false` only if the rotation at `x` is not above the one at `y` (`Bzip2.Spec.Bwt.le` of
`Bzip2.Spec.Bwt.rotation`), `bud' ≤ budget`, and `(c, bud')` is the Oracle's `gt`. -/
theorem mainGtU_spec (X : Env) (w : ByteArray) (I : Inp) (hI : I.Ok) (hn : I.n = w.size)
    (hw : 10000 ≤ w.size) (hext : Ext w I.B) (hq : QuadOk w I.Q) (s : GlobalState)
    (x y d : Nat) (budget : Int) (hx : x < w.size) (hy : y < w.size) (hd : d ≤ 15)
    (hpre : pre w d x = pre w d y) (hB : Blk s I.pB I.B) (hQ : Quad s I.pQ I.Q)
    (hU : Bud s I.pU budget) (hb1 : -2 ^ 31 ≤ budget) (hb2 : budget < 2 ^ 31)
    (hlo : -2 ^ 31 ≤ (gt I.B I.Q I.n (x + d) (y + d) budget).2) :
    ∃ s' c bud',
      (sem X (args (x + d) (y + d) I.pB I.pQ I.n I.pU) : StateT GlobalState PoisonOr _) s =
        .value (retv c, s') ∧ Bud s' I.pU bud' ∧ Frame s s' (BudW I) ∧
      (c = true → Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList y)
        (Bzip2.Spec.Bwt.rotation w.data.toList x)) ∧
      (c = false → Bzip2.Spec.Bwt.le (Bzip2.Spec.Bwt.rotation w.data.toList x)
        (Bzip2.Spec.Bwt.rotation w.data.toList y)) ∧
      bud' ≤ budget ∧ (c, bud') = gt I.B I.Q I.n (x + d) (y + d) budget := by
  obtain ⟨s', h1, h2, h3⟩ := mainGtU_refines X I hI s (x + d) (y + d) budget hB hQ hU hb1 hb2
    (by omega) (by omega) hlo
  obtain ⟨g1, g2, g3⟩ :=
    Bzip2.Proofs.Compress.MainSort.Gt.gt_sound w I.B I.Q x y d budget hw hext hq hx hy hd hpre
  rw [← hn] at g1 g2 g3
  exact ⟨s', _, _, h1, h2, h3, fun h => le_of_rot_le (g1 h), fun h => le_of_rot_le (g2 h), g3,
    rfl⟩

end Bzip2LeanMLIR.Fn.mainGtU
