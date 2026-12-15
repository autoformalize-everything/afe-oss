import BZ2_hbAssignCodes.RoundZero.HandProgram
import Bzip2LeanMLIR.Loop
import SSA.Projects.SLLVM.Tactic

/-!
# What the program denotes, region by region

For each region of `HbAssignCodes.hbAssignCodes`, a shallow `EffectM` function (`thenS`,
`innerS`, `outerS`, `mainS`) and a theorem that Lean-MLIR's `Com.denote` of the region *is* that
function. Nested regions stay as their `Com.denote`, so each theorem is about one region.

The proofs are `unfold_denote` and `rfl`. `unfold_denote` is Lean-MLIR's `simp_peephole` and
`simp_sllvm`, plus two things they need here: `LLVM.Op.icmp` is `MOp.icmp c ∘ .concrete` upstream
and simp's match reduction does not see through the `∘`, so the denotation of `icmp` stays a stuck
`match` until it is unfolded; and the results of effectful operations are bound as one-element
`HVector`s, which `bind_map_left` turns back into plain values so the valuation lookups reduce.
-/

namespace Bzip2LeanMLIR.HbAssignCodes

open LeanMLIR ScfFunctor

/-- Unfold `Com.denote` of a `Com` of `SScf` into `EffectM` code. -/
macro "unfold_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-- Values of the types `ts`. -/
abbrev HV (ts : List SScf.Ty) := HVector (fun t : SScf.Ty => TyDenote.toType t) ts

/-- `if.then`. -/
def thenS (code : SLLVM.Ptr) (idx : LLVM.IntW 64) (vec : LLVM.IntW 32) :
    EffectM (HV [SLLVM.Ty.bitvec 32]) := do
  (liftM (SLLVM.store (SLLVM.ptradd code (do let x' ← idx; PoisonOr.value (x' * BitVec.ofInt 64 4)))
    vec) : EffectM Unit)
  pure ((do
    let x' ← vec
    if x'.saddOverflow (BitVec.ofInt 32 1) = true then PoisonOr.poison
    else PoisonOr.value (x' + BitVec.ofInt 32 1)) ::ₕ .nil)

theorem thenBody_denote (code : SLLVM.Ptr) (idx : LLVM.IntW 64) (vec : LLVM.IntW 32) :
    thenBody.denote (Ctxt.Valuation.ofHVector (code ::ₕ idx ::ₕ vec ::ₕ .nil)) =
      thenS code idx vec := by
  simp only [thenBody]; unfold_denote; rfl

theorem elseBody_denote (code : SLLVM.Ptr) (idx : LLVM.IntW 64) (vec : LLVM.IntW 32) :
    elseBody.denote (Ctxt.Valuation.ofHVector (code ::ₕ idx ::ₕ vec ::ₕ .nil)) =
      (pure (vec ::ₕ .nil) : EffectM (HV [SLLVM.Ty.bitvec 32])) := by
  simp only [elseBody]; simp_peephole

/-- `thenBody_denote` for any valuation (so `rw` needs no unification against its shape). -/
theorem thenBody_denote' (V : Ctxt.Valuation ⟨ifTys⟩) :
    thenBody.denote V = thenS (V ⟨0, rfl⟩) (V ⟨1, rfl⟩) (V ⟨2, rfl⟩) := by
  simp only [thenBody]; unfold_denote; rfl

theorem elseBody_denote' (V : Ctxt.Valuation ⟨ifTys⟩) :
    elseBody.denote V = (pure (V ⟨2, rfl⟩ ::ₕ .nil) : EffectM (HV [SLLVM.Ty.bitvec 32])) := by
  simp only [elseBody]; simp_peephole

/-- `%idxprom`, the index `i` as the IR's `sext i32 %i.0 to i64`. -/
abbrev idx64 (i : Int) : LLVM.IntW 64 := PoisonOr.value (BitVec.signExtend 64 (BitVec.ofInt 32 i))

/-- One iteration of the inner loop, `for.body3` to `for.inc`. -/
def innerS (i : Int) (code len : SLLVM.Ptr) (n vec : LLVM.IntW 32) : EffectM (HV innerTys) := do
  let l ← (liftM (SLLVM.load (SLLVM.ptradd len (idx64 i)) 8) : EffectM (LLVM.IntW 8))
  let c ← (PoisonOr.getOrUB (do
    let x ← l
    let y' ← n
    PoisonOr.value (BitVec.ofBool (BitVec.zeroExtend 32 x == y'))) : EffectM (BitVec 1))
  let r ← if c = 1#1 then thenS code (idx64 i) vec else pure (vec ::ₕ .nil : HV [SLLVM.Ty.bitvec 32])
  pure (code ::ₕ len ::ₕ n ::ₕ r.head ::ₕ .nil)

set_option maxHeartbeats 4000000 in
/-- The `if`'s regions are unfolded in the same pass: rewriting under an `if` whose branches are
region denotations times out in `isDefEq` (see the README). -/
theorem innerBody_denote (i : Int) (code len : SLLVM.Ptr) (n vec : LLVM.IntW 32) :
    innerBody.denote (Ctxt.Valuation.ofHVector (i ::ₕ code ::ₕ len ::ₕ n ::ₕ vec ::ₕ .nil)) =
      innerS i code len n vec := by
  simp only [innerBody, thenBody, elseBody]; unfold_denote
  unfold innerS
  refine bind_congr fun l => ?_
  refine bind_congr fun c => ?_
  by_cases hc : c = 1#1
  · rw [if_pos hc, if_pos hc]
    refine bind_congr fun r => ?_
    rcases r with _ | ⟨r, _ | _⟩
    rfl
  · rw [if_neg hc, if_neg hc]
    rfl

/-- The inner loop as `forN` runs it. -/
abbrev innerF (i : Int) (v : HV innerTys) : EffectM (HV innerTys) :=
  innerBody.denote (Ctxt.Valuation.cons (t := SLLVM.Ty.int) i (Ctxt.Valuation.ofHVector v))

/-- One iteration of the outer loop: the inner loop, then `vec <<= 1`. -/
def outerS (n : Int) (code len : SLLVM.Ptr) (nIn : Nat) (vec : LLVM.IntW 32) :
    EffectM (HV outerTys) := do
  let r ← loopM innerF 0 nIn (code ::ₕ len ::ₕ PoisonOr.value (BitVec.ofInt 32 n) ::ₕ vec ::ₕ .nil)
  pure (code ::ₕ len ::ₕ nIn ::ₕ (do
    let x' ← r.getN 3
    if BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32) then PoisonOr.poison
    else PoisonOr.value (x' <<< BitVec.ofInt 32 1)) ::ₕ .nil)

theorem outerBody_denote (n : Int) (code len : SLLVM.Ptr) (nIn : Nat) (vec : LLVM.IntW 32) :
    outerBody.denote (Ctxt.Valuation.ofHVector (n ::ₕ code ::ₕ len ::ₕ nIn ::ₕ vec ::ₕ .nil)) =
      outerS n code len nIn vec := by
  simp only [outerBody]; unfold_denote
  rw [iterate_counterDecorator' _ innerF (by intro _ _; rfl), pure_bind]
  unfold outerS
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩
  rfl

/-- The outer loop as `forN` runs it. -/
abbrev outerF (i : Int) (v : HV outerTys) : EffectM (HV outerTys) :=
  outerBody.denote (Ctxt.Valuation.cons (t := SLLVM.Ty.int) i (Ctxt.Valuation.ofHVector v))

theorem iterate_outer (k : Nat) (i : Int) (x : EffectM (HV outerTys)) :
    (Nat.iterate (Scf.LoopBody.counterDecorator 1 (fun i v => v >>= fun v =>
        outerBody.denote (Ctxt.Valuation.cons (t := SLLVM.Ty.int) i (Ctxt.Valuation.ofHVector v))))
      k (i, x)).2 = x >>= loopM outerF i k :=
  iterate_counterDecorator outerF k i x

/-- The function. -/
def mainS (code len : SLLVM.Ptr) (mn mx a : LLVM.IntW 32) : EffectM (HV []) := do
  let lo ← (PoisonOr.getOrUB mn : EffectM (BitVec 32))
  let hi ← (PoisonOr.getOrUB mx : EffectM (BitVec 32))
  let al ← (PoisonOr.getOrUB a : EffectM (BitVec 32))
  let _ ← loopM outerF lo.toInt (hi.toInt + 1 - lo.toInt).toNat
    (code ::ₕ len ::ₕ (al.toInt - 0).toNat ::ₕ PoisonOr.value (BitVec.ofInt 32 0) ::ₕ .nil)
  pure .nil

theorem hbAssignCodes_denote (code len : SLLVM.Ptr) (mn mx a : LLVM.IntW 32) :
    hbAssignCodes.denote (Ctxt.Valuation.ofHVector (code ::ₕ len ::ₕ mn ::ₕ mx ::ₕ a ::ₕ .nil)) =
      mainS code len mn mx a := by
  simp only [hbAssignCodes]; unfold_denote
  unfold mainS
  refine bind_congr fun lo => bind_congr fun hi => bind_congr fun al => ?_
  rw [iterate_counterDecorator' _ outerF (by intro _ _; rfl)]
  rfl

end Bzip2LeanMLIR.HbAssignCodes
