import SSA.Projects.SLLVM.Dialect
import SSA.Projects.SLLVM.Tactic
import SSA.Projects.Scf.ScfFunctor

/-!
# `Scf` over `SLLVM`

Lean-MLIR's structured control flow (`ScfFunctor.Scf`) is a functor over a base dialect that has
types denoting exactly `Bool`, `Int` and `Nat` (`HasBool`, `HasInt`, `HasNat`). Upstream `SLLVM`
has none; patch `0002` adds `bool`, `int` and `nat`, and these instances plug them in.
`SScf` is the resulting dialect: LLVM arithmetic, SLLVM memory, and `scf` loops and branches.

`Expr`s are built with `op`, which fills in the signature proofs: the arguments are typed
de Bruijn indices into the context, most recent binding first.
-/

namespace Bzip2LeanMLIR

open LeanMLIR ScfFunctor

instance : HasBool SLLVM where ty := .bool
instance : HasInt SLLVM where ty := .int
instance : HasNat SLLVM where ty := .nat

/-- LLVM arithmetic and SLLVM memory, with `scf` control flow on top. -/
abbrev SScf := Scf SLLVM

instance : DecidableEq SScf.Ty := inferInstanceAs (DecidableEq SLLVM.Ty)

/-- An expression of `SScf`: operation `o` applied to the variables `args`, with regions
`regs`. Its effect is `impure`, which every `Com` here is. -/
@[simp_denote]
def op {Γ : Ctxt SScf.Ty} (o : SScf.Op)
    (args : HVector Γ.Var (DialectSignature.sig o))
    (regs : HVector (fun t : Ctxt SScf.Ty × List SScf.Ty => Com SScf t.1 .impure t.2)
      (DialectSignature.regSig o) := by exact HVector.nil) :
    Expr SScf Γ .impure (DialectSignature.returnTypes o) :=
  Expr.mk o rfl (EffectKind.le_impure _) args regs

/-- A base-dialect (`SLLVM`) operation, as an `SScf` operation. -/
abbrev b (o : SLLVM.Op) : SScf.Op :=
  @Scf.Op.coe SLLVM.Op SLLVM.Ty SLLVM.m _ (show DialectSignature SLLVM from inferInstance)
    (show DialectDenote SLLVM from inferInstance) o

/-- `scf.for` carrying values of types `ts`. -/
abbrev forN (ts : List SScf.Ty) : SScf.Op :=
  @Scf.Op.forN SLLVM.Op SLLVM.Ty SLLVM.m _ (show DialectSignature SLLVM from inferInstance)
    (show DialectDenote SLLVM from inferInstance) ts

/-- `scf.if` taking values of types `ts` into its regions and returning `ts'`. -/
abbrev ifN (ts ts' : List SScf.Ty) : SScf.Op :=
  @Scf.Op.ifN SLLVM.Op SLLVM.Ty SLLVM.m _ (show DialectSignature SLLVM from inferInstance)
    (show DialectDenote SLLVM from inferInstance) ts ts'

end Bzip2LeanMLIR
