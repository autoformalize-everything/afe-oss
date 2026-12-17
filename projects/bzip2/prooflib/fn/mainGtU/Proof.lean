import fn.mainGtU.Spec
import fn.mainGtU.Oracle
import fn.mainGtU.Machine

/-!
# `mainGtU` (`blocksort.c:345-469`) over its AArch64 machine code

`mainGtU_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call rule, over the
trusted `Arm64` semantics) for the 684 bytes clang emits for the function, with
`Spec.mainGtUSpec` as pre- and postcondition: `x0` is the Oracle's
`Bzip2.Oracle.Compress.MainSort.gt` answer on the bytes of `block` and the entries of `quadrant`,
and `*budget` holds the budget `gt` returns, mod `2 ^ 32`.

How it is proved: `mainGtU_model` (`Machine.lean`) is the same contract with `Model.gtRun` in place
of the Oracle (a Lean `module` cannot import the Oracle), and `Oracle.gt_eq_gtRun_mem` shows that
the Oracle's `gt` on the decoded memory is `gtRun` of the memory's reads, for every input.
`spec_eq` puts the two together.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Atoms.Blocksort

/-- The contract with the Oracle's `gt` is the contract with `gtRun`, the budget read as an
`Int32`. -/
theorem spec_eq (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bv : BitVec 32)
    (dqB dqQ : Dfrac) :
    mainGtUSpec B Q a b n bv dqB dqQ = modelSpec B Q a b n bv.toInt dqB dqQ := by
  unfold mainGtUSpec modelSpec
  rw [gt_eq_gtRun_mem, BitVec.ofInt_toInt]

/-- **`mainGtU`, as compiled by clang -O2 for AArch64, computes the Oracle's `gt`.** For every
placement `pl` of the function's code atom (the 684 bytes of `.text.mainGtU` in `blocksort.o`) and
every input its caller `mainSimpleSort` can give it (`8 ≤ nblock`, `nblock + 8 < 2 ^ 31`,
`i1, i2 ≤ nblock + 14`, `block` and `quadrant` with at least `nblock + 34` entries, `*budget` any
`Int32`; `block`, `quadrant` and `budget` disjoint because they are separate resources), a call
that follows AAPCS64 returns to `x30` with the callee-saved registers and `sp` preserved, all
other memory unchanged, `block` and `quadrant` unchanged, `x0` the C `Bool` of
`(gt (byteArrayOf B) (quadOf Q) nblock i1 i2 budget).1` and `*budget` its `.2` mod `2 ^ 32`.
`AbiCallOk` is total: the call does return. -/
theorem mainGtU_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (B : List (BitVec 8)) (Q : List (BitVec 16)) (a b n : Nat) (bv : BitVec 32) (dqB dqQ : Dfrac)
    (hn8 : 8 ≤ n) (hn : n + 8 < 2 ^ 31) (han : a ≤ n + 14) (hbn : b ≤ n + 14)
    (hB : n + 34 ≤ B.length) (hQ : n + 34 ≤ Q.length) :
    AbiCallOk onExit (pl.atomAddr mainGtUAtom.id) (CodeAtomLoaded mainGtUAtom pl)
      (mainGtUSpec B Q a b n bv dqB dqQ).toAbiSpec := by
  rw [spec_eq]
  exact mainGtU_model onExit pl B Q a b n bv.toInt dqB dqQ hn8 hn han hbn hB hQ

end Bzip2ProofLib.Fn.mainGtU
