import Bzip2.Oracle.Compress.Huffman
import fn.BZ2_hbMakeCodeLengths.Spec
import fn.BZ2_hbMakeCodeLengths.Machine

/-!
# `BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) over its AArch64 machine code

`hbMakeCodeLengths_refines` is the result: a `StrictAbiCallOk` contract (ProofLib's AAPCS64 call rule,
over the trusted `Arm64.Step` semantics) for the 960 bytes clang emits for the function, with
`Spec.hbMakeCodeLengthsSpec` as pre- and postcondition: `len` ends up holding the Oracle's
`makeCodeLengths freq maxLen`.

How it is proved: `hbMakeCodeLengths_model` (`Machine.lean`) is the same contract with the
lengths written as `Model.mcl` (a Lean `module` cannot import the Oracle). `mcl` is the Oracle's
`makeCodeLengths` copied, so the two are equal by definition (`makeCodeLengths_eq_mcl`) and the
contracts are the same (`spec_eq`).
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths
open Bzip2.Oracle.Compress.Huffman

/-- The Oracle's `makeCodeLengths` is the model's `mcl`, its copy. -/
theorem makeCodeLengths_eq_mcl (F : Array Nat) (maxLen : Nat) :
    makeCodeLengths F maxLen = mcl F maxLen := rfl

/-- The contract with the Oracle's lengths is the one with the model's. -/
theorem spec_eq (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac) :
    hbMakeCodeLengthsSpec F maxLen sN dq = modelSpec F maxLen sN dq := by
  unfold hbMakeCodeLengthsSpec modelSpec
  rw [makeCodeLengths_eq_mcl]

/-- **`BZ2_hbMakeCodeLengths`, as compiled by clang -O2 for AArch64, computes the Oracle's code
lengths.** For every placement `pl` of the function's code atom (the 960 bytes of
`.text.BZ2_hbMakeCodeLengths` in `huffman.o`) and every input with

* `1 ≤ alphaSize ≤ 258` (`BZ_MAX_ALPHA_SIZE`: the sizes of `heap`, `weight` and `parent`; the
  two `AssertH` tests, `huffman.c:98` and `112`, then always pass),
* the counts summing to at most `2 ^ 22` (so the weights `freq[i] << 8` of `huffman.c:80` and
  their sums `ADDWEIGHTS`, `huffman.c:29-31`, stay below `2 ^ 31`: no `Int32` overflow), and
* `15 ≤ maxLen < 2 ^ 31` (the outer loop ends: each trip that finds a length above `maxLen`
  lowers the leaves' total count),

a call that follows AAPCS64 does not fault, returns to `x30` with the callee-saved registers and
`sp` preserved and all other memory unchanged, `freq` unchanged and `len` holding
`makeCodeLengths freq maxLen`. `StrictAbiCallOk` is total: the call does return.

Hypotheses on the context `ctx` (persistent): the code atom is loaded (`hcode`), so are the
linker's veneers for its calls, if any (`hven`), and the C library's `memset`, at the address the
link gives its symbol, meets `memsetSpec sN` (`hmemset`). `len`, `freq` and the stack frame are
disjoint because they are separate resources of the precondition. -/
theorem hbMakeCodeLengths_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (F : Array Nat) (maxLen sN : Nat) (dq : Dfrac)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (h15 : 15 ≤ maxLen) (hmax : maxLen < 2 ^ 31)
    (hcode : ctx ⊢ CodeAtomLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hmemset : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "memset") (memsetSpec sN)) :
    StrictAbiCallOk onExit (pl.atomAddr bZ2_hbMakeCodeLengthsAtom.id) ctx
      (hbMakeCodeLengthsSpec F maxLen sN dq).toAbiSpec := by
  rw [spec_eq F maxLen sN dq]
  exact hbMakeCodeLengths_model onExit pl ctx F maxLen sN dq hα hα258 hsum h15 hmax hcode hven
    hmemset

/-- `hbMakeCodeLengths_refines` with the limit the compressor passes (`compress.c:450-451`: 17,
the Oracle's `maxCodeLen`, which the Oracle's `choose` passes too): the case of the
`Oracle ⊑ Spec` theorem `Bzip2.Proofs.Huffman.Tables.table_lengths` of `../proofs`. -/
theorem hbMakeCodeLengths_refines_maxCodeLen (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (F : Array Nat) (sN : Nat)
    (dq : Dfrac) (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hsum : F.toList.sum ≤ 2 ^ 22)
    (hcode : ctx ⊢ CodeAtomLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded bZ2_hbMakeCodeLengthsAtom pl)
    (hmemset : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "memset") (memsetSpec sN)) :
    StrictAbiCallOk onExit (pl.atomAddr bZ2_hbMakeCodeLengthsAtom.id) ctx
      (hbMakeCodeLengthsSpec F maxCodeLen sN dq).toAbiSpec :=
  hbMakeCodeLengths_refines onExit pl ctx F maxCodeLen sN dq hα hα258 hsum (by decide)
    (by decide) hcode hven hmemset

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
