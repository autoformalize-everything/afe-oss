module

public import Bzip2ProofLib.StrictABI
public import fn.BZ2_bz__AssertH__fail.Spec
public import Bzip2ProofLib.Atoms.Bzlib
public import ProofLib
public import ProofLib.ABI.V2

/-!
# `BZ2_bz__AssertH__fail` (`bzlib.c:41-85`) over its AArch64 machine code

`bz__AssertH__fail_safe` is the L1 statement: a `StrictAbiCallOk` contract for the code atom
`bZ2_bz_AssertH_failAtom` (the 92 bytes of `.text.unlikely.BZ2_bz__AssertH__fail`, listed in
`Spec.lean`), placed anywhere, with `Spec.assertHFailSpec` as pre- and postcondition. The C
library's `fprintf`, `fwrite` and `exit` are hypotheses, with the contracts of `Spec.lean`.

## How it is proved

Not through `Decomp.lean`. `arm64-decompile` lifts this function's blocks 1 (the `fwrite` path,
`0x3c`-`0x50`) and 2 (`0x54`-`0x58`, `exit(3)`) as empty `isUnreachable` blocks, whatever
`decompile.toml` says. In the engine's `tools/arm64-decompile/src/fn_lift/mach_cfg.rs`
(`vendor/code-verification/arm64-semantics/`), `scan_raw_blocks` makes a `bl` a cold terminator
when its target is noreturn (`exit` is, `fn_lift/mod.rs:313`) or when it is the atom's last
instruction (`mach_cfg.rs:274`; `bl exit` at `0x58` is both); a block other than the entry that
ends in one is cold (`mach_cfg.rs:313-318`), and so is one that can only reach cold blocks
(`mach_cfg.rs:404`: the `fwrite` block); cold blocks are emitted empty (`mach_cfg.rs:1606-1614`).
A V2 proof over those blocks would meet `wpTerm .unreachable = ⌜False⌝`
(`ProofLib/VDec/V2/WPGeneric.lean:522-523`) on every run, right after `fprintf` returns, and
`liftFn_abiCallOk_decompiled_deadBlocks` (`ProofLib/VDec/V2/Sound.lean:1919`) needs it proved.

The proof is instead the engine's relocation-native symbolic execution over the atom's bytes
(`ProofLib/SymExec`, the `sym_*` tactics on `Reaches`), the way `VerifiedLibraries/Musl/Proofs/
Exit.lean` proves musl's `exit`, also a function that ends in a call that does not return.
`sym_steps` runs the straight-line code (it reads the relocated `adrp`/`ldr` and `adrp`/`add`
pairs out of `CodeAtomLoaded`), `sym_call` takes each `bl` with the callee's contract at the
address the `bl` reaches (`callTarget_fnSpecAt`: the callee, or the linker's veneer to it), and
`sym_branch` splits on `errcode == 1007`. On both paths the last call is `exit(3)`, whose
postcondition `False` ends the proof.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_bz__AssertH__fail

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 Bzip2ProofLib.Atoms.Bzlib

/-- Two consequences of a persistent context, side by side. -/
theorem pers_sepConj_intro {ctx A B : SepProp} [SepPersistent ctx]
    (ha : ctx ⊢ A) (hb : ctx ⊢ B) : ctx ⊢ (A ∗ B) :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono ha hb)

/-- The code atom, out of the context. -/
theorem ctx_code (pl : LinkPlacement) :
    assertHFailCtx pl ⊢ CodeAtomLoaded bZ2_bz_AssertH_failAtom pl :=
  sepConj_elim_left _ _

/-- The veneers, out of the context. -/
theorem ctx_veneers (pl : LinkPlacement) :
    assertHFailCtx pl ⊢ AtomVeneersLoaded bZ2_bz_AssertH_failAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

/-- The three strings, out of the context: each string atom has no relocations, so its memory
holds its bytes (`roDataAtomLoaded_noRelocs`), read only. They are stated with the atom ids
(`str1_1_off0AtomId`, ...), the form in which `sym_steps` gives the addresses that the code's
`adrp`/`add` pairs compute. -/
theorem ctx_strings (pl : LinkPlacement) :
    assertHFailCtx pl ⊢
      (ptsTo (pl.atomAddr str1_1_off0AtomId) .discarded str1_1_off0Atom.bytes ∗
        ptsTo (pl.atomAddr str1_1_off607AtomId) .discarded str1_1_off607Atom.bytes ∗
        ptsTo (pl.atomAddr str1_1_off19dAtomId) .discarded str1_1_off19dAtom.bytes) := by
  have hfmt : assertHFailCtx pl ⊢ RODataAtomLoaded str1_1_off0Atom pl :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hnote : assertHFailCtx pl ⊢ RODataAtomLoaded str1_1_off19dAtom pl :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hver : assertHFailCtx pl ⊢ RODataAtomLoaded str1_1_off607Atom pl :=
    Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  exact pers_sepConj_intro (hfmt.trans (roDataAtomLoaded_noRelocs (hlen := by decide +kernel)))
    (pers_sepConj_intro (hver.trans roDataAtomLoaded_noRelocs)
      (hnote.trans (roDataAtomLoaded_noRelocs (hlen := by decide +kernel))))

/-- A callee's contract at the address the `bl` at `off` reaches (`pl.callTarget`): the callee
itself, or a range-extension veneer to it that the linker added, which `AtomVeneersLoaded`
says is loaded (`atomVeneersLoaded_callTargetAddend`). -/
theorem callTarget_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {off : Nat} {name : String} {spec : CallSpec}
    (hmem : ({ offset := off, kind := .call26, target := .sym name false, addend := 0 } :
      RelocSite) ∈ bZ2_bz_AssertH_failAtom.relocs)
    (hven : ctx ⊢ AtomVeneersLoaded bZ2_bz_AssertH_failAtom pl)
    (hspec : ctx ⊢ FnSpecAt onExit (pl.symAddr name) spec) :
    ctx ⊢ FnSpecAt onExit
      (pl.callTarget bZ2_bz_AssertH_failAtom.id off (.sym name false)) spec := by
  have h := atomVeneersLoaded_callTargetAddend (onExit := onExit) (pl := pl) (spec := spec) hmem
    (Or.inl rfl)
  simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.callTargetAddend_zero] at h
  exact Entails.trans (pers_sepConj_intro hven hspec) h

/-- The machine contract for libc callees satisfying the current execution anchors. -/
theorem bz__AssertH__fail_safe_withOom (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (IO : SepProp) (dq : Dfrac) (stream : BitVec 64)
    (sN : Nat)
    (hctx : ctx ⊢ assertHFailCtx pl)
    (hfprintf : ctx ⊢ FnSpecAt onExit (pl.symAddr "fprintf")
      (fprintfSpec IO stream (pl.atomAddr str1_1_off0AtomId) (pl.atomAddr str1_1_off607AtomId)
        sN))
    (hfwrite : ctx ⊢ FnSpecAt onExit (pl.symAddr "fwrite")
      (fwriteSpec IO stream (pl.atomAddr str1_1_off19dAtomId) sN))
    (hexit : ctx ⊢ FnSpecAt onExit (pl.symAddr "exit") (exitSpec IO sN)) :
    AbiCallOk onExit (pl.atomAddr bZ2_bz_AssertH_failAtom.id) ctx
      (assertHFailSpec pl IO dq stream sN).toAbiSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded bZ2_bz_AssertH_failAtom pl := hctx.trans (ctx_code pl)
  have hven : ctx ⊢ AtomVeneersLoaded bZ2_bz_AssertH_failAtom pl := hctx.trans (ctx_veneers pl)
  -- The three contracts at the addresses the three `bl`s reach, as `AbiCallOk` over registers
  -- (`abiCallOk_of_fnSpecAt`; the `CallSpec`s unfold to these by definition).
  have hp : AbiCallOk onExit (pl.callTarget bZ2_bz_AssertH_failAtom.id 0x30 (.sym "fprintf" false))
      ctx
      { stackNeed := sN
        pre := fun rb => ⌜rb.x0 = stream ∧ rb.x1 = pl.atomAddr str1_1_off0AtomId ∧
            rb.x3 = pl.atomAddr str1_1_off607AtomId⌝ ∗
          ptsTo (pl.atomAddr str1_1_off0AtomId) .discarded str1_1_off0Atom.bytes ∗
          ptsTo (pl.atomAddr str1_1_off607AtomId) .discarded str1_1_off607Atom.bytes ∗ IO
        post := fun _ _ => IO } :=
    abiCallOk_of_fnSpecAt (callTarget_fnSpecAt (by decide) hven hfprintf)
  have hw : AbiCallOk onExit (pl.callTarget bZ2_bz_AssertH_failAtom.id 0x50 (.sym "fwrite" false))
      ctx
      { stackNeed := sN
        pre := fun rb => ⌜rb.x0 = pl.atomAddr str1_1_off19dAtomId ∧ rb.x1 = 1056#64 ∧
            rb.x2 = 1#64 ∧ rb.x3 = stream⌝ ∗
          ptsTo (pl.atomAddr str1_1_off19dAtomId) .discarded str1_1_off19dAtom.bytes ∗ IO
        post := fun _ _ => IO } :=
    abiCallOk_of_fnSpecAt (callTarget_fnSpecAt (by decide) hven hfwrite)
  have he : AbiCallOk onExit (pl.callTarget bZ2_bz_AssertH_failAtom.id 0x58 (.sym "exit" false))
      ctx
      { stackNeed := sN
        pre := fun rb => ⌜rb.x0.setWidth 32 = 3#32⌝ ∗ IO
        post := fun _ _ => ⌜False⌝ } :=
    abiCallOk_of_fnSpecAt (callTarget_fnSpecAt (by decide) hven hexit)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [assertHFailSpec, CallSpec.toAbiSpec, CallSpec.fn1_void, CallSig.c]
  -- The strings, read only, next to the precondition (they are persistent).
  refine Reaches.mono_pre (extract_pers (Entails.trans (sepConj_elim_left _ _)
    (hctx.trans (ctx_strings pl)))) ?_
  -- `sym_call` counts the persistent strings as part of the context.
  have hcode' : (ctx ∗
      ptsTo (pl.atomAddr str1_1_off0AtomId) .discarded str1_1_off0Atom.bytes ∗
      ptsTo (pl.atomAddr str1_1_off607AtomId) .discarded str1_1_off607Atom.bytes ∗
      ptsTo (pl.atomAddr str1_1_off19dAtomId) .discarded str1_1_off19dAtom.bytes) ⊢
      CodeAtomLoaded bZ2_bz_AssertH_failAtom pl :=
    (sepConj_elim_left _ _).trans hcode
  sym_stack_alloc 32
  sym_steps
  sym_call hp
  sym_steps
  sym_branch hbr
  · -- `errcode != 1007`: `b.ne` to 0x54, `exit(3)`.
    sym_steps
    sym_call he
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
    exact Reaches.pure_left False.elim
  · -- `errcode == 1007`: the note (`fwrite`), then `exit(3)`.
    sym_steps
    sym_call hw
    sym_steps
    sym_call he
    refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_cancel) ?_
    exact Reaches.pure_left False.elim

/-- **L1.** `BZ2_bz__AssertH__fail` as compiled by clang -O2 for AArch64, with its code atom
placed anywhere (`pl`) and called by the AAPCS64 rules, meets `assertHFailSpec`: from any call
(any `errcode`, `sp` 16-byte aligned, `32 + sN` bytes of stack), it does not fault, and every run
ends, after finitely many steps, with the process exiting in an outcome `onExit` accepts (in the
code, by the call `exit(3)`); it never returns to `x30` (the postcondition is `False`).

Hypotheses: the context `ctx` (persistent) holds the code atom, its veneers and its three
strings (`assertHFailCtx`); and the C library's `fprintf`, `fwrite` and `exit`, at the
addresses the link gives their symbols, meet the contracts of `Spec.lean` for the calls this
function makes, with the stdio state `IO` and `sN` bytes of stack. -/
theorem bz__AssertH__fail_safe (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (IO : SepProp) (dq : Dfrac) (stream : BitVec 64)
    (sN : Nat)
    (hctx : ctx ⊢ assertHFailCtx pl)
    (hfprintf : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "fprintf")
      (fprintfSpec IO stream (pl.atomAddr str1_1_off0AtomId) (pl.atomAddr str1_1_off607AtomId)
        sN))
    (hfwrite : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "fwrite")
      (fwriteSpec IO stream (pl.atomAddr str1_1_off19dAtomId) sN))
    (hexit : ctx ⊢ StrictFnSpecAt onExit (pl.symAddr "exit") (exitSpec IO sN)) :
    StrictAbiCallOk onExit (pl.atomAddr bZ2_bz_AssertH_failAtom.id) ctx
      (assertHFailSpec pl IO dq stream sN).toAbiSpec :=
  strict_abi_call_ok_of_context
    (bz__AssertH__fail_safe_withOom onExit pl (strictMode ∗ ctx) IO dq stream sN
      ((sepConj_elim_right strictMode ctx).trans hctx)
      (fn_spec_at_of_strict_context hfprintf)
      (fn_spec_at_of_strict_context hfwrite)
      (fn_spec_at_of_strict_context hexit))

end Bzip2ProofLib.Fn.BZ2_bz__AssertH__fail
