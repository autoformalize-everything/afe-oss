module

public import fn.BZ2_bzlibVersion.Spec
public import Bzip2ProofLib.Atoms.Bzlib
public import ProofLib.VDec.V2
public import ProofLib.ABI.V2
public import fn.BZ2_bzlibVersion.Decomp
import ProofLib.IPM

/-!
# `BZ2_bzlibVersion` (`bzlib.c:1369-1372`) over its AArch64 machine code

The 12 bytes clang emits for the function (`objects/build/bzlib.o`, `.text.BZ2_bzlibVersion`):

```
0x0  adrp x0, .rodata.str1.1+0x607          R_AARCH64_ADR_PREL_PG_HI21
0x4  add  x0, x0, :lo12:.rodata.str1.1+0x607 R_AARCH64_ADD_ABS_LO12_NC
0x8  ret
```

`Decomp.lean` lifts them to one LowIR block, kernel-checked against the bytes
(`bzlibVersion_decompiled`): the `adrp`/`add` pair is `.pure (.symAddr 0 0)`, the address of the
string atom `str1_1_off607Atom` (symbol 0 of `bzlibVersionMachCFG`), and the block ends in
`.ret [0]`, returning it in `x0`. There is no frame, no load or store, and no call.

The two relocations are a data reference (`adrpHi21`, `addLo12`), not a `call26`/`jump26`, so the
bridge from the block proof to `AbiCallOk` is `liftFn_abiCallOk_decompiled_noCallRelocs`
(`ProofLib/VDec/V2/Sound.lean`): no veneers to assume.

* `bzlibVersion_safe`: the L1 statement, `Spec.bzlibVersionSafeSpec` (no memory, no claim about
  the result), in the context of the code atom alone.
* `bzlibVersion_returns_version`: the result, `Spec.bzlibVersionSpec pl`: `x0` is the address of
  the string atom, which holds `BZ_VERSION` and its NUL (`Spec.versionBytes`), read only. The
  context `Spec.bzlibVersionCtx pl` adds that the string atom is loaded (`RODataAtomLoaded`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_bzlibVersion

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.BZ2_bzlibVersion

/-- **L1.** `BZ2_bzlibVersion` as compiled by clang -O2 for AArch64, with its code atom placed
anywhere (`pl`) and called by the AAPCS64 rules, meets `bzlibVersionSafeSpec`: it does not fault,
returns to `x30` (total correctness, for every `onExit`), preserves the callee-saved registers and
`sp`, and leaves all memory as it was. It needs no memory and no stack. -/
theorem bzlibVersion_safe (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr bZ2_bzlibVersionAtom.id)
      (CodeAtomLoaded bZ2_bzlibVersionAtom pl) bzlibVersionSafeSpec.toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_noCallRelocs bZ2_bzlibVersionAtom bzlibVersionMachCFG
    bzlibVersionHints bzlibVersionIR bzlibVersionSafeSpec Entails.rfl bzlibVersion_decompiled ?_
    (hchkSpec := by dsimp only [bzlibVersionSafeSpec, CallSpec.fn0]; decide)
  unfold bzlibVersionSafeSpec
  v2_start as #hctx
  wp_steps
  wp_ret

/-- The code atom, out of the context of `bzlibVersion_returns_version`. -/
theorem ctx_code (pl : LinkPlacement) :
    bzlibVersionCtx pl ⊢ CodeAtomLoaded bZ2_bzlibVersionAtom pl :=
  sepConj_elim_left _ _

/-- The string, out of the context of `bzlibVersion_returns_version`: the loaded string atom has
no relocations, so its memory holds its bytes (`roDataAtomLoaded_noRelocs`), which are
`versionBytes` (`str1_1_off607Atom_bytes`). -/
theorem ctx_version (pl : LinkPlacement) :
    bzlibVersionCtx pl ⊢ ptsTo (pl.atomAddr str1_1_off607Atom.id) .discarded versionBytes := by
  rw [← str1_1_off607Atom_bytes]
  exact Entails.trans (sepConj_elim_right _ _)
    (roDataAtomLoaded_noRelocs (atom := str1_1_off607Atom) (pl := pl))

/-- **What it returns.** The same call as `bzlibVersion_safe`, when the string atom is loaded as
well (`bzlibVersionCtx pl`), meets `bzlibVersionSpec pl`: on return `x0` is the address of the
string atom, and the 19 bytes there are `BZ_VERSION` (`"1.0.8, 13-Jul-2019"`) and its NUL, which
the caller may read (`.discarded`: read only, kept as long as it likes). -/
theorem bzlibVersion_returns_version (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr bZ2_bzlibVersionAtom.id)
      (bzlibVersionCtx pl) (bzlibVersionSpec pl).toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_noCallRelocs bZ2_bzlibVersionAtom bzlibVersionMachCFG
    bzlibVersionHints bzlibVersionIR (bzlibVersionSpec pl) (ctx_code pl) bzlibVersion_decompiled ?_
    (hchkSpec := by dsimp only [bzlibVersionSpec, CallSpec.fn0]; decide)
  unfold bzlibVersionSpec
  v2_start as #hctx
  -- The string's bytes, persistent; stated with `str1_1_off607AtomId`, the form in which the
  -- lifted `adrp`/`add` gives the address, so that `wp_ret`'s framing finds it.
  iDestruct (show bzlibVersionCtx pl ⊢
      ptsTo (pl.atomAddr str1_1_off607AtomId) .discarded versionBytes from ctx_version pl)
    with [#hctx] as #hstr
  wp_steps
  -- `x0 = symAddrOfSigs pl [(.atom str1_1_off607AtomId 0, 0, 0)] 0`, the atom's address `+ 0`.
  simp only [bzlibVersionMachCFG, List.getElem?_cons_zero, BitVec.add_zero]
  wp_ret

end Bzip2ProofLib.Fn.BZ2_bzlibVersion
