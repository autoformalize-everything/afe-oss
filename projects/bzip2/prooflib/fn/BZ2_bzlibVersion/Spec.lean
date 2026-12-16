module

public import ProofLib
public import ProofLib.ABI.V2
public import Bzip2ProofLib.Atoms.Bzlib

/-!
# The contracts of `BZ2_bzlibVersion` (`bzlib.c:1369-1372`)

```c
const char * BZ_API(BZ2_bzlibVersion)(void)
{
   return BZ_VERSION;
}
```

with `#define BZ_VERSION "1.0.8, 13-Jul-2019"` (`bzlib_private.h:39`). clang (`-O2`) emits three
instructions: `adrp x0` and `add x0` of the string's address, `.rodata.str1.1 + 0x607`, which
`rust-obj2lean` cuts out as the data atom `str1_1_off607Atom` (`Bzip2ProofLib/Atoms/Bzlib.lean`),
then `ret`. The function reads no memory and writes none: the string's bytes are not touched.

There is no Oracle function for it (`trial/oracle-map.tsv`: "returns the BZ_VERSION string; not
modelled"), so L1 is its highest level. Two contracts, both ProofLib V2 `CallSpec`s of a
`() → u64` function (`CallSpec.fn0`):

* `bzlibVersionSafeSpec`, the L1 form (`AGENTS.md`): no arguments, no memory, and no claim about
  the result. `Proof.bzlibVersion_safe` proves it with the code atom as the only context.
* `bzlibVersionSpec pl`, the result: `x0` is the address of the string atom, and the 19 bytes
  there are `versionBytes`, the C string `BZ_VERSION` with its NUL, read only (`.discarded`).
  `Proof.bzlibVersion_returns_version` proves it in the context `bzlibVersionCtx pl`, which adds
  that the string atom is loaded.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_bzlibVersion

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2 Bzip2ProofLib.Atoms.Bzlib

/-- `BZ_VERSION` (`bzlib_private.h:39`) as the bytes of a C string: its 18 characters, one byte
each (they are ASCII), and the terminating NUL. -/
@[expose] def versionBytes : List (BitVec 8) :=
  ("1.0.8, 13-Jul-2019".toList.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

/-- The string atom the code's `adrp`/`add` pair points at holds exactly `BZ_VERSION` and its NUL.
(It has no relocations, so these are its bytes at every placement: `roDataAtomLoaded_noRelocs`.) -/
theorem str1_1_off607Atom_bytes : str1_1_off607Atom.bytes = versionBytes := by
  decide

/-- The L1 contract of `const char *BZ2_bzlibVersion(void)` in AAPCS64: no argument registers,
the result in `x0`, no stack (`stackNeed = 0`: the code has no frame), and no memory before or
after the call. It says nothing about the value returned. Everything else (no fault, return to
`x30`, callee-saved registers and `sp` preserved, all other memory unchanged) is part of
`AbiCallOk`. -/
@[expose] def bzlibVersionSafeSpec : CallSpec :=
  .fn0 (pre := emp) (post := fun _ => emp)

/-- The persistent facts `bzlibVersionSpec` is proved under: the function's code atom is loaded
at its placement (`CodeAtomLoaded`, as for every function), and so is the string atom it returns
the address of, read only (`RODataAtomLoaded`: in `bzlib.o`, `.rodata.str1.1` has the flags `AMS`,
allocated, mergeable strings, and not writable). -/
@[expose] def bzlibVersionCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bZ2_bzlibVersionAtom pl ∗ RODataAtomLoaded str1_1_off607Atom pl

instance instSepPersistentBzlibVersionCtx (pl : LinkPlacement) :
    SepPersistent (bzlibVersionCtx pl) := by
  unfold bzlibVersionCtx
  infer_instance

/-- The contract with the result: `x0` (`ret`) is the address of the string atom, and the memory
there holds `versionBytes` (the C string `BZ_VERSION`), under the read-only fraction `.discarded`
(a caller may keep it and read it at will; nobody may write it). As in `bzlibVersionSafeSpec`, the
function needs no memory before the call. -/
@[expose] def bzlibVersionSpec (pl : LinkPlacement) : CallSpec :=
  .fn0 (pre := emp)
    (post := fun ret => ⌜ret = pl.atomAddr str1_1_off607Atom.id⌝ ∗
      ptsTo ret .discarded versionBytes)

end Bzip2ProofLib.Fn.BZ2_bzlibVersion
