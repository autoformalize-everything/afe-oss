module

public import ProofLib
public import ProofLib.ABI.V2
public import Bzip2ProofLib.Atoms.Bzlib

/-!
# The contracts of `BZ2_bz__AssertH__fail` (`bzlib.c:41-85`)

```c
void BZ2_bz__AssertH__fail ( int errcode )
{
   fprintf(stderr,
      "\n\nbzip2/libbzip2: internal error number %d.\n"
      "This is a bug in bzip2/libbzip2, %s.\n"
      ...
      errcode,
      BZ2_bzlibVersion()
   );

   if (errcode == 1007) {
   fprintf(stderr,
      "\n*** A special note about internal error number 1007 ***\n"
      ...
   );
   }

   exit(3);
}
```

`AssertH(cond, errcode)` (`bzlib_private.h:59-60`) calls it when one of the library's internal
checks fails. It does not return: it ends the process with `exit(3)` (`bzlib.c:84`). There is no
Oracle function for it (`trial/oracle-map.tsv`: the Oracle takes the AssertH conditions as
preconditions), so L1 is its highest level.

## The code

clang (`-O2 -fno-inline`) emits 23 instructions, the section `.text.unlikely.BZ2_bz__AssertH__fail`
of `objects/build/bzlib.o`, the code atom `bZ2_bz_AssertH_failAtom`:

```
0x00  stp  x29, x30, [sp, #-0x20]!
0x04  stp  x20, x19, [sp, #0x10]
0x08  adrp x20, stderr
0x0c  mov  w19, w0                                    errcode
0x10  ldr  x8, [x20, :lo12:stderr]                    the value of stderr
0x14  adrp x1, .rodata.str1.1                         the format string (str1_1_off0Atom)
0x18  add  x1, x1, :lo12:.rodata.str1.1
0x1c  adrp x3, .rodata.str1.1+0x607                   BZ_VERSION (str1_1_off607Atom)
0x20  add  x3, x3, :lo12:.rodata.str1.1+0x607
0x24  mov  w2, w19
0x28  mov  x0, x8
0x2c  mov  x29, sp
0x30  bl   fprintf
0x34  cmp  w19, #0x3ef                                errcode == 1007 ?
0x38  b.ne 0x54
0x3c  ldr  x3, [x20, :lo12:stderr]                    stderr, read again
0x40  adrp x0, .rodata.str1.1+0x19d                   the note (str1_1_off19dAtom)
0x44  add  x0, x0, :lo12:.rodata.str1.1+0x19d
0x48  mov  w1, #0x420                                 1056
0x4c  mov  w2, #0x1
0x50  bl   fwrite
0x54  mov  w0, #0x3
0x58  bl   exit
```

Two things differ from the C:

* There is no call to `BZ2_bzlibVersion`. clang replaced it by its constant result, the address
  of the string atom `str1_1_off607Atom` (`.rodata.str1.1 + 0x607`: `BZ_VERSION`,
  `bzlib_private.h:39`, and its NUL), the address `BZ2_bzlibVersion` returns
  (`fn/BZ2_bzlibVersion/Proof.lean`, `bzlibVersion_returns_version`).
* The second `fprintf` (`bzlib.c:57-81`), whose format has no conversion, is
  `fwrite(note, 1056, 1, stderr)`: the note's 1056 characters, without its NUL.

The three strings are the read-only data atoms `str1_1_off0Atom` (413 bytes: the format string
of `bzlib.c:44-51` and its NUL, whose only conversions are `%d` and `%s`), `str1_1_off19dAtom`
(1057 bytes: the note of `bzlib.c:58-80` and its NUL) and `str1_1_off607Atom` (19 bytes), cut
out of `.rodata.str1.1` by `rust-obj2lean` (`Bzip2ProofLib/Atoms/Bzlib.lean`). None of them has
a relocation.

## The contracts

The C library has no code here. `fprintf`, `fwrite` and `exit` are hypotheses of the proof, each
with a contract for the call this function makes: `fprintfSpec`, `fwriteSpec`, `exitSpec`. They
share an abstract resource `IO`, whatever state the C library's stdio needs (the `FILE` that
`stderr` points to, its buffer and lock, the process's standard error stream). The proof does
not look into `IO`: it only hands it from call to call. Each of the three may use up to `sN`
bytes of stack.

`assertHFailSpec` is the function's own contract. Its precondition has the L1 form of
`AGENTS.md`: the memory it reads (the variable `stderr`, read only) and the stdio state it hands
to the C library. Its postcondition is `False`, because it never returns: there is no memory to
give back, and `False` entails any postcondition that would give it back. With `AbiCallOk`'s
`Reaches`, a postcondition `False` means that every run ends with the process exiting, in an
outcome `onExit` accepts; `exitSpec` is where that outcome comes from.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_bz__AssertH__fail

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2 Bzip2ProofLib.Atoms.Bzlib

/-- The contract assumed of `fprintf` at `bzlib.c:43-54` (`int fprintf(FILE *stream, const char
*format, ...)`): called with `x0` the stream `stream` (the value of `stderr`), `x1` pointing to
the format string `fmt`, `w2` any `int` (`errcode`, for `%d`), and `x3` pointing to the string
`ver` (`BZ_VERSION`, for `%s`), with read access to both strings (`.discarded`: read only) and
the stdio state `IO`, it returns and gives `IO` back. The result (in `x0`) is not used.
`fprintf` is variadic: the call passes all eight argument registers (`fn8`); the others are
unconstrained. It may use `sN` bytes of stack. -/
@[expose] def fprintfSpec (IO : SepProp) (stream fmt ver : BitVec 64) (sN : Nat) : CallSpec :=
  .fn8 (stackNeed := sN)
    (pre := fun x0 x1 _ x3 _ _ _ _ =>
      ⌜x0 = stream ∧ x1 = fmt ∧ x3 = ver⌝ ∗
        ptsTo fmt .discarded str1_1_off0Atom.bytes ∗
        ptsTo ver .discarded str1_1_off607Atom.bytes ∗ IO)
    (post := fun _ _ _ _ _ _ _ _ _ => IO)

/-- The contract assumed of `fwrite` at `bzlib.c:57-81`, which clang made of the second `fprintf`
(`size_t fwrite(const void *ptr, size_t size, size_t nmemb, FILE *stream)`): called with `x0`
pointing to the note `note` (read only), `size = 1056`, `nmemb = 1` and `x3` the stream `stream`,
with the stdio state `IO`, it returns and gives `IO` back. The result is not used. It may use
`sN` bytes of stack. -/
@[expose] def fwriteSpec (IO : SepProp) (stream note : BitVec 64) (sN : Nat) : CallSpec :=
  .fn4 (stackNeed := sN)
    (pre := fun ptr size nmemb s =>
      ⌜ptr = note ∧ size = 1056#64 ∧ nmemb = 1#64 ∧ s = stream⌝ ∗
        ptsTo note .discarded str1_1_off19dAtom.bytes ∗ IO)
    (post := fun _ _ _ _ _ => IO)

/-- The contract assumed of `exit` at `bzlib.c:84` (`void exit(int status)`): called with status
`3` (in `w0`) and the stdio state `IO`, it does not return (`post` is `False`). As a
`FnSpecAt onExit` hypothesis that says: every run of `exit(3)` ends with the process exiting, in
an outcome `onExit` accepts. It may use `sN` bytes of stack. -/
@[expose] def exitSpec (IO : SepProp) (sN : Nat) : CallSpec :=
  .fn1_void (stackNeed := sN)
    (pre := fun status => ⌜status.setWidth 32 = 3#32⌝ ∗ IO)
    (post := fun _ => ⌜False⌝)

/-- **The L1 contract** of `void BZ2_bz__AssertH__fail(int errcode)` in AAPCS64: one argument
register (`errcode` in `w0`, any value), no result. Before the call: read access, under any
fraction `dq`, to the 8 bytes of the C library's variable `stderr` (at `pl.symAddr "stderr"`),
which hold `stream`, and the stdio state `IO` the three C library calls need. The stack it may
use is its own 32-byte frame and the `sN` bytes of the C library's calls. After the call:
nothing, because it never returns (`post` is `False`). It makes no claim about what it prints. -/
@[expose] def assertHFailSpec (pl : LinkPlacement) (IO : SepProp) (dq : Dfrac)
    (stream : BitVec 64) (sN : Nat) : CallSpec :=
  .fn1_void (stackNeed := 32 + sN)
    (pre := fun _ => ptsToU64 (pl.symAddr "stderr") dq stream ∗ IO)
    (post := fun _ => ⌜False⌝)

/-- The persistent facts about the link that the proof needs: the function's code atom is loaded
at its placement (`CodeAtomLoaded`), any range-extension veneers the linker put on its three
calls are loaded (`AtomVeneersLoaded`; it holds trivially when there are none), and its three
strings are loaded read only (`RODataAtomLoaded`: in `bzlib.o`, `.rodata.str1.1` has the flags
`AMS`, allocated, mergeable strings, and not writable). -/
@[expose] def assertHFailCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bZ2_bz_AssertH_failAtom pl ∗ AtomVeneersLoaded bZ2_bz_AssertH_failAtom pl ∗
    RODataAtomLoaded str1_1_off0Atom pl ∗ RODataAtomLoaded str1_1_off19dAtom pl ∗
    RODataAtomLoaded str1_1_off607Atom pl

instance instSepPersistentAssertHFailCtx (pl : LinkPlacement) :
    SepPersistent (assertHFailCtx pl) := by
  unfold assertHFailCtx
  infer_instance

end Bzip2ProofLib.Fn.BZ2_bz__AssertH__fail
