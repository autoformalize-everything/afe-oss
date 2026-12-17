module

public import ProofLib.ABI.V2

/-!
# Call contracts for `myfeof`

`myfeof` passes its `FILE*` to `fgetc` and, for a result other than EOF, to
`ungetc` (`bzlib.c:906-912`). The caller supplies an ownership predicate for
the stream and its associated state in the linked libc. The contracts return
that ownership with potentially updated contents.
-/

public section

namespace Bzip2ProofLib.Fn.myfeof

open AtomSep AtomSep.ABI.V2

/-- `fgetc` returns an `int` in the low 32 bits of `x0` and yields the updated stream resource.
The spec allows any result register, including the `-1` sentinel tested by `myfeof`. -/
@[expose] def fgetcSpec (fileOwn : BitVec 64 → SepProp) (stdioStack : Nat) : CallSpec :=
  .fn1 (stackNeed := stdioStack)
    (pre := fileOwn)
    (post := fun f _ => fileOwn f)

/-- `ungetc` receives a non-EOF `int` in the low 32 bits of `x0` and the pointer in `x1`.
It yields the updated stream resource even if pushback fails. -/
@[expose] def ungetcSpec (fileOwn : BitVec 64 → SepProp) (stdioStack : Nat) : CallSpec :=
  .fn2 (stackNeed := stdioStack)
    (pre := fun c f => ⌜c.truncate 32 ≠ -1#32⌝ ∗ fileOwn f)
    (post := fun _ f _ => fileOwn f)

/-- The wrapper yields the stream resource and uses a 32-byte frame above libc's stack budget. -/
@[expose] def myfeofSpec (fileOwn : BitVec 64 → SepProp) (stdioStack : Nat) : CallSpec :=
  .fn1 (stackNeed := 32 + stdioStack)
    (pre := fileOwn)
    (post := fun f _ => fileOwn f)

end Bzip2ProofLib.Fn.myfeof
