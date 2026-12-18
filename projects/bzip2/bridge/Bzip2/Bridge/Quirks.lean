/-!
# Quirks: undefined behaviour the bridge defines on purpose

The semantics (`Bzip2/Bridge/Semantics.lean`) is strict: it stops with `Stop.ub` wherever C11
leaves behaviour undefined, and in a few places where it is stricter than C. Sometimes the right
result is "yes, this is UB in C, but it is reasonable to have it defined in this specific case":
every compiler defines it the same way, and a proof that assumes so says something useful. A
**quirk** is a named, opt-in definition of one such UB.

* `structure Quirks` has one `Bool` field per quirk, `false` by default. `Quirks.strict` is the
  value with every field `false`, and the default of `Env.quirks`. With every quirk off the
  semantics is exactly the strict one.
* A quirk turns one specific UB into a result and nothing else: every other UB is still UB with
  it on.
* A theorem that does not name a quirk holds for every value of `E.quirks`. A theorem that
  relies on one has the hypothesis `E.quirks.<name> = true`, one for each quirk it needs, and no
  other assumption about the quirks. So no result leans on a quirk without saying so, and
  `bridge/tools/check_task.py` checks that a results record lists the quirks its theorems'
  statements mention (`bridge/README.md`, "Quirks").
* The UB itself stays recorded as UB (`trial/bugs.toml`); the quirk says what the result is if one
  accepts the definition. A `Stop.ub` that a quirk would define says so in its message.
* Only a setup task adds a quirk, by the user's decision. A function task proposes one in its
  record's `followups` (`bridge/AGENTS.md`).

Each field's doc string gives: the C clause whose UB it defines; exactly what it defines and how;
why that definition is reasonable; the libbz2 code that motivated it; and the `trial/bugs.toml`
entry for that UB.
-/

namespace Bzip2.Bridge

/-- The named definitions of undefined behaviour, each `false` (UB, as in C) unless a theorem
asks for it. -/
structure Quirks where
  /-- **`cmpDeadPtr`: `==` and `!=` on a pointer into an object whose lifetime ended.**

  *The UB.* C11 6.2.4p2: the value of a pointer becomes indeterminate when the object it points
  to reaches the end of its lifetime (`free`, the return of the function that declared it), so
  using that value, in an equality comparison (6.5.9) too, is undefined behaviour (Annex J.2 lists
  "the value of a pointer to an object whose lifetime has ended is used").

  *The definition.* With `E.quirks.cmpDeadPtr = true`, `ptrEq` and `ptrNe` accept a pointer into
  an object whose lifetime ended and compare addresses. The address of `.mem b o` is its object's
  address plus `o` (`Ptr.addr?`, `Env.addr`), as `ptrtoint` computes it, but without `ptrtoint`'s
  other checks. A dead pointer is unequal to null and to a function pointer. Equality of two
  usable pointers does not change (provenance and offset, as without the quirk); only a
  comparison with a dead pointer looks at addresses. Everything else stays UB on a dead pointer,
  whatever the quirks: a relational comparison, `ptrtoint`, a dereference, arithmetic, a call,
  `free`, an argument of an external function. A pointer without provenance and an invalid one
  (changed in place) stay UB in every use but copying, comparisons included.

  *Why this is reasonable.* GCC and Clang compile `p == q` to a comparison of the two addresses,
  whatever the lifetime of the objects. The experiment recorded in `bugs.toml` (gcc 12.2 and
  clang 14, at `-O0` and `-O2`) shows it on the library's own check: after `free(a)` the four
  owner checks return `BZ_PARAM_ERROR` on a copy at another address, and where clang puts the
  copy at the address of the original the check passes. WG14 has proposals to drop the rule
  ("pointer zap": N2369, *Pointer lifetime-end zap*): a pointer to a dead object could still be
  copied and compared, and only dereferencing it would stay undefined. The standard would then
  not say what the comparison returns, and the definition takes what the compilers do: the
  addresses are compared. A dead object's address may equal a live object's, because an
  allocator reuses freed memory, and the layout allows that (`Env.addr`, `Placement`): then the
  comparison is true although the two pointers have different provenance, and a proof shows what
  the program does when that happens.

  *The code that needs it.* The ownership check `if (s->strm != strm)` of `BZ2_bzCompressEnd`
  (`upstream/bzlib.c:474`; the same check is at `:414`, `:815` and `:868`, in `BZ2_bzCompress`,
  `BZ2_bzDecompress` and `BZ2_bzDecompressEnd`) compares the stream it is given with the one the
  state was made for. Called on a copy of a `bz_stream` whose original was freed, that is a
  comparison with a dead pointer.

  *The bug entry.* `trial/bugs.toml`, `bzip2-owner-check-dangling-pointer`. -/
  cmpDeadPtr : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Quirks

/-- Every quirk off: the strict semantics, the default of `Env.quirks`. -/
def strict : Quirks := {}

@[simp] theorem strict_cmpDeadPtr : strict.cmpDeadPtr = false := rfl

end Quirks

end Bzip2.Bridge
