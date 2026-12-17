import BZ2_bzlibVersion.Safe

/-!
# `BZ2_bzlibVersion`: the theorems for callers

A caller's proof (`AGENTS.md`: `import <g>.Spec`) steps over its `.call "BZ2_bzlibVersion"`
node, which its `env` binds to `fn.callee (env X)`, with `callee_eq` (`Safe.lean`): the call has
no UB, returns `X.global "bzlib.c:.str.5"` (the address of the literal `BZ_VERSION`,
`bzlib_private.h:39`, as `ir.ll:5` names it) and leaves the memory unchanged.
`bzlibVersion_returns` says the same of `sem X`. Neither assumes anything: any `X`, any memory.

The function has no Oracle function, so L1 is its highest level. `trial/CONTRACT.md` section 8
lets a caller at L3 list it in `uses` at L1 (`trial/CONTRACT.md:111-113`), but
`tools/check_task.py:226-234` still asks for L2 (see the follow-ups in the results record). The
one caller in the library is `BZ2_bz__AssertH__fail` (`bzlib.c:53`), whose call site has this
function's types, `[]` to `[ptr]`.
-/
