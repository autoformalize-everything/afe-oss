import BZ2_bz__AssertH__fail.UB
import BZ2_bz__AssertH__fail.Exit

/-!
# `BZ2_bz__AssertH__fail`: the theorem for callers

`AssertH(cond, errcode)` (`bzlib_private.h:59-60`) calls `BZ2_bz__AssertH__fail(errcode)` when
`cond` fails. Eight imported callers (`BZ2_hbMakeCodeLengths`, `fallbackQSort3`, `fallbackSort`,
`mainQSort3`, `mainSort`, `BZ2_blockSort`, `sendMTFValues` and `BZ2_decompress`; their
`Program.lean`) bind it in their `env` as `fn.callee (env X)`. `trial/targets.tsv` also lists
`BZ2_bzDecompress`, whose `AssertH ( 0, 6001 )` (`bzlib.c:855`) follows a `while (True)` loop
with no `break` (`bzlib.c:817`): clang drops it, and its `ir.ll` has no call.

`callee_ub`: such a call is UB, at any types, for every environment, argument and memory
(`assertH_fail_ub`, or `Fn.callee`'s own UB when the types differ from the function's,
`Bzip2LeanMLIR/CFG.lean:312-316`). So a caller's proof of no UB is a proof that none of its
`AssertH` conditions fails, which is what `AssertH` means (`AGENTS.md`). A caller never steps over
this call, and needs no other theorem of it.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail

open LeanMLIR Bzip2LeanMLIR.CFG

/-- A call of `BZ2_bz__AssertH__fail` through `Fn.callee`, as callers' `env` binds it: UB, at any
argument and result types, for every environment, argument list and memory. -/
theorem callee_ub (X : Env) (argTys retTys : List Ty) (vs : HVector TyDenote.toType argTys)
    (s : GlobalState) :
    (fn.callee (env X) argTys retTys vs : StateT GlobalState PoisonOr _) s = .poison := by
  unfold Fn.callee
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact assertH_fail_ub X vs s
  · rfl

end Bzip2LeanMLIR.Fn.BZ2_bz__AssertH__fail
