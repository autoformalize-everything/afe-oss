import BZ2_bzlibVersion.Program

/-!
# `BZ2_bzlibVersion` has no UB and returns (L1)

The C (`bzlib.c:1369-1372`) is `return BZ_VERSION;`, with `BZ_VERSION` the string literal
`"1.0.8, 13-Jul-2019"` (`bzlib_private.h:39`). Its IR (`ir.ll:7-10`) is one block, `bb`, that is
`ret ptr @.str.5`, where `@.str.5` is that literal as a 19-byte constant (`ir.ll:5`).

The imported program `fn` (`Program.lean`) has two slots: slot 0, the return value, and slot 1,
the address of the global `bzlib.c:.str.5`, which `Fn.init` takes from the environment
(`Env.global`). Node 0 (the block `bb`) copies slot 1 to slot 0 and goes to node 1, the `ret`
node, which returns slot 0.

* `bzlibVersion_returns`: for every environment `X` and every memory `s`, `sem X` (that is
  `fn.run (env X)`, with `env X = X`: the function calls nothing) returns the address
  `X.global "bzlib.c:.str.5"` with no UB, and the memory afterwards is `s` (allocator and every
  block). `Fn.run` is UB on a run that never returns, so this shows that the function returns;
  `runFuel_two` gives the fuel: two steps.
* `bzlibVersion_safe`: the L1 statement of `AGENTS.md`, from it.
* `callee_eq`: the same for a call through `Fn.callee` with the function's own types, no
  arguments and a pointer result, which is how `BZ2_bz__AssertH__fail` (`bzlib.c:53`) calls it.

Not said: what the bytes at the returned address are. The track's form gives a global only its
address (`Env.global`, `Bzip2LeanMLIR/CFG.lean:80`, which `Fn.init0` puts in the global's slot,
`CFG.lean:131-134`); the literal's bytes are in `ir.ll:5`, not in `Program.lean`, and the memory
`s` is arbitrary. So a theorem about `fn` could assume, but not prove, that the result points at
`BZ_VERSION`; none here does.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_bzlibVersion

open LeanMLIR Bzip2LeanMLIR.CFG

theorem nodes0 : fn.nodes[0]? = some (.code [1] [0] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some .ret := rfl

/-- On entry, slot 1 holds the address that the environment gives the global `bzlib.c:.str.5`
(the function has no parameters: `args` is `.nil`). -/
theorem init_str5 (env : Env) (args : HVector TyDenote.toType fn.argTys) :
    fn.init env args 1 = (env.global "bzlib.c:.str.5" : SLLVM.Ptr) := by
  cases args
  rfl

/-- Node 0, the block `bb` (`ir.ll:8-9`, `ret ptr @.str.5`): the global's address (slot 1) goes
to the return slot 0, and the run goes on to node 1. No UB, and the memory is unchanged. -/
theorem step0 (env : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update st 0 (st 1)), s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_cons, pick_nil]
  simp only [node0, op]; sllvm_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil]
  rfl

/-- Node 1, `ret`: the function returns slot 0, and the memory is unchanged. -/
theorem step1 (env : Env) (st : State fn.tys) (s : GlobalState) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s =
      .value (.inr ((st 0 : SLLVM.Ptr) ::ₕ .nil), s) := by
  rw [Fn.step_ret env fn nodes1]
  rfl

/-- From the entry, two steps (nodes 0 and 1) return the global's address, with no UB and the
memory unchanged. -/
theorem runFuel_two (env : Env) (args : HVector TyDenote.toType fn.argTys) (s : GlobalState) :
    (fn.runFuel env 2 0 (fn.init env args) : StateT GlobalState PoisonOr _) s =
      .value (some ((env.global "bzlib.c:.str.5" : SLLVM.Ptr) ::ₕ .nil), s) := by
  rw [Fn.runFuel_succ, EffectM.bind_eq, step0]
  simp only [PoisonOr.value_bind]
  rw [Fn.runFuel_succ, EffectM.bind_eq, step1]
  simp only [PoisonOr.value_bind, EffectM.pure_eq]
  rw [← init_str5 env args]
  rfl

/-- **`BZ2_bzlibVersion` returns the address of the global `bzlib.c:.str.5`, with no UB.**

For every environment `X`, the (only, empty) argument list and every memory `s`, the imported
program run by the track's semantics, `sem X = fn.run (env X)`, returns `X.global
"bzlib.c:.str.5"` (`@.str.5`, the literal `BZ_VERSION`, `ir.ll:5`) and leaves the memory `s` as it
was. `Fn.run` is UB on a run that never returns, so the function returns. -/
theorem bzlibVersion_returns (X : Env) (args : HVector TyDenote.toType fn.argTys)
    (s : GlobalState) :
    (sem X args : StateT GlobalState PoisonOr _) s =
      .value ((X.global "bzlib.c:.str.5" : SLLVM.Ptr) ::ₕ .nil, s) :=
  Fn.run_of_runFuel _ _ _ _ _ 2 _ (runFuel_two (env X) args s)

/-- **L1** (`AGENTS.md`'s statement): `BZ2_bzlibVersion` has no UB and returns, for every
environment, argument list and memory. -/
theorem bzlibVersion_safe (X : Env) (args : HVector TyDenote.toType fn.argTys)
    (s : GlobalState) :
    ∃ r s', (sem X args : StateT GlobalState PoisonOr _) s = .value (r, s') :=
  ⟨_, _, bzlibVersion_returns X args s⟩

/-- A call of `BZ2_bzlibVersion` through `Fn.callee`, which is how a caller's `env` binds it
(`Fn.callee`, `Bzip2LeanMLIR/CFG.lean:312`), with no arguments and a pointer result: the
function's own types, so not the `throwUB` branch. `BZ2_bz__AssertH__fail` calls it so
(`.call "BZ2_bzlibVersion" [] [2] 2`, slot 2 a pointer). -/
theorem callee_eq (X : Env) (vs : HVector TyDenote.toType []) (s : GlobalState) :
    (fn.callee (env X) [] [SLLVM.Ty.ptr] vs : StateT GlobalState PoisonOr _) s =
      .value ((X.global "bzlib.c:.str.5" : SLLVM.Ptr) ::ₕ .nil, s) := by
  rw [Fn.callee, dite_eq_left ⟨rfl, rfl⟩]
  exact bzlibVersion_returns X vs s

end Bzip2LeanMLIR.Fn.BZ2_bzlibVersion
