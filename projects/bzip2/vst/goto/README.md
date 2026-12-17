# `goto` in the VST track

Setup task `bzip2/toolchain/vst-goto` asked for a library here: label assertions and rules for
`Sgoto`, `Slabel` and the statements around them, concluding VST's own
`semax_body Vprog Gprog f spec`, so that the six functions with a reachable `goto` could be proved
without changing the checks or their callers. That conclusion is false for any function whose
`goto` is reached from a state its precondition allows, so no sound rule can produce it. This
directory therefore has no library. `refutation/` proves the claim in Rocq for the simplest case,
and the task was reported as broken (`spec_broken`) so that its definition can be changed.

## Why

- VST's triple (`semax_` in `VST/veric/semax.v:515`) quantifies over the running function:
  `ALL k: cont, ALL F: assert, ALL f:function` (line 523). A triple for a statement must hold
  inside any function `f` that `guard_environ` (line 196) accepts, and that looks only at `f`'s
  variables and return type. Nothing ties `f`'s body to the statement.
- Clight's `goto` looks for its label in the body of the running function:
  `find_label lbl f.(fn_body) (call_cont k)` (`step_goto`, `VST/veric/Clight_core.v:273`). In a
  function without that label, a `goto` has no step, so it is not safe.
- So a triple is false if its statement can reach a `goto` from a state that its precondition
  allows. So are `semax_body` (`VST/veric/semax_prog.v:209`), `believe_internal`
  (`semax.v:532`), `semax_func` (`semax_prog.v:228`) and `semax_prog` (`semax_prog.v:303`), which
  are all defined through the triple for `fn_body f`. Floyd's `semax_goto`, with precondition `FF`
  (`VST/floyd/SeparationLogicAsLogic.v:264`), is not a missing rule: it is the only one that this
  semantics allows.
- Floyd's `semax` and `semax_body` (exported by `VST/floyd/base.v:16`) belong to
  `Module MainTheorem: MAIN_THEOREM_STATEMENT` (`VST/floyd/SeparationLogicAsLogicSoundness.v:249`),
  which is sealed. Outside it they are abstract constants, and the only bridges to veric are
  `semax_prog_sound` and `semax_prog_rule`, both for whole programs. So a library outside VST
  cannot turn a Floyd triple for a goto-free piece into a veric triple either.
- The task also asks for a soundness proof against veric's definitions and `Clight_core`'s
  `step`, resting only on the axioms in `tools/check_task.py`'s `ALLOWED`. Those two requirements
  conflict. `Print Assumptions` of `Clight_core.step`, or of veric's `semax_prog.semax_body`,
  lists CompCert's parameters `Events.external_functions_sem` and `Events.inline_assembly_sem`,
  and `ALLOWED` has neither. Floyd's `semax_body` does not rest on them, so the function proofs
  pass the check.

## The proof (`refutation/`)

`forward_exit.c` is the task's fallback case, a forward jump to a label at the end:

    int forward_exit(int x) { int r; if (x < 0) { r = -1; goto out; } r = x; out: return r; }

`Final.v` proves

    Theorem forward_exit_not_semax_body : ~ semax_body Vprog Gprog f_forward_exit forward_exit_spec.

about Floyd's own `semax_body`. The spec (`Spec.v`) says that for `x` in the range of `int` the
result is `-1` if `x < 0`, and `x` otherwise, which the function does.

| File | What it proves |
|---|---|
| `Spec.v` | the spec, and `prog_correct`: Floyd's `semax_body` for `forward_exit` gives `semax_prog` (Floyd's own tactics, with a trivial `main`) |
| `Pre.v` | the precondition at `x = -1` holds of `emp` |
| `Run.v` | `running`: a `jsafeN` state in a world with VST's invariants. A step that leaves memory alone preserves it (`running_step`), and a stuck state contradicts it (`running_stuck`) |
| `Triple.v` | `semax'_runs`: a veric triple for a statement `c` makes `c` safe inside any function `f0` that `guard_environ` accepts, given the triple's own premises (`believe` for the callees, and a continuation that takes the exits of `c`). The body of `f0` plays no part |
| `Refute.v` | `veric_false`: if a `G` gives `forward_exit` that spec, veric's `semax_prog` for the program does not hold. The world comes from `semax_prog_rule` and the body's triple from `believe`. Running in `f0` (body `Sskip`) from `x = -1`, the body reaches `goto out` in five steps and is stuck there |
| `Final.v` | the theorem, through `MainTheorem.CSHL_Sound.semax_prog_sound` |

`refutation/refute.sh` (run it from `projects/bzip2/vst`; it takes about 40 s) does four things:

- it regenerates `forward_exit.v` with the clightgen and flags of `tools/clightgen.sh` and
  compares the result;
- it rejects `Admitted`, `admit`, `give_up`, `Axiom` and `Parameter`;
- it builds the files;
- it checks that the theorem rests on nothing beyond what `semax_prog_sound` rests on.

Both rest on the six axioms the check allows (AGENTS.md), plus `Eqdep.Eq_rect_eq.eq_rect_eq` and
CompCert's `Events.external_functions_sem` and `Events.inline_assembly_sem`. The last two are
CompCert's parameters for the semantics of external functions and inline assembly. VST's
soundness proof uses all three.

The proof is for this function, but the argument above is not specific to it. Only the five steps
to the `goto` and the spec are specific.

## What could work instead

1. **Verified `goto` elimination.** A Clight transformation `elim` turns a function's labelled
   regions into the cases of a dispatch loop on a new temporary. The label assertions become the
   loop invariant. It comes with a theorem, against `Clight_core`'s `step`, that a program is safe
   when the same program with `elim f` in place of `f` is safe. Then
   `semax_body Vprog Gprog (elim f_<f>) spec` is provable with ordinary Floyd: `forward`
   everywhere, plus a derived rule for the dispatch. Callers keep their `Gprog`. The task's
   conclusion, `tools/check_task.py`'s L1 (`semax_of` matches `f_<f>`) and the review prompt
   would have to accept `elim f_<f>` for these functions.
2. **Patch VST.** Make `semax_` fix the running function to the one whose body is being proved,
   for example through the labels in the type context. Reprove the soundness files that use
   `semax_`, and make `MainTheorem`'s ascription transparent so that a library can reach veric.
   This needs `images/bzip2-vst/*` in the task's paths. The track carries no VST patches so far
   (`trial/toolchains.md`).
3. **A judgement of its own for functions with `goto`**, with a theorem that whole programs proved
   with it, and with `semax_func` for the other functions, are safe. The conclusion is then not
   `semax_body`, and L1 and L3 would have to accept it.

Each of these needs a theorem about `step`, so the check of that theorem has to allow the two
`Events` parameters (see "Why").
