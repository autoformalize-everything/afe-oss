# VST track of the bzip2 trial: notes for agents

You take one function of libbz2 (`trial/targets.tsv`) as far up the levels as you can with VST
(Verifiable C, the Floyd proof automation) on CompCert's Clight, in Rocq. Read
`trial/README.md` (the trial) and `trial/CONTRACT.md` (what a task must deliver) first.
`README.md` here is round 0: the proof of `BZ2_hbAssignCodes`, what it shows and what it trusts.

Paths below are relative to `projects/bzip2/vst/`; `<f>` is the function's name exactly as in
`targets.tsv`, `<src>` its source file without `.c` (`huffman`, `compress`, `blocksort`,
`decompress`, `bzlib`).

## Toolchain

Image `afe-bzip2-vst:dev` (`images/bzip2-vst/Dockerfile`). Your commands already run in it.

| | |
|---|---|
| Rocq | 9.1.1 (`coqc`, `coqtop`; Stdlib 9.0.0) |
| VST | 2.17 (classic, not the Iris-based 3.x); import `VST.floyd.proofauto` |
| CompCert | 3.18 (`clightgen`, `ccomp`; it prints 3.17) |
| std++ | 1.12.0 (the Oracle copies use it) |
| Target | x86_64 Linux: `int` 32 bits, pointers and `long` 64 |

No network. You may not change the toolchain, the image, `clight/`, `tools/`, the scripts, or
another function's directory. If the toolchain cannot express or prove what the function
needs, **stop and record a blocker** (below); do not work around it (no hand-edited Clight, no
changed C, no axioms, no weaker statement presented as the level).

## Layout

| Path | What | Who writes it |
|---|---|---|
| `../upstream/*.c`, `*.h` | the C, pinned by `tools/upstream.sha256` | nobody |
| `clight/<src>.v` | `Bzip2VST.Clight.<src>`: what `clightgen` makes of `../upstream/<src>.c` (`tools/clightgen.sh`), committed; `f_<f>` is the function, `_<name>` the identifiers, `prog` the program | setup (regenerated, never edited) |
| `clight/<src>_env.v` | `Bzip2VST.Clight.<src>_env`: re-exports the Clight and defines `CompSpecs` (instance) and `Vprog` | setup |
| `../rocqspec/theories/<Module>.v` | `Bzip2Spec.<Module>`: the Rocq copy of a Lean Oracle function, shared with the RefinedC track and checked by the differential fuzzer | the rocqspec work, not you |
| `fn/<f>/` | `Bzip2VST.Fn.<f>`: everything of your function: `L0.v` (from setup), `Spec.v`, `Verif.v`, helpers | **your task** |
| `results/<f>.toml` | the results record | **your task** |

`fn/<f>/` conventions:
- `L0.v`: from setup, proves `ingested`: `prog` defines `_<f>` as `f_<f>`. Keep it.
- `Spec.v`: `Require Import Bzip2VST.Clight.<src>_env.`, any helpers, and the funspec
  `<f>_spec : ident * funspec` (`DECLARE _<f> ...`). Callers import this file, so keep proofs
  out of it.
- `Verif.v`: `Gprog`, the loop invariants and `Lemma body_<f> : semax_body Vprog Gprog f_<f> <f>_spec.`
- Anything else you need (list lemmas, a bridge between std++ and VST's `Znth`) as more files in
  `fn/<f>/`. A lemma that belongs in a shared library goes in your directory too; say so in
  `notes` as a follow-up.

One Clight file per source, many proofs: every function of `compress.c` is proved against
`Bzip2VST.Clight.compress.prog` and its one `CompSpecs`/`Vprog`. Each function has its own
`Gprog` in its own `Verif.v`, listing only the specs it calls, so tasks never share a file.
Composing the bodies of a file into one `semax_func` (or a VST `Component`/VSU per file, and
linking the files) is setup work after the campaign, not a function task.

## Commands

```sh
./check-task.sh <f>            # the acceptance check; must pass before you finish
./build.sh fn/<f>/Verif.v      # build a file and what it imports (only what is out of date)
coqc $(python3 tools/check_task.py --coqargs) fn/<f>/Verif.v   # one file by hand
coqtop $(python3 tools/check_task.py --coqargs)                # interactive; Require your file
./verify.sh                    # every results record (slow; not needed in a task)
```

The first build in a fresh checkout compiles the Clight of your source and its `_env` (seconds:
a cold L0 check takes about 8 s, round 0's L2 check about 30 s); later builds reuse the `.vo`.
`check-task.sh` deletes `fn/<f>/`'s build outputs, then checks everything in
`tools/check_task.py`'s header: the record, the C's hashes, that the Clight regenerates, that
`fn/<f>/` has no `Admitted`/`admit`/`Axiom`/`Parameter`/... , that it builds, that each theorem
exists and rests only on the allowed axioms, and that the statement has the form of its level.
Each failure is a line `check-task: FAIL <f>: ...`.

Keep each scratch `coqc` run to a few minutes; for a slow `entailer!` or `list_solve`, split the
goal rather than wait.

## Levels, in VST terms

The theorem names in the record are fully qualified: `Bzip2VST.Fn.<f>.Verif.body_<f>`.

**L0, ingested.** `clightgen -normalize` turned the unmodified source into Clight and Rocq
accepts it; `fn/<f>/L0.v` proves `ingested`. Setup did this for all 64 functions.

**L1, safe.** `body_<f> : semax_body Vprog Gprog f_<f> <f>_spec`, with `Vprog` and the
`CompSpecs` instance of `Bzip2VST.Clight.<src>_env` (check-task checks both). For L1 the funspec
claims no more than memory safety and its frame:
- `PRE`: the preconditions that make the call safe: `PROP` bounds on the arguments, `PARAMS`,
  `GLOBALS` if it touches globals, `SEP` ownership of exactly the memory it reads (a readable
  share) and writes (a writable share);
- `POST`: the same memory, with contents left existential (`EX c' : list val, data_at sh t c' p`)
  or only partly described, and the return value unconstrained except for its type.
VST's `semax_body` then gives: no undefined behaviour in Clight (bounds, initialized loads, no
signed overflow on `+ - *`, no division by zero, pointer comparisons only on valid pointers),
and nothing outside `SEP` is touched. It is **partial correctness**: VST does not prove
termination. Record that in `notes` if a loop's termination is not obvious. VST does not check
`<<` on signed values for overflow (Clight defines it); if the function shifts signed values,
prove the bound as round 0's `vec_shift_fits` does, or say in `notes` that you did not.

**L2, functional.** The same `semax_body`, and the postcondition states the result equals the
Rocq copy of the Oracle function: `Bzip2Spec.<Module>.<name>` from `../rocqspec/theories`
(`From Bzip2Spec Require Import <Module>.`). Put the copy's constant in `oracle`; check-task
checks it occurs in the funspec's definition (`<f>_spec` unfolded once), so use it there
directly, not only through a helper. If there is no copy of your function's Oracle in
`rocqspec/` yet, stop at L1 and set `blocked = "L2: no Rocq copy of <Oracle function> in
rocqspec/"`. Do not write your own copy: the copy is shared with the RefinedC track and must
pass the differential fuzzer. An L2 counts in the trial only once that fuzzer has run its quota
on the copy (`trial/README.md`); that is outside your task.

**L3, modular.** VST always calls through funspecs: `forward_call` uses the callee's entry in
`Gprog`, never its code. So L1 and L2 proofs of a function with callees already assume their
callees' specs. L3 means those assumptions are discharged: every callee in `uses` has a results
record at L2 or above (L1 for a callee with no Oracle function in `trial/oracle-map.tsv`, such as
`BZ2_bz__AssertH__fail`), and `Gprog` contains that callee's proved spec itself (the constant from
its `semax_body` theorem: `Bzip2VST.Fn.<callee>.Spec.<callee>_spec`), not a restatement.
Check-task checks both. A callee you cannot list (blocked, or below L2) keeps you at L2;
say which in `blocked`.

**L4, end to end.** Not defined for this track: the Oracle ⊑ Spec theorems are in Lean, and
nothing connects a Rocq statement to them formally. Check-task fails on L4; stop at L3.

### The results record

```toml
function = "BZ2_hbAssignCodes"
level = "L2"
theorems = ["Bzip2VST.Fn.BZ2_hbAssignCodes.Verif.body_BZ2_hbAssignCodes",
            "Bzip2VST.Fn.BZ2_hbAssignCodes.L0.ingested"]
oracle = "Bzip2VST.Fn.BZ2_hbAssignCodes.assign_codes.ac_before"
preconditions = [                 # every PROP and SEP assumption of the funspec, in words
  "0 <= minLen <= maxLen <= 20",
  "code and length are disjoint arrays (separate data_at)",
]
uses = []                         # callees whose proved specs are in Gprog (L3)
blocked = ""                      # why it stops below the next level
notes = ""
```

Put the `semax_body` theorem first. `preconditions` lists every assumption of the funspec:
each `PROP` fact, the shares, the `SEP` resources and what they say about separation.

## Recipes (from round 0, `README.md` and `fn/BZ2_hbAssignCodes/`)

- **Read the Clight first.** `clight/<src>.v`, `Definition f_<f>`; or regenerate it as C with
  `clightgen -dclight -normalize ...` in a scratch directory. `-normalize` puts every load in its
  own temporary (`_t'1 = length[i]`), so one C statement can be two `forward`s.
- **Funspec style:** `DECLARE _<f> WITH ... PRE [ tint, tptr tuchar, ... ] PROP (...)
  PARAMS (...) GLOBALS (gv) SEP (...) POST [ tvoid ] PROP () RETURN (...) SEP (...)`. Arrays as
  `data_at sh (tarray tint n) (map Vint (map Int.repr l)) p`; a `ints l` helper (see
  `fn/BZ2_hbAssignCodes/Spec.v`) keeps it short. Structs as `data_at sh (Tstruct _EState noattr)
  v p` or field by field with `field_at`.
- **Loops:** `forward_for_simple_bound n (EX ..., PROP .. LOCAL .. SEP ..)` for
  `for (i = 0; i < n; i++)` with an unchanged bound; otherwise `forward_loop Inv continue: Inv'
  break: Post`. A `for` whose init is not `i = 0` (round 0: `n = minLen`) goes to
  `forward_loop`. Every assertion lists all live locals (`temp`) and all of `SEP`.
- **Index the invariant by the C variable**: the spec's state "after `k` iterations" as a
  function of `k` (round 0: `ac_before L a mn nv`), and one more pass as a lemma
  (`ac_before_succ`).
- **std++ and VST lists:** the Oracle copies use std++ (`!!`, `<[i:=x]>`, `.1`); VST uses
  `Znth`, `upd_Znth`, `Zlength`, `fst`. Bridge them in a separate file that imports std++ and
  `VST.zlist` but not `VST.floyd` (round 0's `bridge.v`), because std++ and VST both define `!!`.
- **Side goals:** `entailer!`, then `list_solve`, `rep_lia`; a `tuchar` load needs the byte
  range (`Forall (fun x => 0 <= x <= Byte.max_unsigned) L` in the PRE).
- **End of a `void` function after a loop with a `break:` assertion:** `entailer!` may refuse
  the `stackframe_of` entailment; round 0 proves it by hand (`Verif.v`, last lines).
- **Calls:** `forward_call (args of the WITH)`. Calls to `malloc`, `free` and `exit` use VST's
  library specs, added by `with_library prog [...]` in `Gprog`. Any other external function
  (`fprintf`, `fwrite`, `ferror`, `fopen64`, `strcat`, ...) needs a funspec in `Gprog` that you
  write in your `Spec.v`; it is trusted, so keep it as weak as the C library allows and list it
  in `notes`.
- **Callee in another source file** (e.g. `sendMTFValues` in `compress.c` calling
  `BZ2_hbAssignCodes` in `huffman.c`): `Require Import` the callee's `Spec.v`, never its
  `_env` (two `CompSpecs` instances in scope confuse instance resolution). The callee's spec
  is stated under its own file's `CompSpecs`; for types without structs, VST's
  `change_compspecs` converts `data_at` between the two. Identifiers agree across files (they
  are `$"name"`).
- **Function pointers** (`strm->bzalloc`, `bzfree`): a call through a pointer needs
  `func_ptr' spec p` in `SEP` for the pointer `p` (VST's `progs/funcptr.c` pattern).
- **`fprintf` (`VPrintf` at a verbosity level, `AssertH`):** VST 2.17 cannot verify a call
  that passes variadic arguments: its argument typecheck (`typecheck_exprlist`,
  `VST/veric/expr.v`) wants exactly the callee's fixed parameters, so `forward_call` leaves the
  unprovable goal `typecheck_error wrong_signature` (probed in setup). A call with no variadic
  argument (`VPrintf0`) works, with a funspec of the program's type for `fprintf`
  (`tptr (Tstruct __IO_FILE noattr)`, `tptr tschar`; calling convention
  `{|cc_vararg:=Some 2; cc_unproto:=false; cc_structret:=false|}`). Every other `VPrintf` sits
  under `if (verbosity >= k)`: make it unreachable with a precondition on the verbosity, and
  list that precondition in `preconditions`.
- **`BZ2_bz__AssertH__fail`** is blocked (its `fprintf` is unconditional). Callers give it a
  stated spec in `Gprog`: any precondition, postcondition `FF` (it ends in `exit(3)`). If you
  can, prove the call unreachable instead (the assertion holds) and leave it out of `Gprog`.

## Allowed axioms

`Print Assumptions` on each theorem may list only these (every VST proof rests on them):

| Axiom | From |
|---|---|
| `Classical_Prop.classic` | CompCert and VST |
| `Axioms.prop_ext` | VST's `msl` |
| `FunctionalExtensionality.functional_extensionality_dep` | VST and CompCert |
| `Ensembles.Extensionality_Ensembles` | Rocq Stdlib `Ensembles`, through VST's `veric` |
| `ClassicalDedekindReals.sig_not_dec`, `ClassicalDedekindReals.sig_forall_dec` | Rocq Stdlib `Reals`, through Flocq and CompCert's `Floats` |

An `Admitted` lemma shows up as an axiom and fails the check.

## Known blockers and risks

- **`goto`:** VST cannot verify a reachable `goto`. The rule `semax_goto` in
  `VST/floyd/SeparationLogicAsLogic.v` has precondition `FF`, and `semax_Sgoto_inv` shows any
  proof of an `Sgoto` needs one. No added rule can change this. VST's triple must hold inside any
  running function, and in a function without the label a `goto` is stuck. So `semax_body` is
  false for a function whose `goto` is reached (`goto/README.md`, proved in Rocq for a function
  with one `goto`). The six functions whose Clight has gotos are recorded at L0
  with `blocked` set: `mainSort` (1), `unRLE_obuf_to_output_FAST` (5), `BZ2_bzCompress` (2),
  `BZ2_bzBuffToBuffCompress` (2), `BZ2_bzBuffToBuffDecompress` (2), `BZ2_decompress` (127, most
  from `-funstructured-switch`). Their callers can still reach L1 and L2 with a stated spec of
  the blocked callee in `Gprog`, but not L3.
- **Variadic `fprintf`:** above. `BZ2_bz__AssertH__fail` is blocked at L0; seven more functions
  call `fprintf` only under a verbosity test.
- **`FILE*` (M8):** VST has no model of stdio. `FILE` is an incomplete struct to VST; you
  specify `fread`/`fwrite`/`ferror`/... yourself (trusted funspecs over an abstract predicate).
  L2 does not apply (there is no Oracle for M8); L1 is the target.

## When you are blocked

Stop, write `results/<f>.toml` at the level you reached with `blocked` saying exactly what the
toolchain cannot do (the tactic, the error message, the Clight construct), and finish. Do not:
edit `clight/`, the C, `tools/`, the scripts or another function's directory; add `Axiom`,
`Parameter`, `Admitted`; or state a weaker spec and record it as a higher level. Changing the
toolchain is setup work, reported to the people running the trial.
