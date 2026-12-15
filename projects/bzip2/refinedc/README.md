# The RefinedC track

bzip2's functions verified with [RefinedC](https://gitlab.mpi-sws.org/iris/refinedc): RefinedC
reads annotated C through Cerberus, translates it to a deep embedding of its Caesium C semantics
in Rocq, and proves the annotated specs with its Lithium automation in Iris separation logic.
This is one of the five tracks of the bzip2 trial (`../trial/README.md`); `AGENTS.md` is how a
fleet agent takes a function through the levels, and the layout is described there.

```sh
docker build -t afe-bzip2-refinedc:dev ../../../images/bzip2-refinedc   # once (base: docker/build-image.sh)
./check-task.sh BZ2_hbAssignCodes        # one function, cold, in the image
./verify.sh -j 2                         # every function with a record
./rc.sh refinedc check fn/BZ2_hbAssignCodes/BZ2_hbAssignCodes.c   # any command in the image
```

| Path | What it is |
|---|---|
| `fn/<f>/<f>.c` | the function's upstream file without its other functions, plus annotations (`tools/fnskel.py`) |
| `fn/<f>/proofs/<f>/` | its Rocq files; `refinedc check` writes `generated_*.v` there (not committed) |
| `results/<f>.toml` | the record of the level reached (trial/CONTRACT.md §4) |
| `include/` | upstream's `bzlib.h` and `bzlib_private.h`, where shared struct annotations would go |
| `tools/fnskel.py` | generates and checks the per-function files; checks callee spec copies (L3) |
| `tools/check_task.py` | the check behind `check-task.sh` |
| `docker/` | builds the toolchain base image `afe-refinedc:e52b77f` (round 0) |

## Status

Setup took every function of `../trial/targets.tsv` through RefinedC's frontend and Rocq:

| Milestone | Functions | L0 or above | Not ingested (`level = "none"`) |
|---|---|---|---|
| M1 Huffman | 3 | 2 (`BZ2_hbAssignCodes` at L1) | 1 |
| M2 Small helpers | 15 | 14 | 1 |
| M3 Fallback sort | 3 | 1 | 2 |
| M4 Main sort | 6 | 3 | 3 |
| M5 Compress block | 3 | 1 | 2 |
| M6 Decompress block | 3 | 2 | 1 |
| M7 Stream API | 14 | 11 | 3 |
| M8 stdio layer | 17 | 14 | 3 |
| **All** | **64** | **48** | **16** |

`results/<f>.toml` has each function's outcome, and `AGENTS.md` ("Known limits of the
toolchain") what the frontend rejects: string literals (9 functions, 6 of them only through
`VPrintf`), two block-scoped locals of the same name (5), a cast to void (1), integer + pointer
(1). `BZ2_hbAssignCodes` is at L1 from round 0 (below).

## Round 0: `BZ2_hbAssignCodes`

`fn/BZ2_hbAssignCodes/BZ2_hbAssignCodes.c` is `upstream/huffman.c` reduced to the function, with
`[[rc::...]]` lines added (`tools/fnskel.py check` checks that). Given the same preconditions as
PR #62's `hbAssignCodes_refines`:
- `code` and `length` are disjoint arrays: they are separately owned;
- `0 ≤ minLen ≤ maxLen ≤ 20`, `alphaSize ≤ 258`;
- `alphaSize` is at most each array's length.

The proof shows that:
- the function has no undefined behaviour in Caesium: no out-of-bounds access and no signed
  overflow in `vec++`, `vec <<= 1` or `n++`;
- it reads `length` without changing it;
- if it returns, it leaves `code` equal to `(ac_before L a mn (mx + 1) (c, 0)).1`.

RefinedC proves partial correctness: termination is not part of the statement (`AGENTS.md`).
`ac_before` is the Rocq copy of the Oracle's loops,
`fn/BZ2_hbAssignCodes/proofs/BZ2_hbAssignCodes/assign_codes.v`, started from the array's initial
contents `c`. `Print Assumptions type_BZ2_hbAssignCodes` says *Closed under the global context*:
no axioms (`check-task.sh` prints it).

Not done, and the reason the record says L1, not L2: the analogue of PR #62's
`outerFold_eq_assignCodes`, i.e. that for symbols whose lengths lie in `[minLen, maxLen]` the
result equals `assign_codes` (the Oracle, started from zeros). That is a lemma about two pure
functions, the same argument as in Lean, and involves no C. The Oracle copy is also to move to
`Bzip2Spec.AssignCodes` (`projects/bzip2/rocqspec/`), which has the same definitions.

### Effort (round 0)

| | RefinedC (this directory) | Lean bridge (PR #62) |
|---|---|---|
| Spec and proof written by hand | 22 annotation lines in the C, 106 lines of Rocq: spec, 12 lemmas, one 19-line tactic | ~200 lines for the function (loops, entry, BitVec facts) + 52 in `Ops.lean` |
| Memory, bounds, UB side conditions | automatic | by hand (BitVec lemmas) |
| Check time | ~14 s for the whole project (round 0's file had only the function and two typedefs; in the per-function layout, with all of huffman.c's declarations, ~1 min) | — |
| Iterations to a passing proof | 8 runs of `refinedc check` | — |

The PR #62 column does not count the ~150 Lean lines relating its result to the Oracle (the
step "not done" above).

What needed thought:
- **Invariants:** each loop's invariant is a closed proposition, and RefinedC instantiates
  existentials from the variables' types. So the outer state is indexed by the value of `n`
  (`ac_before ... nv`), not by an iteration count, which it could not solve for
  (`mn = mn + ?k`).
- **Side goals:** what remained after the automation was arithmetic on the spec:
  - one more inner pass (`ac_inner_succ`, `ac_inner_hit`);
  - the exit counters (`j = a`, `n = mx + 1`);
  - the bound `vec ≤ 258 · (2^21 − 1)` (`ac_vec_bound`), which rules out overflow.

  `ac_solve` prepares these, then hands them to RefinedC's `solve_goal`.

## What is trusted

| | RefinedC | Lean bridge (PR #62) |
|---|---|---|
| Source to formal object | Cerberus parses and type-checks the C (its typed AST, *not* its Core semantics); `frontend/ail_to_coq.ml` (1,600 lines of OCaml) translates that into Caesium code | clang + `opt` produce LLVM IR; `lift_llvm.py` turns it into shallow Lean functions |
| Form of the result | Deep embedding: `generated_code.v` is a control-flow graph of blocks, a near-literal image of the C | Shallow embedding: one Lean function per block, with the restructuring done by the lifter |
| Semantics | Caesium (the RefinedC authors' C semantics, about 6,600 lines of Rocq), with an Iris adequacy theorem connecting the typing judgment to its operational semantics | `Semantics.lean`, written for PR #62 |
| Checker | Rocq kernel | Lean kernel |

So RefinedC also trusts a translator, but a more established one: it is published, maintained
and used across the RefinedC examples, and its output is a syntactic image that can be read
next to the C. Its semantics is Caesium, not ISO C as Cerberus's Core defines it. Caesium is a
peer-reviewed model, but its own.

## Costs and open points

- **Two spec languages:** the spec is a hand copy of the Lean Oracle in Rocq. No proof
  connects the two; the trial's differential fuzzer (`../trial/README.md`) tests each copy against
  the Lean Oracle. This is the main cost of using RefinedC in a Lean project.
- **Toolchain:** a second prover (Rocq 9.3, Iris, stdpp, Lithium) in a 4.6 GB image. RefinedC
  moves fast: this used a commit from the day of the experiment, and pinning dune 3.23.1 was
  needed to build its pinned Cerberus.
- **`int` is 32 bits:** Caesium's `i32` is the C `int` here, as in PR #62.
