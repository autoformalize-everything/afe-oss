# VST track: `BZ2_hbAssignCodes` in Rocq (round 0)

> **Layout since the trial setup.** This file is the round-0 report (PR #103). The track now
> covers all of libbz2 in the per-function layout of `trial/CONTRACT.md`; `AGENTS.md` is how to
> work in it. What moved: the C is no longer a one-function extract (`src/hb_assign_codes.c`,
> checked by `tools/check_source.py`) but the whole of `upstream/huffman.c`, through
> `tools/clightgen.sh` into the committed `clight/huffman.v`; the proof is in
> `fn/BZ2_hbAssignCodes/` (`Spec.v`, `Verif.v`, `assign_codes.v`, `bridge.v`); `check.sh` and
> `dev.sh` are replaced by `check-task.sh BZ2_hbAssignCodes` and `build.sh`; the image is
> `afe-bzip2-vst:dev` (`images/bzip2-vst/Dockerfile`, same versions as `docker/install.sh`).
> File names below are round 0's.

An experiment for WS6: the function that PR #62 verifies through the Lean LLVM bridge and PR #83
verifies with RefinedC, verified here with [VST](https://vst.cs.princeton.edu/) (the Verified
Software Toolchain). CompCert's `clightgen` turns the C into a Clight AST in Rocq. VST's Floyd
automation then proves a separation-logic spec of it, and VST's soundness proof relates that
spec to CompCert's Clight semantics.

```sh
./check-task.sh BZ2_hbAssignCodes   # from scratch: source hashes, clightgen, Rocq, Print Assumptions
```

## What is proved

`src/hb_assign_codes.c` is `upstream/huffman.c:152-166` byte for byte, preceded by the two
typedefs it needs (`Int32` is `int` and `UChar` is `unsigned char`, as in `bzlib_private.h`).
`tools/check_source.py` checks the function text against upstream, checks the typedefs against
upstream's header, and rejects any other code in the file. Unlike #83, the C carries no
annotations. The spec and the loop invariants are in Rocq, in `proof/verif_hb_assign_codes.v`:

```coq
Definition hbAssignCodes_spec : ident * funspec :=
 DECLARE _BZ2_hbAssignCodes
  WITH sh : share, shl : share, cp : val, lp : val, c : list Z, L : list Z, mn : Z, mx : Z, a : Z
  PRE [ tptr tint, tptr tuchar, tint, tint, tint ]
    PROP (writable_share sh; readable_share shl;
          0 <= mn; mn <= mx; mx <= 20; 0 <= a <= 258; a <= Zlength L; a <= Zlength c;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) L)
    PARAMS (cp; lp; Vint (Int.repr mn); Vint (Int.repr mx); Vint (Int.repr a))
    SEP (data_at sh (tarray tint (Zlength c)) (ints c) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (ac_before L (Z.to_nat a) mn (mx + 1) (c, 0)))) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp).

Lemma body_BZ2_hbAssignCodes : semax_body Vprog Gprog f_BZ2_hbAssignCodes hbAssignCodes_spec.
```

The preconditions are those of PR #62 and #83:
- `code` and `length` are disjoint arrays: the two `data_at` are separate (`*`) in the
  precondition;
- `0 ≤ minLen ≤ maxLen ≤ 20`, `alphaSize ≤ 258`;
- `alphaSize` is at most each array's length;
- `length` holds bytes. This is the `L at_type int u8` of #83.

The proof shows that, in CompCert's Clight semantics as VST models it:
- the function has no undefined behaviour: every array access is in bounds; every load reads an
  initialized value of the right type; and `vec++`, `n++` and `i++` do not overflow (VST checks
  signed overflow on `+`);
- `vec <<= 1` does not overflow either. Clight defines `<<` on `int` as wrapping, so VST does not
  check this one. The loop invariant fixes `vec` to the exact integer `(ac_before ...).2`, and
  the lemma `vec_shift_fits` shows that twice that value fits an `int` (C11 6.5.7p4);
- it only reads `length`, which needs nothing more than a readable share. This is more general
  than #83's full ownership. `length` is unchanged;
- it leaves `code` equal to `(ac_before L a mn (mx + 1) (c, 0)).1`.

This is the statement #83 proves, with the same Rocq functions: `proof/assign_codes.v` is #83's
`assign_codes.v` (`ac_step`, `ac_inner`, `ac_outer`, `ac_before`, `assign_codes` and the 12
lemmas, including the overflow bound `ac_vec_bound`). The definitions and lemma statements are
unchanged. Only the imports differ, and three proof scripts needed small changes for this
toolchain's Rocq and std++ (the file's header comment lists them). There are two differences in
form:
- `c` is not required to hold values in `int` range. VST stores `Int.repr` of each element, so
  the theorem is about the `int`s the array holds. This makes it slightly more general than #83.
- `a` is a `Z` with `0 ≤ a`, used as `Z.to_nat a`; #83 has `a : nat`.

As in #83, the result is partial correctness: the theorem does not prove termination, though
the loops are bounded.

`Print Assumptions body_BZ2_hbAssignCodes` (`proof/print_assumptions.v`) lists six axioms:

| Axiom | Where it comes from |
|---|---|
| `Classical_Prop.classic` (excluded middle) | CompCert's libraries (e.g. `Cstrategy`, `Behaviors`) and VST |
| `Axioms.prop_ext` (propositional extensionality) | VST's `msl` (`VST.msl.Axioms`) |
| `FunctionalExtensionality.functional_extensionality_dep` | VST and CompCert |
| `Ensembles.Extensionality_Ensembles` | Rocq stdlib `Ensembles`, used by VST's `veric` |
| `ClassicalDedekindReals.sig_not_dec`, `sig_forall_dec` | Rocq stdlib `Reals`, through Flocq and CompCert's `Floats` |

These are the axioms every VST proof rests on. They are all consistent with Rocq's logic and
with each other. #83's RefinedC proof has none (*Closed under the global context*).

Not done (as in #83): the step to `assign_codes`, the Oracle started from zeros. That is a lemma
about two pure functions and involves no C. It would be the same Rocq lemma for #83 and this
experiment.

## Effort

| | VST (this directory) | RefinedC (PR #83) | Lean bridge (PR #62) |
|---|---|---|---|
| Spec and proof written by hand | 143 lines of Rocq in `verif_hb_assign_codes.v`: 27 for the spec and setup, 15 for two `vec` lemmas, 101 for the proof script (about 45 of them the three loop invariants, which restate every local and array). Plus 41 lines of std++-to-VST list lemmas in `bridge.v` | 22 annotation lines in the C, 106 lines of Rocq | ~200 lines for the function + 52 in `Ops.lean` |
| Spec copied from #83 | `assign_codes.v`, 75 lines of code | — | — |
| Memory, bounds, UB side conditions | mostly automatic (`forward`, `entailer!`). By hand: the `tuchar` load's range and the end of the function | automatic | by hand |
| Check time | 9.8 s of `coqc`: 7.3 s for the proof, 0.9 s for the generated Clight, 1.5 s for the spec and bridge. About 19 s wall with clightgen and docker start-up | ~14 s | — |
| Iterations to a passing proof | 17 runs of `coqc` on the proof file (6 of them only to print goals); 7 on porting `assign_codes.v` and writing `bridge.v` | 8 runs of `refinedc check` | — |

What needed thought:
- **Invariants:** the outer loop needed three assertions: the invariant, the state at
  `continue` (before `n++`), and the state at `break`. Each is indexed by the value of `n`, as
  in #83 (`ac_before ... nv`). The inner loop is a plain `forward_for_simple_bound`. Unlike
  RefinedC, Floyd has no trouble with existentials, but every assertion has to list all live
  locals and both arrays.
- **Bridging list libraries:** the spec uses std++ (`!!`, `<[i := x]>`, `!!!`) and VST uses its
  own (`Znth`, `upd_Znth`). VST also has `!!` as a prefix notation for pure facts, and no `.1`.
  So `bridge.v` imports std++ and VST's `zlist` (but not VST's logic) and restates one inner
  step as `if Znth j L =? n then (upd_Znth j code vec, vec + 1) else st` (`ac_step_Z`). The
  proof file then only `Require`s the spec and uses `fst`/`snd`.
- **Floyd idioms:** the `for` loop's `n = minLen` has to be left to `forward_loop`. The end of a
  `void` function after a loop with a `break:` assertion is a `stackframe_of` entailment that
  `entailer!` refuses, so it is proved by hand (3 lines).
- **Side goals:** what remained was the spec arithmetic. That covers one more inner pass
  (`Hstep`, from `ac_step_Z`), one more outer pass (`ac_before_succ`), `Int.shl` of a value in
  range, and the bound `ac_vec_bound` for `vec++`.

## What is trusted

| | VST | RefinedC (PR #83) | Lean bridge (PR #62) |
|---|---|---|---|
| Source to formal object | CompCert's front end (preprocessor, parser, elaborator: OCaml, unverified) produces CompCert C. The verified passes `SimplExpr` and `SimplLocals` turn that into Clight. `Clightnorm` (178 lines of OCaml, unverified, the `-normalize` pass) moves each memory load into its own temporary. `ExportClight` (251 lines of OCaml) prints the AST as a `.v` file | Cerberus parses and type-checks the C; `ail_to_coq.ml` (1,600 lines of OCaml) translates it into Caesium code | clang + `opt` produce LLVM IR; `lift_llvm.py` turns it into shallow Lean functions |
| Form of the result | Deep embedding: `f_BZ2_hbAssignCodes` is the Clight AST, a near-literal image of the C (`for` loops become `Sloop`, and `length[i]` is loaded into `_t'1`) | Deep embedding, Caesium control-flow graph | Shallow embedding, restructured by the lifter |
| Semantics | CompCert Clight. VST's program logic is proved sound in Rocq against it (`veric`). VST adds a stricter typechecker that forbids signed overflow on `+ - *` | Caesium (about 6,600 lines of Rocq), with an Iris adequacy theorem | `Semantics.lean`, written for PR #62 |
| Axioms | the six above | none | see PR #62 |
| Checker | Rocq kernel | Rocq kernel | Lean kernel |

**Clight against the C that clang or gcc compile.** The proof is about Clight, not ISO C. This
program uses no evaluation order, `volatile`, floating point or casts beyond the
`unsigned char` → `int` promotion. For such a program, Clight's semantics and the C standard's
agree once undefined behaviour is ruled out. The proof rules it out: bounds, initialized loads,
and signed overflow in all four arithmetic operations, using the separate lemma for `<<`. That
agreement is an informal argument, not a theorem. It is the same one #83 makes for Caesium.
Clight's `int` is 32 bits and pointers are 64 (CompCert `amd64-linux`, VST `BITSIZE=64`), which
matches the x86-64 and AArch64 ABIs that gcc and clang use. The spec does not cover `code` and
`length` overlapping, which the separating `*` rules out (as in #62 and #83).

**`clightgen` and CompCert's front end.** Everything up to CompCert C is unverified: CompCert's
own parser and elaborator, with the system `cpp` as preprocessor. This file has no macros or
includes, so the preprocessor does nothing to it. `SimplExpr` and `SimplLocals` are verified
CompCert passes. `Clightnorm` and the printer are unverified, but their output is the Rocq
file that the proof is checked against. So a printer bug could only make the proof be about a
different program than the C. It cannot make a false proof check. The generated Clight can be
read next to the C (`_build/hb_assign_codes.v`, or `clightgen -dclight` for C syntax).

**If the binary is built with CompCert (`ccomp`).** This is what VST offers that #62 and #83
cannot: CompCert's correctness theorem carries Clight behaviour down to assembly. `ccomp` runs
the same front end, `SimplExpr` and `SimplLocals`, and then its verified back end. So the gap
between the verified Clight and the compiled code shrinks to three pieces:
- `Clightnorm`, which `ccomp` does not run. It only names loads, which here is
  `_t'1 = length[i]`.
- the printing and re-reading of the AST;
- CompCert's unverified assembler and linker steps.

The front end is still trusted, but it is the same one on both sides. With gcc or clang there
is no such link: the compiler is trusted outright, as in #83. In #62, the LLVM IR that clang
produced is what gets lifted, so #62 is closer to the clang binary, but it trusts its own lifter
and semantics.

**Compared with #83 and #62.** All three trust an unverified translator from C:
- VST trusts CompCert's parser and elaborator, which are widely used and tested and are the
  input to a verified compiler. It adds two small OCaml passes.
- RefinedC trusts Cerberus's front end plus `ail_to_coq`.
- #62 trusts clang and `lift_llvm.py`.

On semantics, VST's Clight is the most established of the three: it is CompCert's, used by
CompCert's own proofs and by VST's case studies. Caesium is RefinedC's own peer-reviewed model,
and `Semantics.lean` was written for #62.

## Costs and open points

- **Two spec languages:** as in #83, the spec is a hand copy of the Lean Oracle in Rocq, and a
  person has to check that the two agree. Here it is literally #83's copy, so the two Rocq
  experiments prove the same functional statement.
- **Toolchain:** a second prover in a 3.0 GB image (`ocaml/opam:debian-12-ocaml-4.14` + opam),
  built in about 20 minutes. All versions come from the `coq-released` opam repository and are
  pinned in `docker/install.sh`:

  | Package | Version |
  |---|---|
  | `coq-vst` | 2.17 (classic VST, not the Iris-based 3.x betas) |
  | `coq-compcert` | 3.18 (`clightgen -version` and CompCert's `VERSION` file say 3.17: the v3.18 tag did not bump them) |
  | Rocq (`rocq-core`, `coq`) | 9.1.1 |
  | `rocq-stdlib` | 9.0.0 |
  | `coq-stdpp` | 1.12.0 |
  | `coq-flocq` | 4.2.2 |
  | `coq-vst-zlist` | 2.13 |
  | `menhir` | 20260209 |
  | `dune` | 3.23.1 |
  | OCaml | 4.14.5 |

  The version matrix is tight. VST 2.17 needs CompCert 3.18, which needs Rocq < 9.3. std++ 1.12
  (for the copied spec) needs Rocq < 9.2. #83's RefinedC is on Rocq 9.3 with a std++ dev
  version, so the two Rocq experiments cannot share an image. The Iris-based VST 3.x exists only
  as betas pinned to older Rocq and CompCert versions.
- **License:** `coq-compcert` from opam is CompCert under its non-commercial INRIA license,
  except for files that are dual-licensed under the LGPL, such as `clightgen`'s `export/` files
  (`Clightnorm.ml`, `ExportClight.ml`).
  VST is BSD. This matters if the toolchain is redistributed or used commercially.
- **Verbosity:** Floyd's assertions restate every local, so this proof is longer than #83's
  (101 lines of proof script against RefinedC's 22 annotation lines and a 19-line tactic). In
  return the C needs no annotations, the spec is ordinary Rocq, and each step can be inspected
  interactively.
- **`<<` overflow:** VST does not check signed overflow of `<<`, so for code that shifts signed
  values, a lemma like `vec_shift_fits` is needed to claim C-level UB freedom.
