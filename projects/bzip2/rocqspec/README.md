# Rocq copies of the Lean Oracle

The Rocq tracks of the trial (`vst`, `refinedc`; `trial/README.md`) prove C functions against a
Rocq copy of the Lean Oracle function, not the Oracle itself. This directory holds those copies,
once, for both tracks:

- logical prefix `Bzip2Spec`;
- one file per Oracle function, `theories/<Module>.v` (`theories/AssignCodes.v`: the copy of
  `Bzip2.Oracle.Compress.Huffman.assignCodes`, the Oracle function of `BZ2_hbAssignCodes`);
- definitions written as the Oracle's loops, plus lemmas about those pure functions that the
  proofs share (bounds, unfolding one step). Nothing about C, and no VST or RefinedC import:
  only Rocq and std++.

A track uses them with `-Q <path to rocqspec>/theories Bzip2Spec` and
`From Bzip2Spec Require Import AssignCodes.` A copy is checked against the Lean Oracle by the
differential fuzzer, `trial/difffuzz/`, through its extraction to OCaml (below).

## Rocq versions

The two tracks' images have different Rocq and std++ versions, and every file here must build
on both:

| Image | Rocq | std++ | Rocq stdlib |
|---|---|---|---|
| `afe-vst:2.17` (VST track) | 9.1.1 | 1.12.0 | 9.0.0 |
| `afe-refinedc:e52b77f` (RefinedC track) | 9.3.0 | dev.2026-11-27.2.4bfcd9aa | 9.2.0 |
| `afe-bzip2-difffuzz:dev` (extraction, `images/bzip2-difffuzz`) | 9.1.1 | 1.12.0 | 9.0.0 |

`theories/AssignCodes.v` builds on all three, without a warning. What it takes:

- **Proofs in plain Ltac, not ssreflect.** Rocq 9.3 deprecates ssreflect's `rewrite` (warning
  `rewrite-rw`: it is now `rw`), and Rocq 9.1 has no `rw`. Round 0's RefinedC copy used `rw`, the
  VST copy `rewrite`.
- **No std++ lemma whose statement changed between 1.12 and dev.** `list_lookup_total_insert`
  and `list_lookup_insert` changed: 1.12 states them for the index inserted at, dev for any index
  with a `decide`. The file proves the instance it needs (`lookup_total_insert_here`).
- **The coercion `Z.of_nat` declared locally**, as RefinedC's `typing` (which round 0's copy
  imported) declares it.

Check a file on both images before committing it:

    for img in afe-vst:2.17 afe-refinedc:e52b77f; do
      docker run --rm --network none --entrypoint "" -u "$(id -u)" -e HOME=/tmp \
        -e PATH=/home/opam/.opam/4.14/bin:/usr/bin:/bin -v "$PWD:$PWD" -w "$PWD" "$img" \
        rocq compile -Q theories Bzip2Spec theories/AssignCodes.v
    done

(from this directory; delete the `.vo` files after, since the two versions' differ).

## Extraction

`extraction/<Module>.v` extracts the copy's functions to OCaml; `extract.sh` builds the theories
and runs every extraction, writing `ocaml/<Module>.ml` and `.mli`. They are generated, and
committed so that a reader sees the code the fuzzer runs:

    sh rocqspec/extract.sh           # rewrite ocaml/; commit the result
    sh rocqspec/extract.sh --check   # fail if ocaml/ is not what extraction/ generates

`trial/difffuzz/build.sh` runs the check first, so a harness never runs a stale extraction.
Extraction runs in `afe-bzip2-difffuzz:dev`, so with Rocq 9.1.1 and std++ 1.12.0. Rocq 9.3 with
std++ dev extracts `AssignCodes` to the same code, except that std++ dev's list functions
(`list_lookup`, `list_insert`, `replicate`) are in a module `Coq_list`: the text differs, so
`ocaml/` is pinned to the image's versions.

### Integers

Nothing is mapped to OCaml's types: no `Extract Inductive`, no `Extract Constant`, no
`ExtrOcaml*` module. `nat` is extracted as unary numbers, `positive` and `Z` as binary ones,
`bool`, `list`, `option` and pairs as their own OCaml types, and every operation (`Z.add`,
`Z.shiftl`, `Z.eq_dec`, std++'s `!!` and `<[_:=_]>` on lists) from its Rocq definition. Each
extraction is one self-contained file, with its own copies of these types.

What that means for trust: the OCaml computes what the Rocq definitions compute, provided that
Rocq's extraction (unverified OCaml) and the OCaml compiler are right. Nothing else is assumed
except the conversions between OCaml `int`s and the extracted types, which each harness's glue
writes by hand (`trial/difffuzz/<function>.ml`; about 20 lines, the same in every harness).

The alternatives, and why not:
- `ExtrOcamlNatInt` and `ExtrOcamlZInt` map `nat`, `positive`, `N` and `Z` to OCaml's 63-bit
  `int`. They add to the trusted base a hand-written OCaml realisation of each operation they
  replace, and they wrap silently on overflow. They were also slower here: 2.6 ms per call of
  `assign_codes` on 258 symbols and lengths 0..20, against 1.3 ms unmapped, because a `match`
  on a mapped `nat` or `Z` becomes a call through closures.
- `ExtrOcamlZBigInt` (Zarith) is exact, but adds the realisations too, for numbers that stay
  below `2^31` in every function of the library.
