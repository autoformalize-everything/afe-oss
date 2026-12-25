# `amd64` setup

A sixth track, added after the pilot: x86-64 machine code on the processor
model Anthropic published with Rattle (2026-12-17, `3237c149`). `amd64/AGENTS.md` describes it.

## What was done

- **The model on Lean 4.36** (upstream: 4.33.1). `amd64/patches/0001-lean-4.36.patch`, 15 added
  lines and 9 removed: the toolchain pins; a variable named `given`, now a keyword; and the model's
  audit for replaced code, which has to let through the `T.ctorIdx._impl` that Lean itself now
  generates (331 of them, and nothing else). All of `x86`, `x86-user` and `x86-demo` build, their
  audits of statements and axioms included. `x86-run` (the binary runner) was not built.
- **The image** `afe-bzip2-amd64:dev`, on `afe-bzip2-lean:dev`: 13 GB, of which 11.9 GB is shared.
- **The converter in Lean** (`Ingest.lean`). It covers 11,769 instructions in 63 functions, the
  count `llvm-objdump` gives. No instruction in libbz2 is unknown to the model.
- **L0** for 63 functions; `bz_config_ok` has no code, as on AArch64.

## Findings

- The kernel runs the model's decoder fast enough to certify every instruction: all 63 listings
  build in about 80 s with 24 threads, 3.5 GB peak.
- The decoder theorem for every processor (`portableEncodingsDecode`) covers all of clang's
  encodings but its long NOPs.
- The Oracle, the model and its program logic load in one Lean environment, and the image has
  Mathlib, so L4 could be one kernel check here. On prooflib it cannot.

## Left for L1

See "Gaps" in `amd64/AGENTS.md`: the call contract, instruction rules, placement and data, and a
decompiler.

The track is not in `trial/tracks.toml`, so `gen-tasks.py` makes no fleet tasks for it: until the
call contract exists there is nothing for a function task to prove.
