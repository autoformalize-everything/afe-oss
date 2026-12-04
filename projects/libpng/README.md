# libpng

| | |
|---|---|
| Upstream | https://github.com/pnggroup/libpng.git (homepage http://www.libpng.org/pub/png/libpng.html) |
| Commit | `cd952f49f95bb27154ae77dbb103032d95f6e580` (2026-09-28, "Release libpng version 1.6.59") |
| Release | `v1.6.59` |
| License | `upstream/LICENSE` (COPYRIGHT NOTICE, DISCLAIMER, and LICENSE) |
| OSS-Fuzz | `projects/libpng` at oss-fuzz fcbc4f497 2025-12-10; build script `upstream/contrib/oss-fuzz/build.sh` |
| Dependencies | zlib (https://github.com/madler/zlib.git): outside the formalization; the image adds `cmake`, `zlib1g-dev` to the template's packages (OSS-Fuzz's Dockerfile installs `make`, `autoconf`, `automake`, `libtool`, `zlib1g-dev`) |

`upstream/` is `git archive` of that commit, unmodified. Do not edit it: changes to libpng itself go upstream. To move the pin, replace the directory with a newer `git archive` and update this file in the same commit.

Created by `tools/ingest_oss_fuzz.py vendor libpng --ref v1.6.59 --namespace Png` from the `bzip2` project: `tools/`, `STYLE.md` and `AGENTS.md` are its copies with the names replaced (the examples in `STYLE.md`, `AGENTS.md` and the tools' comments then rewritten for libpng by hand), and this project owns them. Lean namespace: `Png` (`Png.Spec`, `Png.Oracle`, `Png.Proofs`, `Png.Test`).

## Layout

- `upstream/`: the vendored source.
- `standard/`: the PNG standard, W3C Third Edition, vendored (`standard/README.md`): `png-3.md`
  is what tasks read and cite (`png-3.md §11.2.1`).
- `spec/`, `oracle/`, `proofs/`, `tests/`: the Lean formalization; `tools/verify.sh` checks it.
- `checks/`: each task's acceptance check (`tools/check-task.sh <task>`).
- `docs/`: `surface-area.json` (generated: `tools/ingest_oss_fuzz.py surface libpng`) and what the tasks write.
- `fuzz/`: `oss-fuzz.md` (what OSS-Fuzz fuzzes) and `corpus/seed/`; the harnesses come with the fuzz tasks.

## The Lean formalization

A specification, an executable Lean implementation (the oracle) proven to meet it, and
differential fuzzers that hold the C library and the oracle to the same behaviour. It is a Lake
package rooted here (`lakefile.toml`; Lean 4.36.0, Mathlib v4.36.0).

| Directory | What | Lean library |
|---|---|---|
| `spec/` | What libpng's inputs are and what they mean, stated declaratively | `PngSpec` (`Png.Spec.*`) |
| `oracle/` | The executable implementation | `PngOracle` (`Png.Oracle.*`) |
| `proofs/` | Proofs that the oracle meets the spec | `PngProofs` (`Png.Proofs.*`) |
| `tests/` | Unit tests (`#guard`) and golden vectors, run by `lake test` | `PngUnitTests` (`Png.Test.*`) |
| `fuzz/` | libFuzzer harnesses comparing the C library and the oracle | |

What a PNG is and means is the standard's (`standard/png-3.md`); what libpng does with it is
the vendored source's (`upstream/`), and where any description of libpng disagrees with the
source, the source wins. Where libpng departs from the standard, that is a quirk.
`docs/surface-area.md` is the cited inventory of that source.

The rules are in [STYLE.md](STYLE.md): one module per part in the namespace named after it, no
shared files between tasks (Lake builds every module by glob, and the root modules are never
edited), citations of the C source as `file.c:LINE`, no `sorry`, `native_decide`, heartbeat
overrides or silenced linters. `checks/<task>.lean` states what each task must provide, under
the names other tasks import.

Build and check, from the repository root:

```sh
docker build -t afe-libpng-lean:dev -f images/libpng-lean/Dockerfile projects/libpng   # once per host
projects/libpng/tools/verify.sh                 # every stage
projects/libpng/tools/verify.sh build style     # only these, after fixing what they reported
projects/libpng/tools/check-task.sh <task>      # what that task must provide
```

`verify.sh` runs named stages and ends each with `verify: STAGE: ok` or `FAILED`: `packages`
(the image's prebuilt Lake packages), `sources` (no `sorry`/`admit`/`axiom`, import rules,
untouched root modules, citations, the fuzz setup, the deviation ledger), `build`, `style`,
`axioms` (`propext`, `Classical.choice`, `Quot.sound` only), `lint` (doc strings, unused
arguments) and `test` (`lake test`).

The image carries the Lake dependencies of `lake-manifest.json`, Mathlib's build included,
read-only in `/opt/libpng-lake/.lake/packages`; `tools/use-image-packages.sh` links them into a
checkout. Changing `lake-manifest.json` means rebuilding the image.

The tasks are in afe-tasks under `tasks/libpng/`.
