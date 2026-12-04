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
- `plan/`: the task tree the `libpng/plan` task proposes (`tools/check_plan.py`), with its reasons in
  `docs/PLAN.md`; once merged, a person copies it to afe-tasks `tasks/libpng/`.
- `docs/`: `surface-area.json` (generated: `tools/ingest_oss_fuzz.py surface libpng`), its documentation in
  `surface-area/{read,write,core,types,format}.md` (`tools/check_surface_doc.py PART` checks each
  names its part of the inventory), and what the other tasks write.
- `fuzz/`: `oss-fuzz.md` (what OSS-Fuzz fuzzes) and `corpus/seed/`; the harnesses come with the fuzz tasks.

## The Lean formalization

Three layers, each held to the next, and every difference between libpng and the standard shown
rather than hidden:

1. **The spec** (`Png.Spec`): the PNG standard (`standard/png-3.md`) in Lean, stated for every
   `Png.Spec.Quirks`. `Quirks.strict` is the standard; `Quirks.libpng` is libpng's behaviour,
   one field per departure, each with its `docs/DEVIATIONS.md` entry and a witness PNG.
2. **The decoder** (`Png.Decoder`): an executable decoder written from the standard, proven to
   decode exactly what the spec says, for every `Quirks`.
3. **The oracle** (`Png.Oracle`): libpng's C mirrored in Lean, the same structure, state and
   order of checks, held to the C library by differential fuzzing.

The oracle and the decoder under `Quirks.libpng` should agree: a fuzzer compares them, and
proofs relate them where they can. Where they disagree, either a quirk is missing or one of them
is wrong; either way it becomes a finding. It is a Lake package rooted here (`lakefile.toml`;
Lean 4.36.0, Mathlib v4.36.0).

| Directory | What | Lean library |
|---|---|---|
| `spec/` | The PNG standard in Lean, with libpng's departures as `Quirks` | `PngSpec` (`Png.Spec.*`) |
| `decoder/` | A decoder written from the standard, for every `Quirks` | `PngDecoder` (`Png.Decoder.*`) |
| `oracle/` | libpng's C, mirrored in Lean | `PngOracle` (`Png.Oracle.*`) |
| `proofs/` | The decoder meets the spec; the oracle agrees with the decoder | `PngProofs` (`Png.Proofs.*`) |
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
