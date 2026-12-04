# Oracle: the stateful driver of the progressive reader

Write, in `projects/libpng/oracle/Png/Oracle/Vm.lean` (module `Png.Oracle.Vm`), the oracle's half of the stateful
harness (`docs/PLAN.md`, "The VM", has the byte formats; the C half is `libpng/fuzz/push-vm`):

- `inductive Op`: `feed n`, `feedAll`, `setInterlace on`, `setCrc critical ancillary`, `setBenign on`,
  `setLimits width height`, `setChunkCache n`, `setChunkMalloc n`, `resume on` (`deriving BEq, Repr`), and
  `decodeProgram : ByteArray -> List Op` / `encodeProgram : List Op -> ByteArray` as in the PLAN's table
  (`decodeProgram` never fails: it stops at `END` or at the first byte that is not an opcode, or at a truncated
  operand);
- `run (I : Zlib.Impl) (prog : List Op) (input : ByteArray) : List Event`: start from `PngStruct.init I` and
  execute the instructions in order against the input: `feed n` calls `processData` with the next `min n
  remaining` bytes (also when that is zero bytes), `feedAll` with all that is left; the settings change the
  `Config` fields or the state's flags the way libpng's `png_set_crc_action` (`pngrtran.c:40-105`),
  `png_set_benign_errors` (`pngset.c:1925-1943`), `png_set_user_limits` (`pngset.c:1868-1883`),
  `png_set_chunk_cache_max` (`pngset.c:1886-1893`) and `png_set_chunk_malloc_max` (`pngset.c:1896-1920`: 0 means
  unlimited) do, with the operand ranges of the PLAN's table; an error from `processData` is caught
  (the `setjmp`), its event is already in the log, and the run stops unless `resume` was set, in which case the
  following instructions go on feeding the same struct; the result is the state's event log;
- `encodeTrace : List Event -> ByteArray`, the byte encoding of the PLAN, and `filterWarnings`: the
  normalisation both sides apply before comparing (`warning` events whose text begins with the name and `: ` of a
  known chunk that the oracle does not interpret are dropped; the list of those names is in the PLAN);
- `chunked (n total : Nat) : List Op`: `ceil(total / n)` instructions `feed n` (the empty program for `total = 0`;
  `n = 0` is treated as `1`).

`checks/oracle/vm.lean` has the formats worked on examples, and traces measured on libpng: the 2x2 image in
pieces of every size, and a 3x3 interlaced image with and without `png_set_interlace_handling`.

## Done when

- `Png.Oracle.Vm` has the definitions of `checks/oracle/vm.lean`; every `#guard` of it holds.
- The program and trace formats are those of `docs/PLAN.md`, "The VM"; each setting cites the C function it mirrors.
- `projects/libpng/tools/check-task.sh oracle/vm` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Vm.lean`
- `projects/libpng/oracle/Png/Oracle/Vm/*`
- `projects/libpng/tests/Png/Test/OracleVm*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. The oracle is libpng's C mirrored in Lean: the same structure, state and order of checks, so that the two can be read side by side. It mirrors the progressive reader (`png_process_data`, `pngpread.c`) of the vendored libpng 1.6.59 in its default `pnglibconf.h` configuration (`projects/libpng/upstream`, documented in `projects/libpng/docs/surface-area/*.md`); say in the module doc which C functions it mirrors, cite their lines as `file.c:LINE` (read them first), and name Lean functions after the C ones without the `png_` prefix (`png_read_chunk_header` is `readChunkHeader`). It imports Lean core, `Std` and other `Png.Oracle` modules only: never `Png.Spec`, `Png.Decoder` or `Png.Proofs`. Write it to run (`ByteArray`, `Array`, `UInt32`, tail recursion); where the C code's result depends on zlib, take zlib as the `Png.Oracle.Zlib.Impl` parameter, never as a Lean reimplementation of DEFLATE.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh oracle/vm` must pass too: `checks/oracle/vm.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
