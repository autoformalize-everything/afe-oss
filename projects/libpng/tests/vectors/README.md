# Golden vectors

libpng's recorded behaviour, checked on every `projects/libpng/tools/verify.sh` run (stage `test`,
`lake test`, the executable `libpng_tests` of `tests/Png/Tests.lean`) without C and without zlib.
A vector is an input and what libpng's reference application did with it; the runner gives the
input to the Lean side and compares the bytes.

## Formats

| Files | Input | Recording | Checked against |
|---|---|---|---|
| `NAME.png`, `NAME.out` | a PNG datastream | the canonical outcome bytes of libpng's reference application on the whole input (`fuzz/ffi/libpng_app.h`, `Png.Oracle.Outcome.encode`: `00` for an error, else `01`, the image), hex on one line | the oracle, `Png.Oracle.App.decodeAll Png.Oracle.Zlib.stored`, and the decoder, `Png.Decoder.Decode.decode Png.Decoder.Zlib.stored Png.Spec.Quirks.libpng`, each encoded with its `encode` |
| `NAME.vm`, `NAME.trace` | a harness input of `fuzz/unit/push_vm_diff.c`: one byte `n`, the `n` bytes of a program (`fuzz/vm/vm.h`), then the datastream | libpng's trace of the stateful run of that program (what the callbacks saw and the warnings and errors, in the format of `fuzz/vm/vm.h`), hex on one line | the oracle, `Png.Oracle.Vm.encodeTrace (filterWarnings (run stored (decodeProgram prog) data))` |

Every datastream uses stored zlib blocks only (`Png.Oracle.Zlib.stored` and
`Png.Decoder.Zlib.stored` run it). A vector that comes from a compressed PNG is its re-encoding
(`tests/tools/stored.py`): the IDAT data is decompressed with Python's `zlib` and written as stored
blocks with the right Adler-32 in one IDAT chunk at the place of the first, and every other chunk is
copied as it is, a wrong CRC included, since the damage is what some files are for. Its `.out` is
libpng's outcome *on the re-encoded file*, not on the original. A file that does not re-encode (no
IDAT chunk, a damaged zlib stream, a stream that does not end, a file that ends inside an IDAT
chunk) is not a vector.

The recordings are text, lower-case hex on one line with a final newline. `tests/tools/record.sh`
writes them; nothing else should. A program starts with no settings; the datastream is fed as
the program says and nothing more is fed when it ends. A `.vm` input is the program and the
datastream as the harness splits them, so `fuzz/build/push_vm_diff tests/vectors/NAME.vm` runs it
against the oracle with real zlib.

`lake test` runs the directory `tests/vectors` (the path is relative to the project, where
`lake test` runs); `lake exe libpng_tests DIR` runs another directory. The runner prints one `FAIL`
line per failing vector, then a summary (`libpng_tests: ok: 271 vectors (240 png, 31 vm): 271
passed, ...`), and exits non-zero if any failed, or a recording has no input, or the directory has
no vector. `pending/` is not entered.

## What is here

`tests/tools/import_vectors.py` writes the inputs (deterministic: the same repository gives the
same files; it writes no recording). Counts as of the import:

| Prefix | Count | Source and rule |
|---|---|---|
| `witness-` | 22 | The 21 quirk witnesses of `checks/spec/decode.lean`, named after their `Png.Spec.Quirks` field (`witness-ignoreIendCrc`), and `witness-unusedInFinalIdat` (not a departure: `png-3.md §11.2.3` tells a decoder to ignore the unused byte, and libpng does). Already stored-only: copied byte for byte. The outcomes are the libpng column of that file. |
| `image-` | 17 | The 2x2 grey image (`image-grey2x2`) and the interlaced 3x3 image of `checks/oracle/vm.lean`; the three IDAT streams of `checks/oracle/idat.lean` that end in a bad Adler-32 (`image-idat-badadler`), extra data after the stream (`-extra`) and more rows than the image has (`-more`); and the 2x2 image damaged in one way each (`image-damaged-*`: a signature, an IHDR and an IDAT CRC, a missing IEND and IDAT, a cut in the IHDR, a filter type, bit depth, width, missing PLTE, short data and bad zlib header). |
| `pngsuite-` | 27 | `upstream/contrib/pngsuite/*.png` (51 files): the ones that re-encode in at most 2048 bytes, all kept. Valid files only: the vendored directory is the 15 `bas*` files and the `ft*`/`ibas*`/`ift*` replacements (its `README`); the damaged `x*` files of the full PngSuite are not part of it. |
| `testpngs-` | 65 | `upstream/contrib/testpngs/*.png` (106 files), same rule, all kept. |
| `testpngs-badpal-` | 7 | `upstream/contrib/testpngs/badpal/*.png` (9 files), same rule, all kept. |
| `testpngs-crashers-` | 2 | `upstream/contrib/testpngs/crashers/*.png` (23 files), same rule, all kept: `badcrc` and `empty_ancillary_chunks`. The others have no IDAT chunk (`bad_iCCP` and the `huge_*_chunk` files), end inside one (`huge_IDAT`) or have a damaged zlib stream (`badadler`: its Adler-32 is wrong), so they do not re-encode. |
| `seed-` | 100 | `fuzz/corpus/seed/*.png` (191 files): 107 re-encode in at most 2048 bytes, and `import_vectors.py` keeps `SEED_LIMIT` = 100: first the ones whose re-encoding no other vector has (10: the PngSuite's `interlaced/` files, `VisualPng`), then the smallest re-encodings, and by name among equals. The seeds are mostly the files of the two collections above under another name (97 of the 107 re-encode to the same bytes as a `witness-`, `pngsuite-` or `testpngs-` vector), so these vectors repeat inputs: they are here because the seeds are the fuzzer's corpus. |
| `vm-` | 31 | `.vm` vectors. The chunking-dependent cases of `checks/oracle/idat.lean` and `checks/oracle/vm.lean`: a bad Adler-32 with the whole stream in one call (the last row is lost, with a checksum warning) and a byte at a time (the row is kept, another warning); extra data and more data than rows, both ways; the 2x2 image fed whole, a byte at a time, in the 10 bytes of the signature and header and the rest, in empty feeds; the interlaced 3x3 image with and without `png_set_interlace_handling`, whole and in pieces. Then settings: `png_set_benign_errors(0)`, the CRC actions on a critical and an ancillary chunk with a wrong CRC, user limits, and `RESUME` after an error. |
| `fuzz-` | 2 | Inputs of fuzz findings, named after the finding and added by its task. `fuzz-78d666c9dd11`: an interlaced 17x655369 1-bit grey image with an empty IDAT, on which the decoder's row-size sum overflowed the stack of `fuzz/build/decoder_diff`. The vector checks the outcome, not the stack depth: it passes under `lake test` without the fix too. `fuzz-f211f402ab4e`: a 3x524293 2-bit grey image with an empty IDAT, the same overflow on a non-interlaced image. It passes under `lake test` without the fix too, since the Lean runtime runs `main` on a thread with a larger stack; `LEAN_MAIN_USE_THREAD=0 lake test` under `ulimit -s 8192` runs it on the process's own, where it aborted without the fix. |

## Add a vector

1. Copy the input to `tests/vectors/NAME.png` (a datastream) or `NAME.vm` (a harness input: the
   failing input of a `push_vm_diff` crash is already one). Choose a name that says where it came
   from; a name is a file stem, without a dot.
2. If a `.png` is compressed, re-encode it: `python3 -I tests/tools/stored.py IN.png
   tests/vectors/NAME.png` (it fails, with the reason, on a file that does not re-encode). The
   `.out` must be libpng's outcome on the re-encoded file.
3. Record libpng's behaviour: `fuzz/build.sh` once, then `sh tests/tools/record.sh NAME`, which
   runs `fuzz/build/read_diff` and `fuzz/build/push_vm_diff` on the input with `AFE_FUZZ_DUMP` set and
   writes `NAME.out` and `NAME.trace`. `sh tests/tools/record.sh --check` records into a
   scratch file and compares: it must report no difference for every vector (it does not touch the
   files).
4. `lake test`: the vector must pass with the oracle and the decoder as they are. If it does not,
   that is a finding about a part; do not change the recording or the part (see Pending).

`tests/tools/import_vectors.py [DIR]` rewrites the inputs of the table above, and
`tests/tools/record.sh` with no argument every recording, so after a change of either, `git
status` shows what moved.

## Pending

A vector that fails with the oracle and the decoder as they are is a finding about one of them.
It moves to `tests/vectors/pending/` (`NAME.png` with `NAME.out`, or `NAME.vm` with `NAME.trace`;
the runner skips the directory; `lake exe libpng_tests tests/vectors/pending` runs it), and is
listed here with what differs; the task that fixes the part moves it back.

None: every vector passes.

## What the vectors do not cover

zlib's compressed blocks. The vectors use stored blocks, since the oracle and the decoder run on
abstract inflates and a real one is outside the formalization (`docs/PLAN.md`, section 4,
"zlib"): a compressed block is an error for `Png.Oracle.Zlib.stored`. So the vectors say nothing
about zlib's own behaviour (Huffman blocks, the window, what a call takes of its input and does
with a small output room beyond the stored-block corners), nor about libpng's messages that carry
zlib's text, and a file whose compressed form matters (a stream that is damaged only in a
compressed block, such as `badadler`'s) is not here. They do not cover other readers either:
libpng's sequential reader and the simplified API, and not the transformations (`png_set_*` of
`pngrtran.c`) beyond `png_set_interlace_handling`: the reference application and the VM decide
what is observed (`docs/PLAN.md`, section 3). Real zlib is run against the same bytes by the
fuzzers (`fuzz/README.md`), not by `lake test`.
