# Fuzz: the seed corpus and its generator

Write `projects/libpng/fuzz/make_seeds.py` (Python 3 standard library only: `zlib`, `struct`; run as `python3`, no
packages) and the files it writes to `projects/libpng/fuzz/seeds/png/` (committed; `fuzz/corpus/*/` other than
`corpus/seed/` is ignored by git, which is why they are not there). `fuzz/corpus/seed/` already holds the 191
PNG files of `upstream` (`fuzz/oss-fuzz.md`); the generated seeds cover what those do not, and the whole set
is what the `read` and `decoder` campaigns start from (`plan/fuzz.toml`). The script is deterministic
(`--check` regenerates in memory and fails if a committed file differs, or is missing, or is extra: that is the
task's `verify`), and each seed is named after what it is, `kind-detail.png`, at most 4 kB:

- every valid combination of colour type and bit depth (`png-3.md §11.2.1`, Table 12: 0 with 1, 2, 4, 8, 16; 2 with
  8, 16; 3 with 1, 2, 4, 8; 4 and 6 with 8, 16), non-interlaced and interlaced, at sizes 1x1, 3x5 and 17x9 (widths
  and heights for which some Adam7 passes are empty), zlib-compressed (levels 0, 1, 9; strategies
  `Z_DEFAULT_STRATEGY`, `Z_FILTERED`, `Z_HUFFMAN_ONLY`, `Z_RLE`, `Z_FIXED`), with every filter type 0 to 4 in some row;
- palette images with PLTE shorter than `2^bitDepth`, with tRNS, with bKGD, with a PLTE in an RGB image;
  grey and RGB images with tRNS and bKGD; the ancillary chunks of `png-3.md §11.3` each once (gAMA, cHRM, sRGB, iCCP,
  sBIT, tEXt, zTXt, iTXt, hIST, pHYs, sPLT, tIME, eXIf, cICP, mDCV, cLLI) and an APNG (`acTL`, `fcTL`, `fdAT`);
- the same image with its IDAT split in one chunk, in many, in empty chunks between others, with ancillary
  chunks between IDATs (`png-3.md §5.6`), unused bytes after the end of the zlib stream (at the end of the final
  IDAT, which `png-3.md §11.2.3` says a decoder should ignore; in an IDAT that another follows; in an IDAT of
  their own at the end), and trailing bytes after `IEND`;
- the 21 quirk witnesses of `checks/spec/quirks.lean`, as `witness-<field>.png`, each as is and each with the
  flag-off variant of its chunks fixed where that makes a valid file (the script reads the witnesses'
  bytes from `checks/spec/quirks.lean`: `def w<Name> : List UInt8 :=` followed by a list literal);
- broken ones: every prefix of a small valid file at each chunk boundary and inside the IHDR, a wrong signature,
  a wrong CRC in IHDR, PLTE, IDAT and an ancillary chunk, an IHDR with each field invalid in turn
  (`png-3.md §11.2.1`) and with a width or height of 0, 1,000,001 and 2^31 - 1, a first chunk that is not IHDR, a
  duplicate IHDR, an IDAT before PLTE, a wrong zlib header, a wrong Adler-32, a stored block with a wrong `NLEN`,
  more image data than the image holds, and less.

The files are small on purpose: libFuzzer mutates them, it does not need big ones.

## Done when

- `python3 projects/libpng/fuzz/make_seeds.py --check` passes: the committed `fuzz/seeds/png/` is what the script writes, all files at most 4 kB.
- The seeds include the 15 valid colour type and depth combinations in both interlace modes, the ancillary chunks, an APNG and the 21 witnesses; `README`-style header comment in the script lists the kinds with their counts.
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/make_seeds.py`
- `projects/libpng/fuzz/seeds/png/*`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. C code is built out of tree (`projects/libpng/fuzz/build/`, ignored by git); harnesses follow `projects/libpng/fuzz/README.md` (written by task `libpng/fuzz/ffi`): a harness is a file `fuzz/unit/NAME_diff.c` with its Lean module `fuzz/ffi/Png/Ffi/Unit/<Name>.lean`, and `build.sh` builds it by glob, so no shared file lists it. libpng is `projects/libpng/upstream` (libpng 1.6.59) in its default configuration, built with the portable C filters (no SIMD) and with sanitizers; cite it as `file.c:LINE` after reading the lines. The Lean side (`Png.Oracle`, `Png.Decoder`) is reached through `@[export]` functions; zlib (outside the formalization) through the shim of `fuzz/ffi`.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.
