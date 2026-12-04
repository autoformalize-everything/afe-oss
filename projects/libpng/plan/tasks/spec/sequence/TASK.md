# Spec: chunk ordering, multiplicity and the CRC policy

Define, in `projects/libpng/spec/Png/Spec/Sequence.lean` (module `Png.Spec.Sequence`), the rules that apply
to the *list* of chunks `Png.Spec.Chunk.parse` returns:

`effective (q : Quirks) (cs : List Chunk.Chunk) : Option (List Chunk.Chunk)`: the chunks that take part in
decoding, in order (a chunk the rules drop is absent, and `none` is a rejected datastream), such that
the result ends with IEND and has an IHDR, the first chunk that is not an unknown ancillary one (under
`Quirks.strict` there is none before it, so the result starts with IHDR; under `allowUnknownBeforeIhdr`
unknown ancillary chunks stay where they were, in front of it), has its IDAT chunks consecutive and at
least one of them, has at most one PLTE before the first IDAT (and one for every indexed image), and every
kept chunk is in a position the standard allows (the unknown ancillary chunks before IHDR are the
exception, under `allowUnknownBeforeIhdr`). The rules, from `png-3.md §5.6` (Table 7: for each chunk type,
before or after PLTE and IDAT, once or many; the markdown shows `[TABLE]` there, the rows are in `standard/png-3.html`, `id="table53"`,
and as libpng reads them in `docs/surface-area/format.md` section 2.3), `png-3.md §11.2.1`-`§11.2.4` and `png-3.md §13.1` (a wrong CRC,
multiple gAMA chunks, a missing PLTE before the first IDAT of an indexed image are errors):

- **CRC**: a chunk with `crcOk = false` is rejected, except under the quirks: an ancillary chunk is dropped
  (`ignoreAncillaryCrc`), IEND is kept (`ignoreIendCrc`), a PLTE in a colour type 2 or 6 image is kept
  (`useBadCrcPlteInRgb`); a wrong CRC in IHDR, IDAT or the PLTE of an indexed image is always rejected;
- **IHDR** first (`png-3.md §5.6`); with `allowUnknownBeforeIhdr` an unknown *ancillary* chunk before it is
  *kept*, in place (`effective .libpng [teSt, ihdr, idat, iend]` is that list, as `checks/spec/sequence.lean`
  has it: libpng's `png_handle_chunk` skips such a chunk before it tests for the IHDR, `pngrutil.c:3132-3144`),
  anything else before it is rejected: a known chunk ("missing IHDR", `pngrutil.c:3142-3144`; an IDAT has its
  own, "Missing IHDR before IDAT", `pngpread.c:212-213`) and a critical unknown one (`png_handle_unknown`,
  "unhandled critical chunk", `pngrutil.c:2964-2965`). So the IHDR is not always the head of the result, and
  `libpng/spec/decode` and `libpng/decoder/decode` find it by its type;
- **position and multiplicity** of every chunk of Table 7: out of place or repeated is rejected, or the
  later chunk dropped with `allowMisplacedAncillary` / `allowDuplicateAncillary` (ancillary chunks only: PLTE
  and IDAT misplaced or repeated are rejected in every mode, `pngrutil.c:3205-3216`; PLTE is critical by name,
  but libpng treats it as ancillary where the image does not need it, so a PLTE after IDAT or repeated
  in an image that is *not* indexed is dropped under `allowMisplacedAncillary` / `allowDuplicateAncillary`
  and fatal in an indexed one: `png_handle_PLTE`, `pngrutil.c:999-1003` and `pngrutil.c:1068-1077`); a tRNS
  before PLTE in an indexed image counts as misplaced;
- **PLTE after tRNS or bKGD** in a colour type 2 or 6 image. Positions are judged by chunk name, so
  `Quirks.strict` rejects it whatever the tRNS or bKGD holds. Under `allowMisplacedAncillary` the PLTE is
  dropped only when libpng's handler *accepted* the tRNS or bKGD before it. `png_has_chunk`
  (`pngrutil.c:1022-1024`) reads the set that `png_handle_chunk` adds a chunk to only when
  `handled >= handled_saved` (`pngrutil.c:3219-3222`; the order is `pngpriv.h:1788-1791`: error, discarded,
  saved, ok), and the handlers return `handled_error` for a bad CRC, a tRNS
  of the wrong length (`pngrutil.c:1722-1726`), any tRNS in colour type 6 (`pngrutil.c:1761-1762`), a bKGD
  of the wrong length (`pngrutil.c:1807-1812`) and a bKGD sample above the bit depth
  (`pngrutil.c:1849-1874`). So, after the CRC rule:
  - a tRNS counts when `Palette.trns q h [] data` is `keep` (the palette argument does not matter in
    colour types 2 and 6). A tRNS that does not count stays in the list, and `libpng/spec/decode` drops
    or rejects it;
  - a bKGD counts when `Palette.bkgd q h data` is `true` (`ignoreUnmaskedBkgd` decides the unmasked
    samples). A bKGD that does not count is dropped, here and wherever it is: its colour is not in v1's
    outcome;
- **IDAT**: a run of consecutive chunks; an IDAT after another chunk that came after the run is rejected, or
  dropped (with the chunk's data) under `ignoreLateIdat` (`pngpread.c:205-229`); an IDAT chunk with no data
  *between* two others is part of the run;
- **IEND**: with data, rejected, or accepted under `ignoreIendData`; its absence is `Chunk.parse`'s.

Unknown chunks (a name Table 7 does not list, and in v1 the APNG chunks `acTL`, `fcTL`, `fdAT`: `docs/PLAN.md`)
are kept if ancillary at any position, and reject the datastream if critical (the first letter upper
case, `png-3.md §13.5`). The content of the known ancillary chunks other than tRNS and bKGD is not
interpreted in v1: only their names, position, multiplicity and CRC. `h` above is `Header.parse` of the IHDR
data.

Define the placement table as data, one row per chunk type, with the section that gives it.

## Done when

- `Png.Spec.Sequence.effective` exists as in `checks/spec/sequence.lean`, with the placement table as data.
- `#guard`s show each rule in both directions on the chunk lists of the check (late IDAT, duplicate gAMA, gAMA after IDAT, bad CRCs by chunk kind, unknown chunks before IHDR, IEND with data, tRNS before PLTE, and a PLTE after a tRNS or bKGD that libpng accepted and after one it did not).
- `projects/libpng/tools/check-task.sh spec/sequence` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Sequence.lean`
- `projects/libpng/spec/Png/Spec/Sequence/*`
- `projects/libpng/tests/Png/Test/SpecSequence*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. What a PNG is and means is the standard's: `projects/libpng/standard/png-3.md` (W3C Third Edition, `projects/libpng/standard/README.md`); cite it as `png-3.md §<number>` after reading the section. Where libpng departs from it, that is a quirk (`Png.Spec.Quirks`), never a change to the spec for `Quirks.strict`. What libpng does is the vendored source's: the C sources in `projects/libpng/upstream` (libpng 1.6.59), documented in `projects/libpng/docs/surface-area/*.md`; cite them as `file.c:LINE` or `file.c:FROM-TO`, and read the lines before you cite them. This module imports Mathlib and other `Png.Spec` modules only (`Spec/Quirks.lean` imports nothing).

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh spec/sequence` must pass too: `checks/spec/sequence.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
