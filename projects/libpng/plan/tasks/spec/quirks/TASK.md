# Spec: the quirks, and the deviation ledger

Define, in `projects/libpng/spec/Png/Spec/Quirks.lean` (module `Png.Spec.Quirks`, importing nothing; it
declares in namespace `Png.Spec` as `STYLE.md` says), the structure of departures every other spec
module and the decoder take as an argument:

- `structure Quirks` with one `Bool` field per row of the table below, in that order, each with a
  doc string saying what libpng does when it is `true` (`deriving DecidableEq, Repr`);
- `Quirks.strict`, every field `false`: the standard, as a validating decoder
  (`png-3.md §15.3.1`, `png-3.md §15.3.3`) reads it, and `Quirks.libpng`, every field `true`: the
  progressive reader (`png_process_data`) of libpng 1.6.59 in its default configuration. Write them as
  `def strict : Quirks where` and `def libpng : Quirks where`, in `namespace Quirks`, one
  `field := value` line per field: `tools/check_deviations.py` reads them by that shape. Where the standard
  advises ("should") and libpng does as advised, `strict` follows the advice and there is no field:
  `png-3.md §11.2.3` says a decoder should ignore the unused trailing bytes at the end of the final IDAT chunk,
  and `strict` does.

And write `projects/libpng/docs/DEVIATIONS.md`: `## Ledger`, and under it one `### \`field\`` entry per field
(and no other `###` there) with the parts `tools/check_deviations.py` requires: `**C:**` with at least one
`file.c:LINE` citation, `**Rule:**` (the standard's rule, `png-3.md §<number>`), `**C behaviour:**`,
`**Classification:**` (exactly one of `benign_extension`, `spec_ambiguity`, `suspected_bug`) and `**Witness:**`
starting with the witness's name `wName`. The witnesses are fixed: `checks/spec/quirks.lean` defines them (a
datastream per field, checked against libpng 1.6.59 by the plan's author) and `checks/spec/decode.lean`
says what each decodes to. The table is the plan's seed, from `docs/surface-area/format.md` section 6
(departures 1, 2, 6-11, 13, 14, 20, 22, 23 and 24 of its list) and its sections 2.3 and 3.5 (the duplicate-chunk and
tRNS fields); `docs/PLAN.md` says where each of the 24 departures went. Read each C line yourself, correct
the citation or the classification where they are wrong,
and say so in your result's `debug`; the field names and witnesses stay.

| field | libpng (progressive reader) | C | proposed class | witness |
|---|---|---|---|---|
| `rejectReservedBit` | a chunk type with the reserved bit set is a fatal "bad header (invalid type)"; the standard says treat it as unknown (`png-3.md §13.5`) | `check_chunk_name` (`pngrutil.c:152-176`), `pngrutil.c:214-215` | `spec_ambiguity` | `wRejectReservedBit` |
| `skipTypeCheckAfterIdat` | `png_push_read_IDAT` reads the next header itself, so the type of the chunk after the last IDAT is never checked | `pngpread.c:412-418`, against `pngrutil.c:214-215` | `suspected_bug` | `wSkipTypeCheckAfterIdat` |
| `allowUnknownBeforeIhdr` | an unknown ancillary chunk before IHDR is accepted: the unknown-chunk branch precedes the "missing IHDR" test | `pngrutil.c:3132-3136`, `pngrutil.c:3142-3144` | `suspected_bug` | `wAllowUnknownBeforeIhdr` |
| `ignoreTrailingData` | nothing after IEND is read | `pngpread.c:133-137` (`PNG_READ_DONE_MODE` discards) | `benign_extension` | `wIgnoreTrailingData` |
| `ignoreIendData` | IEND with data is a benign error | `png_handle_IEND` (`pngrutil.c:1091-1105`) | `benign_extension` | `wIgnoreIendData` |
| `ignoreIendCrc` | a wrong IEND CRC is a warning | `pngrutil.c:1101`, `pngrutil.c:348` | `spec_ambiguity` (`png-3.md §13.1`) | `wIgnoreIendCrc` |
| `ignoreAncillaryCrc` | a wrong CRC in an ancillary chunk is a warning and the chunk is dropped | `png_crc_finish_critical` (`pngrutil.c:311-357`) | `spec_ambiguity` (`png-3.md §13.1`) | `wIgnoreAncillaryCrc` |
| `allowMisplacedAncillary` | an ancillary chunk out of place is a benign error and skipped | `png_handle_chunk` (`pngrutil.c:3147-3152`, `pngrutil.c:3210-3215`) | `benign_extension` | `wAllowMisplacedAncillary` |
| `allowDuplicateAncillary` | a repeated single-occurrence ancillary chunk is skipped | `pngrutil.c:3156-3161`, `pngrutil.c:3210-3215` | `benign_extension` | `wAllowDuplicateAncillary` |
| `ignoreLateIdat` | an IDAT after another chunk that follows the data is a benign error ("Too many IDATs found"), skipped; the info callback fires again | `png_push_read_chunk` (`pngpread.c:205-229`, `pngpread.c:269-279`) | `benign_extension` | `wIgnoreLateIdat` |
| `truncatePalette` | PLTE entries beyond 2^bit_depth in an indexed image are dropped silently | `png_handle_PLTE` (`pngrutil.c:1028-1041`) | `benign_extension` | `wTruncatePalette` |
| `ignorePlteInGrey` | PLTE in a grey or grey-alpha image is a benign error, ignored | `pngrutil.c:1005-1006`, `pngrutil.c:1074-1077` | `benign_extension` | `wIgnorePlteInGrey` |
| `ignoreInvalidPlteInRgb` | PLTE of a bad length in a truecolour image is a benign error, ignored | `pngrutil.c:1008-1009`, `pngrutil.c:1074-1077` | `spec_ambiguity` (`png-3.md §13.1`) | `wIgnoreInvalidPlteInRgb` |
| `useBadCrcPlteInRgb` | a PLTE with a wrong CRC in a truecolour image is used after a warning | `pngrutil.c:1048-1051` | `spec_ambiguity` | `wUseBadCrcPlteInRgb` |
| `ignoreInvalidTrns` | a tRNS of the wrong length or colour type is a benign error, ignored | `png_handle_tRNS` (`pngrutil.c:1695-1774`) | `benign_extension` | `wIgnoreInvalidTrns` |
| `keepUnmaskedTrns` | a tRNS grey or RGB sample above the bit depth is kept as it is, with a warning; the standard says mask it (`png-3.md §11.3.1.1`) | `png_set_tRNS` (`pngset.c:1240-1258`) | `suspected_bug` | `wKeepUnmaskedTrns` |
| `ignoreUnmaskedBkgd` | a bKGD grey or RGB sample above the bit depth (below 16) is a benign error and the chunk is dropped; the standard says mask the unused bits (`png-3.md §11.3.4.1`). The outcome shows it through PLTE: in a truecolour image libpng drops a PLTE that follows a bKGD it kept, and only one it kept | `png_handle_bKGD` (`pngrutil.c:1849-1874`), `pngrutil.c:1022-1024`, `pngrutil.c:3219-3222` | `suspected_bug` | `wIgnoreUnmaskedBkgd` |
| `allowExtraImageData` | decompressed data beyond the last row is a warning, dropped | `png_process_IDAT_data` (`pngpread.c:576-588`) | `benign_extension` | `wAllowExtraImageData` |
| `allowTrailingIdatData` | IDAT bytes after the end of the zlib stream are a warning, dropped, wherever they lie; the standard has a decoder ignore the unused bytes at the end of the *final* IDAT chunk (`png-3.md §11.2.3`), which `Quirks.strict` does, so this field is for the rest: unused bytes in an IDAT chunk that another IDAT follows | `pngpread.c:600-605` | `benign_extension` (`png-3.md §10.2`: the concatenated IDAT data is the zlib datastream; `§11.2.3` excuses only the final chunk's unused bytes) | `wAllowTrailingIdatData` |
| `ignoreZlibErrorAfterImage` | an inflate error after the last row (a wrong Adler-32 in a later IDAT, a bad block after the image's data) is the warning "Truncated compressed data in IDAT", and the image is kept | `png_process_IDAT_data` (`pngpread.c:544-555`) | `benign_extension` | `wIgnoreZlibErrorAfterImage` |
| `allowIndexBeyondPalette` | a palette index above the palette is not checked in the progressive reader; the standard calls it an error (`png-3.md §11.2.2`) and requires a viewer to show such a pixel as opaque black (`png-3.md §13.1`), and `Quirks.strict` takes the error, since the outcome holds the indexes and no displayed colours | `pngpread.c` has no palette check; the sequential reader reports only in `png_read_end` (`pngread.c:695-700`) | `spec_ambiguity` | `wAllowIndexBeyondPalette` |

Every field is a leniency or a strictness of the *progressive reader*; `Quirks.libpng` says nothing about
the sequential reader (`png_read_info`), which differs (for instance: it checks the type of the chunk
after the last IDAT, and a stream that ends early is fatal). Say so in the module doc. Settings that are
an application's choice rather than libpng's behaviour (`png_set_user_limits`, `png_set_crc_action`,
`png_permit_mng_features`, `png_set_benign_errors`) are not fields: `docs/PLAN.md` ("Where the departures
go") lists them.

## Done when

- `Png.Spec.Quirks` exists with exactly the 21 fields of `checks/spec/quirks.lean`, `Quirks.strict` and `Quirks.libpng`.
- `docs/DEVIATIONS.md` has one complete entry per field; `python3 projects/libpng/tools/check_deviations.py` prints `ok (21 quirks, 21 ledger entries)`.
- Every C citation in the ledger was read, names the function it cites where it names one, and passes `tools/check_citations.py`.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Quirks.lean`
- `projects/libpng/docs/DEVIATIONS.md`
- `projects/libpng/tests/Png/Test/SpecQuirks*.lean`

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

`projects/libpng/tools/check-task.sh spec/quirks` must pass too: `checks/spec/quirks.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
