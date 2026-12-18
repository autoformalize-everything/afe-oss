/-!
# PNG: libpng's departures from the standard

`Png.Spec.Quirks` is the structure of departures that every other `Png.Spec` module and the decoder
take as an argument: one `Bool` per place where libpng's reading of a datastream differs from the
standard's (`standard/png-3.md`, the W3C Third Edition), 21 in all, in the order of the ledger
`docs/DEVIATIONS.md`, which has one entry per field (the C lines, the rule of the standard, the
class of the departure and a witness datastream, from `checks/spec/quirks.lean`). `true` is what
libpng does and `false` what the standard says.

* `Quirks.strict`, every field `false`: the standard, as a validating decoder reads it
  (`png-3.md §15.3.1`, `png-3.md §15.3.3`).
* `Quirks.libpng`, every field `true`: libpng 1.6.59's progressive reader in its default
  configuration (`scripts/pnglibconf.h.prebuilt`).

## Which reader

Every field is a leniency or a strictness of the *progressive* reader: `png_process_data`
(`pngpread.c:50-62`), the `png_push_*` functions it drives, and the chunk handlers of `pngrutil.c`
they call, fed the whole datastream in one call, with the default configuration, in which a benign
error is a warning (`pngread.c:61-62`). `Quirks.libpng` says nothing about the sequential reader
(`png_read_info`, `png_read_row`, `png_read_end`), which differs. For instance, it checks the type
of the chunk after the last IDAT (`png_read_chunk_header`, called at `pngrutil.c:4205` and at
`pngread.c:704`), it reports a palette index beyond the palette in `png_read_end`
(`pngread.c:695-700`), and with the default read function a datastream that ends early is the fatal
"Read Error" (`pngrio.c:59-62`). A sequential column would be a second value of `Quirks`
(`Quirks.libpngSequential`), not a second spec (`docs/PLAN.md` section 5).

## What is not a field

* A setting that is the application's choice, not libpng's behaviour: `png_set_user_limits`
  (`pngset.c:1869`), `png_set_crc_action` (`pngrtran.c:41`), `png_permit_mng_features`
  (`pngset.c:1557`) and `png_set_benign_errors` (`pngset.c:1926`). `docs/PLAN.md` says where
  they go: section 6 says which departures of `docs/surface-area/format.md` section 6 are such
  settings (and where each of the others went: a field, a rule of the reference application, or
  neither), and section 7 has the VM instructions that make three of the calls (`SETCRC`,
  `SETBENIGN`, `SETLIMITS`).
* A place where libpng does what the standard advises ("should"): `Quirks.strict` follows the
  advice, and there is no field. `png-3.md §11.2.3` says a decoder should ignore the unused
  trailing bytes at the end of the final IDAT chunk, and `strict` does; `allowTrailingIdatData` is
  for the unused bytes of an IDAT chunk that another IDAT follows.
* A place where libpng and `Quirks.strict` give the same outcome: the fatal error of an empty PLTE
  chunk in an indexed or truecolour image (`png_set_PLTE`, `pngset.c:777-785`; in a greyscale
  image every PLTE is `ignorePlteInGrey`'s), of a wrong CRC in IHDR or IDAT, and of a chunk length
  above 2^31-1 (`png_get_uint_31`, `pngrutil.c:45-46`); an inflate error met by the call that
  would deliver the last row, such as a wrong Adler-32 right after the image data in the same IDAT
  chunk, which loses that row (see `ignoreZlibErrorAfterImage`).

## Choices

* The fields are independent `Bool`s, not a set or an enumeration: a statement for "every `Quirks`"
  then covers every subset of the departures, and each witness is decoded with only its own field
  off. The fields have no defaults, so a new one cannot be forgotten in `strict` and `libpng`.
* Where two fields bear on the same chunk, libpng's order of checks decides, and the field doc
  strings follow it, except for the order of the CRC, place, repeat and content checks of one chunk:
  the standard leaves that open, so `Png.Spec.Sequence.effective` takes it as a
  `Png.Spec.Sequence.CheckOrder`, and libpng's is `CheckOrder.libpng` (`docs/DEVIATIONS.md`,
  "libpng's order of checks"). The type of a chunk is checked when its header is read, before
  anything else: with `rejectReservedBit` on, a chunk with the reserved bit set is rejected before
  IHDR too, whatever `allowUnknownBeforeIhdr` says, and with `skipTypeCheckAfterIdat` on, the chunk
  right after the IDAT chunks is never rejected for its type, whatever `rejectReservedBit` says.
  `ignoreUnmaskedBkgd` shows only through a PLTE that follows a bKGD in a truecolour image, which
  libpng drops after a bKGD it kept (that is `allowMisplacedAncillary` at work), and keeps after a
  bKGD it dropped.
* The module imports nothing, so that `Png.Decoder` may import it without Mathlib
  (`tools/check-sources.sh`).
-/

namespace Png.Spec

/-- libpng's departures from the standard, one flag per departure of its progressive reader
(`png_process_data`): `true` is what libpng does and `false` what the standard says. See
`docs/DEVIATIONS.md` for each field's C lines, rule, class and witness. -/
structure Quirks where
  /-- A chunk type with the reserved bit set (a lower-case third letter) is the fatal error
  "bad header (invalid type)" (`check_chunk_name`, `pngrutil.c:152-177`; the call is at
  `pngrutil.c:214-215`), for an ancillary chunk too and before IHDR too: every chunk header but
  the one `skipTypeCheckAfterIdat` exempts. When `false`, it is an unknown chunk like any other
  (`png-3.md §13.5`, `png-3.md §15.3.3`). -/
  rejectReservedBit : Bool
  /-- The type of the first chunk after a run of IDAT chunks is not checked: `png_push_read_IDAT`
  reads that header itself (`pngpread.c:412-418`) and `png_push_read_chunk` does not read it again
  (`pngpread.c:194-199`), so `check_chunk_name` never sees it. A type that is not four letters, or
  has the reserved bit set, passes there: after the last IDAT chunk, and after a late IDAT chunk
  (`ignoreLateIdat`), which puts the reader back in IDAT mode. When `false`, every type is four
  letters (`png-3.md §5.3`). -/
  skipTypeCheckAfterIdat : Bool
  /-- An unknown ancillary chunk before IHDR is skipped: `png_handle_chunk` sends it to
  `png_handle_unknown` before it tests for the IHDR (`pngrutil.c:3132-3144`). The APNG chunks
  acTL, fcTL and fdAT count as unknown there, libpng having no handler for them
  (`pngrutil.c:2980-2982`). When `false`, IHDR is the first chunk (`png-3.md §11.2.1`). A known
  chunk, or an unknown critical one, before IHDR is fatal either way. -/
  allowUnknownBeforeIhdr : Bool
  /-- Nothing after the IEND chunk is read: the reader enters its done mode and discards the rest of
  the input (`pngpread.c:254`, `pngpread.c:133-137`). When `false`, IEND is the last thing in the
  datastream (`png-3.md §15.3.1`). -/
  ignoreTrailingData : Bool
  /-- An IEND chunk with data is the benign error "invalid" (a warning), and is still IEND
  (`png_handle_IEND`, `pngrutil.c:1091-1105`). When `false`, its data field is empty
  (`png-3.md §11.2.4`). -/
  ignoreIendData : Bool
  /-- A wrong CRC on IEND is the warning "CRC error", and IEND is accepted (`pngrutil.c:1101`,
  `pngrutil.c:348`). When `false`, it is an error, as `png-3.md §13.1` allows. -/
  ignoreIendCrc : Bool
  /-- A wrong CRC in an ancillary chunk is the warning "CRC error", and the chunk is dropped as if
  it were absent (`png_crc_finish_critical`, `pngrutil.c:311-357`): a later copy of it is no
  duplicate, and a PLTE after a dropped tRNS or bKGD stays (`pngrutil.c:3219-3222`). When `false`,
  it is an error, as `png-3.md §13.1` allows. A wrong CRC in IHDR, in IDAT or in the PLTE of an
  indexed image is fatal either way. -/
  ignoreAncillaryCrc : Bool
  /-- An ancillary chunk out of place is the benign error "out of place", and the chunk is
  skipped: gAMA after IDAT (`png_handle_chunk`, `pngrutil.c:3147-3152`, `pngrutil.c:3207-3216`),
  tRNS or bKGD before the PLTE of an indexed image (`pngrutil.c:1738-1743`,
  `pngrutil.c:1791-1796`). So is a PLTE after the IDAT chunks in an image that is not indexed
  (`pngrutil.c:1002-1003`), and a PLTE after a tRNS or bKGD that libpng kept in a truecolour image
  (`pngrutil.c:1022-1024`): the misplaced chunk stays and the PLTE goes. An eXIf after the IDAT
  chunks is read without a message (its row has no `pos_before`, `pngrutil.c:3066`). When `false`,
  each is an error (`png-3.md §5.6`). -/
  allowMisplacedAncillary : Bool
  /-- An ancillary chunk that may occur only once and occurs again is the benign error "duplicate",
  and the repeat is skipped, the first copy libpng kept staying (`png_handle_chunk`,
  `pngrutil.c:3157-3161`, `pngrutil.c:3207-3216`). So is a PLTE after one libpng kept, in a
  truecolour image (`pngrutil.c:999-1000`, `pngrutil.c:1074-1077`). When `false`, it is an error
  (`png-3.md §5.6`, `png-3.md §13.1`). -/
  allowDuplicateAncillary : Bool
  /-- An IDAT chunk that comes after a chunk of another type (the zlib stream having ended) is the
  benign error "Too many IDATs found", its data is dropped, and the info callback runs again
  (`png_push_read_chunk`, `pngpread.c:205-229`, `pngpread.c:269-279`). When `false`, the IDAT chunks
  are consecutive (`png-3.md §11.2.3`). -/
  ignoreLateIdat : Bool
  /-- The PLTE chunk of an indexed image with more entries than `2 ^ bit_depth` (and at most 256)
  keeps its first `2 ^ bit_depth` entries, without a message (`png_handle_PLTE`,
  `pngrutil.c:1028-1041`). When `false`, there are at most `2 ^ bit_depth` entries
  (`png-3.md §11.2.2`). -/
  truncatePalette : Bool
  /-- A PLTE chunk in a greyscale or greyscale-with-alpha image, of any length (an empty one too),
  is the benign error "ignored in grayscale PNG", and is ignored (`pngrutil.c:1005-1006`,
  `pngrutil.c:1074-1077`). When `false`, it must not appear there (`png-3.md §11.2.2`). -/
  ignorePlteInGrey : Bool
  /-- A PLTE chunk of a truecolour image whose length is not a multiple of 3, or is above 768, is
  the benign error "invalid", and is ignored (`pngrutil.c:1008-1009`, `pngrutil.c:1074-1077`). An
  empty one passes that test and is the fatal "Invalid palette" either way (`png_set_PLTE`,
  `pngset.c:777-785`). When `false`, it is an error (`png-3.md §11.2.2`), though the standard lets
  a decoder ignore an invalid PLTE chunk in a truecolour image (`png-3.md §13.1`). -/
  ignoreInvalidPlteInRgb : Bool
  /-- A PLTE chunk with a wrong CRC in a truecolour image is used after the warning "CRC error":
  `png_handle_PLTE` ignores the result of the CRC check there (`pngrutil.c:1048-1051`). When
  `false`, it is an error, as `png-3.md §13.1` allows. In an indexed image it is fatal either
  way. -/
  useBadCrcPlteInRgb : Bool
  /-- A tRNS chunk of the wrong length for its colour type (in an indexed image: empty, or longer
  than the palette), or in an image with an alpha channel, is a benign error ("invalid", "invalid
  with alpha channel"), and is ignored (`png_handle_tRNS`, `pngrutil.c:1695-1774`); so is one above
  256 bytes, "too long" in `png_handle_chunk` (`pngrutil.c:3189-3194`). When `false`, it is an
  error (`png-3.md §11.3.1.1`). -/
  ignoreInvalidTrns : Bool
  /-- A tRNS grey or RGB sample with a bit set above the bit depth (below 16) is kept as it is, with
  the warning "tRNS chunk has out-of-range samples for bit_depth" (`png_set_tRNS`,
  `pngset.c:1240-1258`). When `false`, the unused high bits are masked to 0 before the value is used
  (`png-3.md §11.3.1.1`). -/
  keepUnmaskedTrns : Bool
  /-- A bKGD grey or RGB sample with a bit set above the bit depth (below 16) is the benign error
  "invalid gray level" or "invalid color", and the chunk is dropped (`png_handle_bKGD`,
  `pngrutil.c:1849-1874`); a PLTE after it in a truecolour image is then kept
  (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`). When `false`, the high bits are masked to 0
  and the chunk is kept (`png-3.md §11.3.4.1`). -/
  ignoreUnmaskedBkgd : Bool
  /-- Decompressed data beyond the last row is the warning "Extra compressed data in IDAT", and is
  dropped (`png_process_IDAT_data`, `pngpread.c:576-588`). When `false`, the zlib stream
  decompresses to exactly the filtered rows (`png-3.md §10.2`). -/
  allowExtraImageData : Bool
  /-- IDAT bytes after the end of the zlib stream are the warning "Extra compression data in IDAT",
  and are dropped, in whichever IDAT chunk they lie (`pngpread.c:600-605`). `Quirks.strict` already
  ignores the unused bytes at the end of the final IDAT chunk (`png-3.md §11.2.3`), also when that
  chunk holds nothing else; when `false`, the unused bytes of an IDAT chunk that another IDAT
  follows, even an empty one, are an error (`png-3.md §10.2`). -/
  allowTrailingIdatData : Bool
  /-- An inflate error after the last row (a wrong Adler-32 in a later IDAT, a bad block after the
  image's data) is the warning "Truncated compressed data in IDAT", and the image is kept
  (`png_process_IDAT_data`, `pngpread.c:544-555`). When `false`, the zlib stream is valid
  (`png-3.md §10.1`). An error met by the inflate call that would deliver the last row loses that
  row, the error test coming first (`pngpread.c:544-567`): an error under every `Quirks`. -/
  ignoreZlibErrorAfterImage : Bool
  /-- A palette index at or above the number of palette entries is not an error: the progressive
  reader runs the index check only when the application set a transformation (`pngpread.c:637-639`,
  `pngrtran.c:5115-5120`) and never reports it (the sequential reader does, in `png_read_end`,
  `pngread.c:695-700`), and the pixel keeps its index. When `false`, it is an error
  (`png-3.md §11.2.2`); the standard also has a viewer show such a pixel as opaque black
  (`png-3.md §13.1`), but the outcome holds indexes and no displayed colours. -/
  allowIndexBeyondPalette : Bool
  deriving DecidableEq, Repr

namespace Quirks

/-- The standard, as a validating decoder reads it (`png-3.md §15.3.1`, `png-3.md §15.3.3`): no
departure. Where the standard only advises and libpng does as advised, this follows the advice
(`png-3.md §11.2.3`: unused trailing bytes at the end of the final IDAT chunk are ignored). -/
def strict : Quirks where
  rejectReservedBit := false
  skipTypeCheckAfterIdat := false
  allowUnknownBeforeIhdr := false
  ignoreTrailingData := false
  ignoreIendData := false
  ignoreIendCrc := false
  ignoreAncillaryCrc := false
  allowMisplacedAncillary := false
  allowDuplicateAncillary := false
  ignoreLateIdat := false
  truncatePalette := false
  ignorePlteInGrey := false
  ignoreInvalidPlteInRgb := false
  useBadCrcPlteInRgb := false
  ignoreInvalidTrns := false
  keepUnmaskedTrns := false
  ignoreUnmaskedBkgd := false
  allowExtraImageData := false
  allowTrailingIdatData := false
  ignoreZlibErrorAfterImage := false
  allowIndexBeyondPalette := false

/-- The progressive reader (`png_process_data`) of libpng 1.6.59 in its default configuration: every
departure. -/
def libpng : Quirks where
  rejectReservedBit := true
  skipTypeCheckAfterIdat := true
  allowUnknownBeforeIhdr := true
  ignoreTrailingData := true
  ignoreIendData := true
  ignoreIendCrc := true
  ignoreAncillaryCrc := true
  allowMisplacedAncillary := true
  allowDuplicateAncillary := true
  ignoreLateIdat := true
  truncatePalette := true
  ignorePlteInGrey := true
  ignoreInvalidPlteInRgb := true
  useBadCrcPlteInRgb := true
  ignoreInvalidTrns := true
  keepUnmaskedTrns := true
  ignoreUnmaskedBkgd := true
  allowExtraImageData := true
  allowTrailingIdatData := true
  ignoreZlibErrorAfterImage := true
  allowIndexBeyondPalette := true

end Quirks

end Png.Spec
