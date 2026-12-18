# Where libpng departs from the standard

The ledger of `Png.Spec.Quirks` (`spec/Png/Spec/Quirks.lean`): one entry for each of its 21 fields,
in the order of the structure. A field is `true` where libpng does what its entry says under **C
behaviour** and `false` where the standard's **Rule** is followed. `Quirks.libpng` sets every field
`true`, `Quirks.strict` every field `false`. `tools/check_deviations.py` checks that every field has
an entry with all its parts, and that every witness is one that `checks/spec/quirks.lean` decodes
with only its own field off.

## Reading an entry

* **C:** where libpng 1.6.59 (`upstream/`) does it, as `file.c:LINE`; every line was read.
* **Rule:** what the standard (`standard/png-3.md`, the W3C Third Edition) says, and so what
  `Quirks.strict` does.
* **C behaviour:** what libpng's progressive reader does with such a datastream, and what its
  application sees: the warning text, the error, whether the image is kept.
* **Classification:** one of three classes, below.
* **Witness:** the datastream of `checks/spec/quirks.lean` (its outcomes are in
  `checks/spec/decode.lean`) that shows the departure: libpng's outcome for it, and the standard's
  with only this field off.

**Which reader.** Every entry is about the *progressive* reader, `png_process_data`
(`pngpread.c:50-62`), given the whole datastream in one call, in libpng's default configuration, in
which a benign error is a warning (`pngread.c:61-62`). In an entry, a *warning* is a call of the
application's warning function that does not stop the reader, an *error* is `png_error` or
`png_chunk_error`, which does (no image), and a *benign error* (`png_benign_error`,
`png_chunk_benign_error`) is a warning here. The sequential reader (`png_read_info`) differs, and
`Quirks.libpng` says nothing about it (`spec/Png/Spec/Quirks.lean` says where).

**The witnesses.** Each was run through a `png_process_data` harness built from `upstream/` (zlib
1.2.13, default configuration, one call with the whole datastream, the rule of `docs/PLAN.md`
section 3: an image only if no error occurred, the info and end callbacks ran and every row
arrived); the warnings quoted below are what libpng printed.

**Classes.** The standard says in general that a decoder "has to determine whether a syntax error is
fatal (unrecoverable) or not" and that errors "that have little or no effect on the processing of
the image may be ignored" (`png-3.md §13.1`). That covers most of the entries and does not tell them
apart; the classes ask what the standard says about this very case.

* `benign_extension`: libpng accepts what the standard calls an error, or repairs it by dropping the
  offending data, usually with a warning, and nothing in the standard names this case as one a
  decoder may survive. A deliberate leniency, harmless to the image.
* `spec_ambiguity`: the standard names the case and leaves the decoder a choice, or two of its
  sentences pull apart. `png-3.md §13.1` names an invalid IEND chunk, an invalid PLTE chunk in a
  truecolour image, a CRC mismatch ("may be regarded as a fatal error") and an out-of-range palette
  index. `Quirks.strict` takes the strict reading, libpng the other.
* `suspected_bug`: libpng contradicts a conformance condition (`png-3.md §15.3.3`), a "must" or
  "shall" addressed to decoders, or what its own code says it intends. `Quirks.libpng` still
  reproduces it, so that the decoder can be compared with the oracle, and a person may want to
  report it upstream.

## Ledger

### `rejectReservedBit`

- **C:** `check_chunk_name` (`pngrutil.c:152-177`) clears bit 5 of the first, second and fourth
  byte of a chunk type before it tests that each byte is a letter, so the third byte, the reserved
  bit, has to be upper case (`pngrutil.c:157-161`); `png_read_chunk_header` rejects any other type
  with `png_chunk_error` "bad header (invalid type)" (`pngrutil.c:213-215`).
- **Rule:** `png-3.md §15.3.3` makes it a condition of a conforming decoder that "A chunk type in
  which the reserved bit is set is treated as an unknown chunk type" (item 7), and `png-3.md §13.5`
  says "Decoders should not flag an error if the reserved bit is set to 1, however, as some future
  version of the PNG specification could define a meaning for this bit". An unknown ancillary chunk
  "is never an error" (`png-3.md §13.1`), an unknown critical one is.
- **C behaviour:** a chunk whose type has the reserved bit set (a lower-case third letter) is fatal
  wherever its header goes through `png_read_chunk_header`, that is everywhere but right after the
  IDAT chunks (`skipTypeCheckAfterIdat`): the reader stops with "bad header (invalid type)" and
  there is no image, whether the chunk is ancillary or not, and before IHDR too (the header is read
  before `allowUnknownBeforeIhdr`'s test). With the bit clear the same name is an unknown chunk:
  skipped when ancillary, an error ("unhandled critical chunk") when critical.
- **Classification:** `suspected_bug`. The strictness is deliberate: the reserved byte is kept out
  of the case folding on purpose (`pngrutil.c:157-161`). And a datastream with the bit set does not
  conform: Table 6 of `png-3.md §5.4` says "If the reserved bit is 1, the datastream does not
  conform to this version of PNG" (the Markdown has `[TABLE]` there; `standard/png-3.html` has the
  table). But the standard does not leave the decoder a choice about such a datastream: item 7 of
  `png-3.md §15.3.3` is a conformance condition of decoders, and the "however" of `png-3.md §13.5`
  answers the objection that the datastream does not conform. libpng breaks a requirement on
  decoders, as with the "must mask" of `keepUnmaskedTrns` and `ignoreUnmaskedBkgd`; a person may
  want to report it.
- **Witness:** `wRejectReservedBit`: a 2x2 greyscale (8 bits) image with the ancillary chunk `tEst`
  (one data byte, reserved bit set) between IHDR and IDAT. libpng prints "tEst: bad header (invalid
  type)" and gives no image. With the field off the chunk is unknown, ancillary, and skipped, and
  the image decodes (samples 0x10 0x20 / 0x30 0x40).

### `skipTypeCheckAfterIdat`

- **C:** `png_push_read_IDAT` reads the length and the type of the next chunk itself
  (`pngpread.c:412-418`) and, when that chunk is not IDAT, only checks that the zlib stream has
  ended and switches to chunk mode (`pngpread.c:420-428`); `png_push_read_chunk` then finds
  `PNG_HAVE_CHUNK_HEADER` set and does not read a header again (`pngpread.c:194-199`).
  `check_chunk_name` (`pngrutil.c:152-177`) is called only by `png_read_chunk_header`
  (`pngrutil.c:214-215`), which the progressive reader calls only in `png_push_read_chunk`
  (`pngpread.c:197`), so it never sees this type.
- **Rule:** `png-3.md §5.3`: "Each byte of a chunk type is restricted to the hexadecimal values 41
  to 5A and 61 to 7A", the letters `A-Z` and `a-z`; `png-3.md §13.2`: the chunk type "can be checked
  for plausibility by seeing whether all four bytes are in the range codes 41-5A and 61-7A". A chunk
  whose type breaks that restriction is none "defined according to the rules for creating new chunk
  types" (`png-3.md §15.3.1`, item 7), and `Quirks.strict` rejects it.
- **C behaviour:** the type of the first chunk after the IDAT chunks is not checked: four bytes that
  are not letters (a digit, a control byte), or with the reserved bit set, pass. The chunk is then
  handled by its type like any other: an unknown ancillary chunk is skipped without a message, an
  unknown critical one is the error "unhandled critical chunk" (`pngrutil.c:2964-2966`). The chunk
  after a late IDAT chunk is not checked either: the late IDAT puts the reader back in IDAT mode
  (`ignoreLateIdat`, `pngpread.c:269-279`), and `png_push_read_IDAT` reads the next header. Every
  other chunk is checked. The sequential reader checks these chunks too (`png_read_chunk_header` at
  `pngread.c:704`).
- **Classification:** `suspected_bug`. The check is meant for every chunk: the code says "Check to
  see if chunk name is valid" (`pngrutil.c:213`), the sequential reader applies it here, and
  `png_push_read_IDAT` is a copy of the header code of `png_push_read_chunk` that the comment above
  it wants "commoned up" (`pngpread.c:411`), which lost the check.
- **Witness:** `wSkipTypeCheckAfterIdat`: IHDR (2x2 greyscale, 8 bits), IDAT, a chunk `te1t` without
  data (a digit in the type), IEND. libpng prints nothing and gives the image; with the field off
  the datastream is rejected.

### `allowUnknownBeforeIhdr`

- **C:** `png_handle_chunk` (`pngrutil.c:3132-3144`) sends a chunk that is not a known one, or is
  known but has no handler, to `png_handle_unknown` first (`pngrutil.c:3132-3137`), and tests for
  the IHDR only after that (`pngrutil.c:3142-3144`), though the comment above the second test says
  "the stream must start with IHDR and anything else causes libpng to give up immediately"
  (`pngrutil.c:3139-3141`). `png_push_read_chunk` hands every chunk but IDAT to `png_handle_chunk`
  (`pngpread.c:246`, `pngpread.c:252`, `pngpread.c:281-285`); IDAT before IHDR is "Missing IHDR
  before IDAT" (`pngpread.c:212-213`).
- **Rule:** `png-3.md §11.2.1`: "The IHDR chunk shall be the first chunk in the PNG datastream",
  and `png-3.md §15.3.1` (item 2): the datastream "contains as its first chunk, an IHDR chunk,
  immediately following the PNG signature".
- **C behaviour:** an unknown ancillary chunk before IHDR is skipped without a message, and the
  datastream is read as if it were not there. So are the APNG chunks `acTL`, `fcTL` and `fdAT`,
  which have no handler (`pngrutil.c:2980-2982`). An unknown critical chunk before IHDR is the
  error "unhandled critical chunk", and a known chunk (gAMA, say) is the error "missing IHDR". A
  type with the reserved bit set is rejected before any of this, when its header is read
  (`rejectReservedBit`).
- **Classification:** `suspected_bug`. The IHDR test is meant to be the first thing a chunk meets
  (`pngrutil.c:3139-3141`) and the unknown-chunk branch in front of it lets some chunks past it; the
  standard says "shall be the first chunk".
- **Witness:** `wAllowUnknownBeforeIhdr`: the ancillary chunk `teSt` (one data byte) directly after
  the signature, then a normal 2x2 greyscale image. libpng prints nothing and gives the image; with
  the field off the datastream is rejected.

### `ignoreTrailingData`

- **C:** after the IEND chunk, `png_push_read_chunk` sets `process_mode` to `PNG_READ_DONE_MODE`
  (`pngpread.c:249-256`); `png_process_some_data` then takes its `default` case, which empties the
  buffer (`pngpread.c:133-137`), and `png_process_data` returns when it is empty
  (`pngpread.c:58-61`).
- **Rule:** `png-3.md §15.3.1` (item 3): "No chunks or other content follow the IEND chunk";
  `png-3.md §11.2.4`: "The IEND chunk marks the end of the PNG datastream"; `png-3.md §5.6`
  (Table 7): IEND "shall be last".
- **C behaviour:** whatever follows IEND, a complete chunk, a bad one or any bytes, is dropped
  unread: no error, no warning.
- **Classification:** `benign_extension`. The image is complete at IEND, a decoder has no duty to
  read past it, and the bytes after it change nothing in the image.
- **Witness:** `wIgnoreTrailingData`: a complete datastream with four bytes (`junk`) after IEND.
  libpng prints nothing and gives the image; with the field off the datastream is rejected.

### `ignoreIendData`

- **C:** `png_handle_IEND` (`pngrutil.c:1091-1105`): a length that is not zero is the benign error
  "invalid" (`pngrutil.c:1098-1099`), the data is skipped with its CRC checked
  (`pngrutil.c:1101`), and the chunk is handled all the same (`pngrutil.c:1103`). The `read_chunks`
  row for IEND has no length limit, with the comment "Historically data was allowed in IEND"
  (`pngrutil.c:3056-3057`).
- **Rule:** `png-3.md §11.2.4`: "The chunk's data field is empty"; `png-3.md §13.1`: "most decoders
  can ignore an invalid IEND chunk".
- **C behaviour:** an IEND chunk with data is the warning "IEND: invalid", the data are skipped, and
  the chunk ends the datastream as usual (end callback, `png_process_data` done mode). The image is
  kept.
- **Classification:** `spec_ambiguity` (`png-3.md §13.1`). An IEND chunk with data is an invalid
  IEND chunk, which the standard says most decoders can ignore, and the code accepts it on purpose
  (`pngrutil.c:3057`). The same sentence of `png-3.md §13.1` lets a viewer ignore an invalid PLTE
  chunk in a truecolour image (`ignoreInvalidPlteInRgb`), and `ignoreIendCrc` rests on it too.
- **Witness:** `wIgnoreIendData`: IEND with one data byte. libpng prints "IEND: invalid" and gives
  the image; with the field off the datastream is rejected.

### `ignoreIendCrc`

- **C:** `png_handle_IEND` calls `png_crc_finish_critical` with `handle_as_ancillary` set
  (`pngrutil.c:1101`), so a wrong CRC takes the branch that only warns, "CRC error"
  (`pngrutil.c:345-348`, and not the `png_chunk_error` of `pngrutil.c:351`), and the handler does
  not look at the returned status (`pngrutil.c:1101-1103`).
- **Rule:** `png-3.md §13.1`: "A PNG signature mismatch, a CRC mismatch, or an unexpected
  end-of-stream indicates a corrupted datastream, and may be regarded as a fatal error", and "most
  decoders can ignore an invalid IEND chunk"; `png-3.md §5.3`: the CRC "can be used to check for
  corruption of the data".
- **C behaviour:** a wrong CRC on IEND is the warning "IEND: CRC error"; IEND is accepted, the end
  callback runs and the image is kept. (A wrong CRC in IHDR or IDAT is fatal, "CRC error", under
  both readings.)
- **Classification:** `spec_ambiguity` (`png-3.md §13.1`): the standard lets a decoder regard a CRC
  mismatch as fatal, and lets it ignore an invalid IEND.
- **Witness:** `wIgnoreIendCrc`: IEND with CRC 0. libpng prints "IEND: CRC error" and gives the
  image; with the field off the datastream is rejected.

### `ignoreAncillaryCrc`

- **C:** `png_crc_finish_critical` (`pngrutil.c:311-357`): for an ancillary chunk a wrong CRC is the
  warning "CRC error" (`pngrutil.c:345-348`), unless the application chose otherwise
  (`png_set_crc_action`, not a field), and the function returns 1; the handlers of the known
  ancillary chunks then return `handled_error` without using the chunk's data, as
  `png_handle_gAMA` (`pngrutil.c:1118-1119`) and `png_handle_bKGD` (`pngrutil.c:1816-1817`) do. A
  chunk that was dropped is not counted as seen (`pngrutil.c:3204-3223`).
- **Rule:** `png-3.md §13.1`: a CRC mismatch "indicates a corrupted datastream, and may be regarded
  as a fatal error. A decoder could try to salvage something from the datastream, but the extent of
  the damage will not be known"; `png-3.md §5.3`: the CRC "is always present".
- **C behaviour:** a wrong CRC in an ancillary chunk is the warning "<chunk>: CRC error", and the
  chunk is dropped as if it were absent. The image is kept. A wrong CRC in IHDR, IDAT or the PLTE of
  an indexed image is fatal; in IEND and in the PLTE of a truecolour image it is not
  (`ignoreIendCrc`, `useBadCrcPlteInRgb`).
- **Classification:** `spec_ambiguity` (`png-3.md §13.1`): the standard says "may".
- **Witness:** `wIgnoreAncillaryCrc`: a `tEXt` chunk ("k", 0, "v") with CRC 0 before the IDAT.
  libpng prints "tEXt: CRC error" and gives the image; with the field off the datastream is
  rejected.

### `allowMisplacedAncillary`

- **C:** `png_handle_chunk` (`pngrutil.c:3147-3152`): each known chunk has a `pos_before` and a
  `pos_after` state in `read_chunks` (`pngrutil.c:3014-3015`, `pngrutil.c:3050-3087`), and a chunk
  that arrives after a `pos_before` state was reached (tRNS, bKGD, pHYs after the IDAT; gAMA, cHRM,
  sRGB... after a PLTE that libpng kept, or after the IDAT) or before its `pos_after` state is "out
  of place". For an ancillary chunk that is a benign error and its data is skipped
  (`pngrutil.c:3207-3216`); for a critical one it is `png_chunk_error` (`pngrutil.c:3209-3210`).
  tRNS and bKGD of an indexed image look for the PLTE in their own handlers
  (`pngrutil.c:1738-1743`, `pngrutil.c:1791-1796`). A PLTE in an image that is not indexed is out
  of place when the IDAT chunks came first (`pngrutil.c:1002-1003`), or, in a truecolour image,
  when libpng kept a tRNS or bKGD (`pngrutil.c:1022-1024`; in a greyscale image the PLTE is
  "ignored in grayscale PNG" before that test, `ignorePlteInGrey`), and as it is optional there
  that too is a benign error (`pngrutil.c:1074-1077`).
- **Rule:** `png-3.md §5.6` (Table 7): gAMA, cHRM, sBIT, sRGB, iCCP... "before PLTE and IDAT"; tRNS,
  bKGD, hIST "after PLTE; before IDAT"; pHYs, sPLT, eXIf "before IDAT"; PLTE "before first IDAT";
  `png-3.md §15.3.1` (item 5): the chunks obey the ordering relationship.
- **C behaviour:** a misplaced ancillary chunk is the warning "<chunk>: out of place" and is
  skipped, and the image is kept; so is a PLTE after the IDAT chunks in an image that is not
  indexed, and a PLTE after a tRNS or bKGD that libpng kept in a truecolour image: there the chunk
  that came too early stays and the PLTE goes. In an indexed image a PLTE after the IDAT chunks is
  fatal, as a second PLTE ("duplicate"). The row for eXIf has no `pos_before` (`pngrutil.c:3066`),
  so an eXIf chunk after the IDAT chunks is not out of place at all: libpng reads it, without a
  message.
- **Classification:** `benign_extension`: a chunk in the wrong place is dropped, the image is
  unharmed, and the standard names no misplaced chunk as one a decoder can ignore.
- **Witness:** `wAllowMisplacedAncillary`: a gAMA chunk after the IDAT, before IEND. libpng prints
  "gAMA: out of place" and gives the image; with the field off the datastream is rejected.

### `allowDuplicateAncillary`

- **C:** `png_handle_chunk` (`pngrutil.c:3157-3161`): a chunk whose `multiple` bit is 0
  (`pngrutil.c:3019`) and that `png_file_has_chunk` says was seen is "duplicate"; for an ancillary
  chunk that is a benign error and the data is skipped (`pngrutil.c:3207-3216`), the first copy
  staying, since a chunk is counted as seen only if libpng kept it (`pngrutil.c:3204-3223`). A PLTE
  after one that libpng kept is "duplicate" in `png_handle_PLTE` (`pngrutil.c:999-1000`): fatal in
  an indexed image, a benign error in a truecolour one (`pngrutil.c:1068-1078`). In a greyscale
  image no PLTE is kept, and each is "ignored in grayscale PNG" (`ignorePlteInGrey`). A repeated
  IHDR is fatal ("out of place").
- **Rule:** `png-3.md §5.6` (Table 7): "Multiple allowed: No" for gAMA, cHRM, iCCP, sBIT, sRGB,
  bKGD, hIST, tRNS, pHYs, tIME... and for PLTE ("There shall not be more than one PLTE chunk",
  `png-3.md §11.2.2`); `png-3.md §13.1` lists "the presence of multiple gAMA chunks" among the
  syntax errors.
- **C behaviour:** the second copy of an ancillary chunk that may occur once is the warning
  "<chunk>: duplicate" and is skipped; the image is kept. The first copy stays.
- **Classification:** `benign_extension`: the repeat is dropped and the image is unharmed. The
  standard names multiple gAMA chunks (the witness's case) only as a syntax error, and says that a
  program that extracts the alpha channel "may consider the presence of two tRNS chunks to be a
  fatal error" (`png-3.md §13.1`); it names no repeated chunk as one a decoder can ignore, and
  keeping the first copy is libpng's own recovery.
- **Witness:** `wAllowDuplicateAncillary`: two gAMA chunks before the IDAT. libpng prints "gAMA:
  duplicate" and gives the image; with the field off the datastream is rejected.

### `ignoreLateIdat`

- **C:** `png_push_read_chunk` (`pngpread.c:205-229`): an IDAT chunk reaches it only when it is the
  first or follows a chunk of another type, since `png_push_read_IDAT` reads the IDAT chunks that
  follow an IDAT itself (`pngpread.c:412-431`). `PNG_AFTER_IDAT` is set once an IDAT chunk has been
  read (`pngpread.c:486-493`, and again for the chunk after it, `pngpread.c:232-238`), so an IDAT
  chunk that comes after a chunk of another type is the benign error "Too many IDATs found"
  (`pngpread.c:228-229`). It is then read as if it were the first: `png_push_have_info` runs the
  application's info callback again (`pngpread.c:269-279`), and the IDAT data goes to
  `png_process_IDAT_data`, which drops it because the zlib stream has ended (it must have:
  `png_push_read_IDAT` made "Not enough compressed data" an error otherwise, `pngpread.c:420-425`):
  "Extra compression data in IDAT" (`pngpread.c:600-605`).
- **Rule:** `png-3.md §11.2.3`: "There may be multiple IDAT chunks; if so, they shall appear
  consecutively with no other intervening chunks"; `png-3.md §5.6` (Table 7): "Multiple IDAT chunks
  shall be consecutive".
- **C behaviour:** an IDAT chunk after a chunk of another type is the warning "IDAT: Too many IDATs
  found", its data are dropped with the warning "Extra compression data in IDAT", the info callback
  runs a second time, and the image is kept.
- **Classification:** `benign_extension`: the late data is dropped and the image already complete.
- **Witness:** `wIgnoreLateIdat`: an IDAT chunk with the whole image, a tEXt chunk, an IDAT chunk
  with four bytes (`JUNK`), IEND. libpng prints "IDAT: Too many IDATs found" and "Extra compression
  data in IDAT", runs the info callback twice, and gives the image; with the field off the
  datastream is rejected.

### `truncatePalette`

- **C:** `png_handle_PLTE` (`pngrutil.c:1028-1041`): in an indexed image a PLTE of up to 256 entries
  keeps only its first `1 << bit_depth` (`pngrutil.c:1033-1041`); the others are read past with
  the CRC check (`pngrutil.c:1048-1051`) and the palette is stored (`pngrutil.c:1060-1064`). The
  comment says why: "we don't issue an error to preserve the behavior of previous libpng versions.
  We silently truncate the unused extra palette entries here" (`pngrutil.c:1028-1031`).
- **Rule:** `png-3.md §11.2.2`: "The number of palette entries shall not exceed the range that can
  be represented in the image bit depth (for example, 2⁴ = 16 for a bit depth of 4)".
- **C behaviour:** the extra entries are dropped without a message and the image decodes with the
  first `2 ^ bit_depth` entries. (In a PLTE of more than 256 entries, `png_handle_PLTE` says
  "invalid": fatal in an indexed image under both readings.)
- **Classification:** `benign_extension`: kept on purpose for older files, and the dropped entries
  cannot be used by a valid index.
- **Witness:** `wTruncatePalette`: a 2x1 indexed image of bit depth 1 whose PLTE has three entries
  (red, green, blue). libpng prints nothing, keeps red and green, and gives the image; with the
  field off the datastream is rejected.

### `ignorePlteInGrey`

- **C:** `png_handle_PLTE` (`pngrutil.c:1005-1006`): a colour type without the colour bit
  (greyscale and greyscale with alpha) gives "ignored in grayscale PNG"; as the image is not
  indexed, `pngrutil.c:1074-1077` makes that a benign error after reading the chunk's data past
  (with `png_crc_finish_critical`).
- **Rule:** `png-3.md §11.2.2`: the PLTE chunk "shall not appear for color types 0 and 4".
- **C behaviour:** a PLTE chunk in a greyscale or greyscale-with-alpha image, of any length (an
  empty one too), is the warning "PLTE: ignored in grayscale PNG"; it is skipped and the image is
  kept. A second one is the same warning again: the first was not kept, so it is no duplicate.
- **Classification:** `benign_extension`: the chunk has no meaning in such an image, and dropping it
  changes nothing in it.
- **Witness:** `wIgnorePlteInGrey`: a 2x2 greyscale image with a PLTE of three bytes. libpng prints
  "PLTE: ignored in grayscale PNG" and gives the image; with the field off the datastream is
  rejected.

### `ignoreInvalidPlteInRgb`

- **C:** `png_handle_PLTE` (`pngrutil.c:1008-1009`): a length above `3*PNG_MAX_PALETTE_LENGTH` or
  not a multiple of 3 is "invalid"; in an image that is not indexed that is a benign error and the
  chunk is skipped (`pngrutil.c:1074-1077`), in an indexed image `png_chunk_error`
  (`pngrutil.c:1068-1072`).
- **Rule:** `png-3.md §11.2.2`: "A chunk length not divisible by 3 is an error", "from 1 to 256
  palette entries"; `png-3.md §13.1`: "an image viewer cannot recover from an empty PLTE chunk in an
  indexed image but it can ignore an invalid PLTE chunk in a truecolor image".
- **C behaviour:** a PLTE chunk of a truecolour (or truecolour-with-alpha) image whose length is not
  a multiple of 3 or is above 768 is the warning "PLTE: invalid", skipped, and the image is kept.
  An empty PLTE passes that test, and in a truecolour image, as in an indexed one, it is the fatal
  "Invalid palette" of `png_set_PLTE` (`pngset.c:777-785`): an error under both readings, and no
  departure. (In a greyscale image an empty PLTE is "ignored in grayscale PNG", as any PLTE is:
  `ignorePlteInGrey`.)
- **Classification:** `spec_ambiguity` (`png-3.md §13.1`): the standard names this case, an invalid
  PLTE chunk in a truecolour image, as one a decoder can ignore.
- **Witness:** `wIgnoreInvalidPlteInRgb`: a 2x1 truecolour image (8 bits) with a PLTE of four bytes.
  libpng prints "PLTE: invalid" and gives the image; with the field off the datastream is rejected.

### `useBadCrcPlteInRgb`

- **C:** `png_handle_PLTE` reads the entries and calls `png_crc_finish_critical` with
  `handle_as_ancillary` set when the image is not indexed, and does not look at the status
  (`pngrutil.c:1048-1051`); the palette is stored all the same (`pngrutil.c:1060-1064`). The wrong
  CRC is only the warning (`pngrutil.c:345-348`). With `handle_as_ancillary` clear, in an indexed
  image, it is `png_chunk_error` (`pngrutil.c:350-351`).
- **Rule:** `png-3.md §13.1`: a CRC mismatch "may be regarded as a fatal error" and "a decoder could
  try to salvage something from the datastream", and a decoder "can ignore an invalid PLTE chunk in
  a truecolor image"; `png-3.md §11.2.2`: the PLTE of a truecolour image only "provides a suggested
  set of colors".
- **C behaviour:** a PLTE chunk with a wrong CRC in a truecolour image is the warning "PLTE: CRC
  error" and its entries are used all the same: the palette appears in the image. (An ancillary
  chunk with a wrong CRC is dropped instead: `ignoreAncillaryCrc`.)
- **Classification:** `spec_ambiguity` (`png-3.md §13.1`): the standard lets a decoder regard the
  CRC mismatch as fatal or salvage the datastream, and lets it ignore an invalid PLTE chunk in a
  truecolour image; libpng salvages the palette, with a warning.
- **Witness:** `wUseBadCrcPlteInRgb`: a 2x1 truecolour image with a one-entry PLTE (1, 2, 3) whose
  CRC is 0. libpng prints "PLTE: CRC error" and gives the image with the palette (1, 2, 3); with the
  field off the datastream is rejected.

### `ignoreInvalidTrns`

- **C:** `png_handle_tRNS` (`pngrutil.c:1695-1774`): a greyscale tRNS whose length is not 2
  (`pngrutil.c:1706-1711`), an RGB one whose length is not 6 (`pngrutil.c:1722-1727`), an indexed
  one that is empty or longer than the palette or 256 (`pngrutil.c:1745-1752`), and any tRNS in an
  image with an alpha channel (`pngrutil.c:1758-1763`) are each a benign error, and the chunk is
  dropped (`handled_error`). A tRNS above 256 bytes is "too long" the same way (`pngrutil.c:3058`,
  `pngrutil.c:3189-3194`).
- **Rule:** `png-3.md §11.3.1.1`: two bytes per sample for colour types 0 and 2 (six for the RGB
  triple), "The tRNS chunk shall not contain more alpha values than there are palette entries",
  "A tRNS chunk shall not appear for color types 4 and 6"; `png-3.md §13.2`: for "known-length
  chunks", "decoders should treat an unexpected chunk length as an error".
- **C behaviour:** a tRNS chunk of the wrong length for its colour type, or in a
  greyscale-with-alpha or truecolour-with-alpha image, is the warning "tRNS: invalid" (or "tRNS:
  invalid with alpha channel", or "tRNS: too long" above 256 bytes), the chunk is dropped, and the
  image is kept without that transparency.
- **Classification:** `benign_extension`: each case is a length, or a chunk where the standard says
  it shall not appear, not an unexpected value in a field. `png-3.md §13.2` lets a decoder ignore a
  whole ancillary chunk for "an unexpected value", but of a length it says only that it is an error,
  and no sentence names a tRNS of the wrong length, or one in an image with an alpha channel, as a
  case a decoder may survive. libpng drops the chunk and the image is unharmed.
- **Witness:** `wIgnoreInvalidTrns`: a 2x2 greyscale image (8 bits) with a tRNS of one byte (two are
  needed). libpng prints "tRNS: invalid" and gives the image; with the field off the datastream is
  rejected.

### `keepUnmaskedTrns`

- **C:** `png_handle_tRNS` stores the sample as it reads it, greyscale `png_get_uint_16(buf)`
  (`pngrutil.c:1715`) and RGB (`pngrutil.c:1731-1733`), and `png_set_tRNS` (`pngset.c:1240-1258`)
  only warns when a sample is above `(1 << bit_depth) - 1` for a bit depth below 16
  (`pngset.c:1243-1254`), and then keeps it as it is (`pngset.c:1258`).
- **Rule:** `png-3.md §11.3.1.1`: "If the image bit depth is less than 16, the least significant
  bits are used. Encoders should set the other bits to 0, and decoders must mask the other bits to 0
  before the value is used."
- **C behaviour:** a tRNS grey or RGB sample with a bit set above the bit depth is the warning "tRNS
  chunk has out-of-range samples for bit_depth", and the chunk is kept with the sample unmasked
  (0x0105 stays 0x0105 in an eight-bit image): that is the value `png_get_tRNS` gives the
  application, and the one the outcome holds. libpng's own expansion to an alpha channel compares
  only the low bits (`png_do_expand`, `pngrtran.c:4544`, `pngrtran.c:4632`, `pngrtran.c:4686-4688`),
  but nothing masks the stored value.
- **Classification:** `suspected_bug`: the standard says decoders "must mask", and libpng names the
  condition in a warning and does not mask the value it keeps.
- **Witness:** `wKeepUnmaskedTrns`: a 2x2 greyscale image (8 bits) with a tRNS grey sample 0x0105.
  libpng prints "tRNS chunk has out-of-range samples for bit_depth" and gives the image with the
  sample 0x0105 (261); with the field off the sample is masked to 0x0005. Both decode.

### `ignoreUnmaskedBkgd`

- **C:** `png_handle_bKGD` (`pngrutil.c:1849-1874`): at a bit depth of 8 or less a greyscale sample
  with a non-zero high byte, or a low byte not below `1 << bit_depth`, is the benign error "invalid
  gray level" (`pngrutil.c:1849-1856`), and an RGB sample with a non-zero high byte "invalid color"
  (`pngrutil.c:1867-1874`); the chunk is dropped (`handled_error`) and so not counted as seen
  (`pngrutil.c:3204-3223`). A PLTE is dropped after a tRNS or bKGD that was seen, in an image that
  is not indexed (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`).
- **Rule:** `png-3.md §11.3.4.1`: "If the image bit depth is less than 16, the least significant
  bits are used. Encoders should set the other bits to 0, and decoders must mask the other bits to 0
  before the value is used"; `png-3.md §5.6` (Table 7): bKGD "after PLTE; before IDAT".
- **C behaviour:** a bKGD grey or RGB sample with a bit set above the bit depth (below 16) is the
  warning "bKGD: invalid gray level" or "bKGD: invalid color", and the chunk is dropped, where the
  standard masks the sample and keeps the chunk. The colour of a bKGD is not in the outcome, but
  whether libpng kept it decides what happens to a PLTE after it in a truecolour image: dropped
  after a bKGD that was kept (`allowMisplacedAncillary`), kept after one that was dropped.
- **Classification:** `suspected_bug`: "decoders must mask", as for `keepUnmaskedTrns`.
- **Witness:** `wIgnoreUnmaskedBkgd`: a 2x1 truecolour image (8 bits) with a bKGD whose red sample
  is 0x0105, then a PLTE (1, 2, 3). libpng prints "bKGD: invalid color", drops the bKGD, keeps the
  PLTE, and gives the image with the palette (1, 2, 3); with the field off the bKGD is masked and
  kept, so the PLTE after it is dropped (`allowMisplacedAncillary` stays on) and the image has no
  palette. Both decode.

### `allowExtraImageData`

- **C:** `png_process_IDAT_data` (`pngpread.c:576-588`): when inflate has produced data and every
  row has been read already (`row_number >= num_rows` or `pass > 6`), the data is the warning "Extra
  compressed data in IDAT"; the stream is marked ended and the reader returns, dropping the data.
- **Rule:** `png-3.md §10.2`: "The concatenation of the contents of all the IDAT chunks makes up a
  zlib datastream. This datastream decompresses to filtered image data", and "The complete filtered
  PNG image is represented by a single zlib datastream"; output beyond the image's filtered rows is
  no part of it. `png-3.md §11.2.3` says the same of the IDAT chunks.
- **C behaviour:** a zlib stream that decompresses to more than the filtered rows is the warning
  "Extra compressed data in IDAT", the surplus is dropped, and the image is kept.
- **Classification:** `benign_extension`: the surplus is dropped and the image is complete.
- **Witness:** `wAllowExtraImageData`: a 2x2 greyscale image whose stored zlib block holds eight
  bytes where six are needed (two rows of a filter byte and two samples). libpng prints "Extra
  compressed data in IDAT" and gives the image; with the field off the datastream is rejected.

### `allowTrailingIdatData`

- **C:** `png_process_IDAT_data` (`pngpread.c:600-605`): input left over once the zlib stream has
  ended (the `while` loop stops at `PNG_FLAG_ZSTREAM_ENDED`, `pngpread.c:515-516`) is the warning
  "Extra compression data in IDAT", and it is dropped. This is so in whichever IDAT chunk the bytes
  lie, the final one or not.
- **Rule:** `png-3.md §10.2`: the concatenation of all the IDAT data is the zlib datastream;
  `png-3.md §11.2.3`: "Some images have unused trailing bytes at the end of the final IDAT chunk ...
  A decoder should ignore these trailing bytes." That excuses the final IDAT chunk only, and
  `Quirks.strict` ignores those bytes, also when the stream ends where the final chunk begins
  (`docs/PLAN.md` section 3: the chunk boundaries are arbitrary). They are no departure of libpng,
  which ignores them too, with the same warning. The unused bytes of an IDAT chunk that another
  IDAT follows, even an empty one, are not covered.
- **C behaviour:** bytes after the end of the zlib stream are the warning "Extra compression data in
  IDAT" and are dropped, in any IDAT chunk; the image is kept.
- **Classification:** `benign_extension` (`png-3.md §10.2`): the standard excuses the unused bytes
  of the final IDAT chunk and no others, and libpng drops them all alike, harmlessly.
- **Witness:** `wAllowTrailingIdatData`: IDAT 1 holds the zlib stream and one byte more, IDAT 2 one
  byte. libpng prints "Extra compression data in IDAT" twice and gives the image; with the field off
  the byte in IDAT 1 is an error (the one in IDAT 2 is ignored) and the datastream is rejected.

### `ignoreZlibErrorAfterImage`

- **C:** `png_process_IDAT_data` (`pngpread.c:544-555`): when inflate fails (anything but `Z_OK` and
  `Z_STREAM_END`) the stream is ended, and if every row has been read (`row_number >= num_rows` or
  `pass > 6`) the failure is only `png_warning` "Truncated compressed data in IDAT"
  (`pngpread.c:553-555`); before the last row it is the benign error "IDAT: ADLER32 checksum
  mismatch" for `Z_DATA_ERROR`, otherwise the error "Decompression error in IDAT"
  (`pngpread.c:557-563`).
- **Rule:** `png-3.md §10.1`: the datastream is a zlib stream, deflate blocks and then "a check
  value" of the uncompressed data (the Adler-32), a marker bit in the final block ending it; a
  stream whose check value is wrong, or whose blocks are bad, is not a valid one.
- **C behaviour:** a zlib error that comes after the last row (a wrong Adler-32 in a later IDAT, a
  bad block after the image's data) is the warning "Truncated compressed data in IDAT"; the image is
  kept and the end callback runs. An error met by the inflate call that would deliver the last row
  (a wrong Adler-32 right after the image data in the same IDAT chunk) loses that row, since the
  error test comes first (`pngpread.c:544-567`): libpng prints "IDAT: IDAT: ADLER32 checksum
  mismatch" (`png_benign_error` warns through `png_chunk_warning`, which puts the chunk name in
  front, `pngerror.c:313-315`), the application sees too few rows, and that is a rejection under
  both readings.
- **Classification:** `benign_extension`: the whole image has arrived when the error comes.
- **Witness:** `wIgnoreZlibErrorAfterImage`: IDAT 1 holds the image's stored zlib block, IDAT 2 only
  four bytes (`01 02 03 04`) where the Adler-32 belongs. libpng prints "Truncated compressed data in
  IDAT" and gives the image; with the field off the datastream is rejected.

### `allowIndexBeyondPalette`

- **C:** the progressive reader says nothing of a palette index at or above `num_palette`: its rows
  go through `png_do_read_transformations` only if the application set a transformation
  (`pngpread.c:637-639`), and the index check there (`pngrtran.c:5115-5120`) only records the
  largest index; the report, the benign error "Read palette index exceeding num_palette", is made by
  the sequential reader in `png_read_end` (`pngread.c:695-700`), and nothing in `pngpread.c` reads
  the recorded value. libpng's own comment says that it recovers by "filling any incomplete palette
  with zeros (opaque black)" and that it issues a benign error by default (`pngset.c:1950-1953`).
- **Rule:** `png-3.md §11.2.2`: with fewer palette entries than the bit depth allows, "any
  out-of-range pixel value found in the image data is an error"; `png-3.md §13.1`: "if out-of-range
  indexes are encountered ... Displaying the pixel as opaque black is one common error recovery
  tactic, and is now required by this specification".
- **C behaviour:** a pixel whose index is at or above the number of palette entries is no error and
  no warning: the pixel keeps its index and the image is kept. (`png_set_PLTE` allocates the
  palette zero-filled, 256 entries, `pngset.c:809-818`, so a transformation that expands the
  palette gets the entry 0, 0, 0 for such an index: the "opaque black" of the comment above.)
- **Classification:** `spec_ambiguity`: the same standard calls the pixel an error
  (`png-3.md §11.2.2`) and requires a viewer to show it as opaque black (`png-3.md §13.1`), so
  what a decoder does with the index is its choice. `Quirks.strict` takes the error, since the
  outcome holds indexes and no displayed colours.
- **Witness:** `wAllowIndexBeyondPalette`: a 2x1 indexed image (8 bits) with a two-entry PLTE and
  the pixel indexes 0 and 5. libpng prints nothing and gives the image with the indexes 0 and 5;
  with the field off the datastream is rejected.

## What is not a field

Where libpng and the standard agree, or where the departure is the application's choice, there is no
entry: the module doc of `spec/Png/Spec/Quirks.lean` lists them (`png_set_user_limits`,
`png_set_crc_action`, `png_permit_mng_features` and `png_set_benign_errors` are settings; an empty
PLTE in an indexed or truecolour image, a wrong CRC in IHDR or IDAT, a length above 2^31-1, a wrong
Adler-32 right after the image data in the same IDAT chunk and the unused trailing bytes of the
final IDAT chunk are handled alike), and `docs/PLAN.md` section 6 says where each departure of
`docs/surface-area/format.md` went.

## libpng's order of checks

Not a departure, so not a field: a choice the standard leaves open. A chunk can fail two checks at
once, and the standard says what each check does, not which one decides. The outcome differs when
two quirks treat the two failures differently (one drops the chunk, the other rejects the
datastream), so `Png.Spec.Sequence.effective` takes the order as a `CheckOrder` and allows each one;
the decoder follows libpng's, `CheckOrder.libpng`, and `libpng/proofs/sequence` and
`libpng/proofs/decode` compare it with the spec in that order.

- **The CRC last** (`crcFirst := false`). libpng tests the place and the repeat of a known chunk in
  `png_handle_chunk` (`pngrutil.c:3147-3152`, `pngrutil.c:3157-3161`) before its handler reads the
  CRC (`png_crc_finish`, `pngrutil.c:3214`); a PLTE handler judges the chunk first and reads the CRC
  on each path (`pngrutil.c:1049-1051` for one it keeps, `pngrutil.c:1076`, as an ancillary chunk's,
  for one it drops). So with `ignoreAncillaryCrc` on and `allowMisplacedAncillary` off, an sRGB
  after IDAT with a wrong CRC is an error, not dropped; with `ignorePlteInGrey` off, a PLTE with a
  wrong CRC in a greyscale image is an error; and a repeated PLTE with a wrong CRC in a truecolour
  image, with `useBadCrcPlteInRgb` and `allowDuplicateAncillary` on, is an error unless
  `ignoreAncillaryCrc` is on. IHDR, IDAT, IEND and unknown chunks have nothing else to fail first.
- **The length of a PLTE before "after tRNS or bKGD"** (`plteContentFirst := true`). In a colour
  type 2 or 6 image the length test (`pngrutil.c:1008-1009`) comes before the test for a tRNS or
  bKGD already read (`pngrutil.c:1022-1024`). An empty PLTE passes the length test and is refused
  only by `png_set_PLTE` (`pngset.c:777-785`), after the placement test, so it is dropped as late
  in every order; in a greyscale image the test of `pngrutil.c:1005-1006` comes first.

The witnesses are the guards of `tests/Png/Test/SpecSequence.lean` ("The order of the checks of one
chunk"), each with its outcome in every order, and `tests/Png/Test/DecoderSequence.lean` gives the
decoder's, libpng's. Every other pair of checks is in the same order in the spec and in libpng.
