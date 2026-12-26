# Plan: formalizing libpng in Lean

This is the plan for the libpng project's task tree (`projects/libpng/plan/`, which a person reviews and then copies to
afe-tasks `tasks/libpng/`, with `plan/fuzz.toml` as `tasks/libpng/fuzz.toml`). It says what v1 covers, the decisions
the tasks rest on, and for each of the 57 tasks (12 spec, 8 decoder, 15 oracle, 12 proofs, 9 fuzz, 1 tests) what it is and what it waits for. The tasks' own
texts (`plan/tasks/<id>/TASK.md`) say what each one writes; `checks/<id>.lean` fixes the names and types
every Lean task must provide, with examples measured on libpng 1.6.59; this document is what they cite for the
shared formats ("How the decoder and the oracle meet", "The reference application", "The VM").

## 1. Scope of v1

**In.** Reading a PNG datastream into the image it stands for, as libpng 1.6.59's *progressive reader*
(`png_process_data`) delivers it in its default configuration (`pnglibconf.h.prebuilt`: benign errors are warnings,
user limits 1,000,000 by 1,000,000, no transforms): the signature, the chunk layout and CRCs, IHDR, PLTE, tRNS, IDAT with
the five filters, all 15 valid colour type and bit depth combinations, Adam7 and non-interlaced images, IEND; the
ordering and multiplicity rules of the other chunks (`png-3.md §5.6`: names, positions, CRCs; their content is not
interpreted); unknown chunks; and where libpng departs from the standard, as data (`Png.Spec.Quirks`).

**Out, and said so in each module's doc:** writing PNG files (`docs/surface-area/write.md` documents the writer; v1 has no
task for it); the sequential reader (`png_read_row`, `png_read_image`) and the simplified API (section 5); read
transforms (`png_set_expand`, gamma, strip, pack, swap and the rest: v1's image is the file's samples as stored); the
content of ancillary chunks (gAMA, cHRM, iCCP, text chunks... and APNG's `acTL`/`fcTL`/`fdAT`, which are unknown
ancillary chunks to libpng and to v1); DEFLATE itself (section 4); big-endian and 32-bit hosts. `docs/DEVIATIONS.md`
(task `libpng/spec/quirks`) holds the ledger of the departures that *are* modelled.

## 2. The layers

| layer | module root | imports | role |
|---|---|---|---|
| spec | `Png.Spec` | Mathlib; `Png.Spec.Quirks` imports nothing | what a PNG means (`png-3.md`), with `Quirks` for libpng's departures |
| decoder | `Png.Decoder` | core, Std, `Png.Spec.Quirks` | a fast executable decoder written from the standard, `Quirks` as an argument |
| oracle | `Png.Oracle` | core, Std | libpng's progressive reader, mirrored in Lean: its state, its order of checks |
| proofs | `Png.Proofs` | all three, Mathlib | decoder = spec for every `Quirks`; facts about the oracle |
| fuzz | `fuzz/` (C, libFuzzer) | links libpng, zlib and the Lean libraries | libpng against oracle, oracle against decoder |
| tests | `tests/` | | `#guard` unit tests per module, golden vectors in `lake test` |

`Png.Spec.Quirks` is a structure of 21 `Bool` fields, one per departure, in `namespace Png.Spec` (`STYLE.md`'s one exception
to "a module declares in its own namespace"). `Quirks.strict` has every field false: the standard as a validating decoder
reads it. `Quirks.libpng` has every field true: the progressive reader. The spec and the decoder take a `Quirks`; the
oracle has no parameter for it, because it *is* the `libpng` column. Three claims tie the layers together, and each has its
own checker:

| claim | how it is established |
|---|---|
| decoder = spec, for every `Quirks`, `Inflate` and input | proved: `libpng/proofs/decode` (and the proofs it composes) |
| oracle = libpng 1.6.59 | fuzzed: `read-diff` (whole datastreams), `push-vm` (any chunking and settings), `unit-filter`, `unit-rows`, `unit-ihdr`; golden vectors in `lake test` |
| decoder with `Quirks.libpng` = oracle | fuzzed: `decoder-diff`; and each quirk has a witness, decoded both ways by `libpng/proofs/witnesses` |

Because the proof is for every `Quirks`, `Quirks.strict` is *the* standard-conforming decoder, not a test fixture: the
spec's strict decode is what a standards lawyer would accept, and the 21 witnesses are the datastreams on which the strict
and the libpng decoders differ one rule at a time.

### How the decoder and the oracle meet

All four implementations (spec, decoder, oracle, and the C reference application over libpng) end in the same *canonical
encoding* of what a decode produced, so that they are compared by `==` on bytes and not by a conversion function between
four copies of an `Image` type (`Png.Spec.Outcome`, `Png.Decoder.Outcome` and `Png.Oracle.Outcome` each have their own
`Image` and `encode`, since the decoder and the oracle import no spec module):

```
outcome   = 0x00                                    -- an error (the cause is never compared)
          | 0x01 width height bitDepth colorType interlaced palette trns samples
width, height = 4 bytes big-endian
bitDepth, colorType, interlaced = 1 byte each (interlaced is 0 or 1)
palette   = count (4 bytes BE) then count * (red green blue)      -- PLTE entries kept: none if absent or dropped
trns      = 0x00 | 0x01 length (4 bytes BE) bytes                 -- tRNS data as libpng's png_get_tRNS gives it:
                                                                      colour type 3: the alpha bytes; 0: gray as 2 bytes
                                                                      BE; 2: red, green, blue as 2 bytes BE each
samples   = width * height * channels samples, row by row, de-interlaced, each 2 bytes big-endian
```

The 2x2 grey image with samples 16, 32, 48, 64 is `01 00000002 00000002 08 00 00 00000000 00 0010 0020 0030 0040`
(25 bytes). `Option Image` is what the decoders and the oracle return; `none` is an error and encodes as `[0]`. Samples are the
file's, unscaled: a 1-bit sample is 0 or 1. The spec's entry point is `Png.Spec.Decode.decode (o : CheckOrder) (inflate : Inflate) (q : Quirks)
(bytes : List UInt8) : Option Image`, `o` the order of the checks of one chunk where the standard leaves it open
(`Png.Spec.Sequence.CheckOrder`); the decoder's is `Png.Decoder.Decode.decode` with the other arguments, in libpng's
order (`CheckOrder.libpng`), libpng's user
limits (`Limits`) built in, and `decodeWith (limits : Limits)` with the limits as an argument; the oracle's is
`Png.Oracle.App.decodeAll (I : Zlib.Impl) (input : ByteArray)`.

## 3. The reference application

libpng does not decode a PNG: it calls an application back. What "libpng's outcome" is, is therefore defined by one small
application, which exists twice: in C over the library (`fuzz/ffi/libpng_app.c`, task `libpng/fuzz/ffi`) and in Lean over the
oracle's events (`Png.Oracle.App.assemble`, task `libpng/oracle/app`). The two must agree on every input; that is what
`read-diff` fuzzes. The application:

1. creates a read struct and an info struct (default configuration, so benign errors are warnings: `pngread.c:61-62`), sets the
   progressive callbacks, and gives libpng the whole input in **one** `png_process_data` call. Errors `longjmp` to the
   application's `setjmp`; warnings are recorded and ignored;
2. in the *info* callback, the first time it is called: reads `png_get_IHDR` and calls `png_start_read_image` once (a second call
   is a hard `png_app_error`, so later info callbacks, which a late IDAT provokes, are ignored); it calls no `png_set_*`
   transform, so rows arrive as stored, pass by pass for an interlaced image;
3. in the *row* callback: a row with `new_row` NULL is ignored; otherwise its samples (1, 2, 4, 8 or 16 bits each, 16-bit
   big-endian) go to `(x, y)` of the image: `row_num` and the pixel's place in the pass for an interlaced image
   (`png-3.md §8.1`);
4. in the *end* callback: records `png_get_PLTE` (the palette) and `png_get_tRNS`, and that the end was reached;
5. the outcome is an image only if there was no error, the info callback ran, the end callback ran **and every row of the
   image arrived** (the height for a non-interlaced image, the sum of the rows of the non-empty passes otherwise); in every
   other case it is an error, `[0]`.

The last rule is the application's, not libpng's: libpng's progressive reader can finish without error having delivered fewer
rows (`docs/surface-area/format.md` §4.5 and departures 20-22) and the standard calls missing data an error (`png-3.md §13.1`).
Making it the application's rule is what lets the spec say "every `Quirks` rejects too little image data".

**The IDAT data, fed whole.** Even with the whole input in one call, what libpng makes of the zlib stream depends on where
the IDAT chunks end and on how zlib reads. `png_process_IDAT_data` (`pngpread.c:496-606`) calls `inflate` with room for what is
left of the current row, and once the last row is out it stops checking the stream. Measured on libpng 1.6.59 with the zlib
of the project image (1.2.13):

- the call that fills the last row and also meets an error (a wrong Adler-32 in the same IDAT, an invalid code) loses that
  row, because the error test comes first (`pngpread.c:544-567`): the application sees too few rows, an error;
- after the last row, an error is only the warning "Truncated compressed data in IDAT" (`pngpread.c:553-555`), more output
  is "Extra compressed data in IDAT" (`pngpread.c:576-588`), and IDAT bytes after the end of the stream, in whichever IDAT
  chunk they lie, are "Extra compression data in IDAT" (`pngpread.c:600-605`). Each time the image is delivered, so a wrong
  Adler-32 alone in a later IDAT, or a block of type 3 after the image's data, is an image;
- if the IDAT data runs out first, the next chunk is "Not enough compressed data" (`pngpread.c:420-425`), an error. zlib
  holds a literal or a back-reference it has decoded but has no room for. So a compressed stream with one literal too many
  and nothing after it is an error, and the same stream with one more IDAT byte after it is an image ("Extra compressed
  data"). A stored block's extra byte is not consumed, so libpng reads it on, and the image is kept.

The spec models this reading. `Png.Spec.Zlib.readImage` feeds the IDAT payloads to the abstract inflate call by call, as
libpng does with the whole input, and says what came after the last row. `Quirks.strict` is the standard: one zlib stream
that ends with exactly the image data (`png-3.md §10.1`, `png-3.md §10.2`), and what may follow it is `png-3.md §11.2.3`'s:
"Some images have unused trailing bytes at the end of the final IDAT chunk. ... A decoder should ignore these trailing
bytes." The standard says "should", and `Quirks.strict` follows the advice, as a validating decoder that takes the standard's
own recommendation: the bytes left after the stream's end are ignored when they all lie in the last IDAT chunk
(`After.unused`). That holds too when the stream ends where the last chunk begins and the chunk holds nothing else: the
chunk boundaries are arbitrary (`png-3.md §10.2`), and §11.2.3's reason, a whole buffer stored in place of its used part,
holds for a buffer with no used part. libpng does the same there, so it is no departure. What §11.2.3 does not cover (unused
bytes in an IDAT chunk that another one follows: `After.trailing`; an empty last chunk does not make the bytes before it the
last chunk's) `decompress` keeps only under `allowTrailingIdatData`, and the image after more output or an error under
`allowExtraImageData` or `ignoreZlibErrorAfterImage` (section 6, departures 20-22). libpng keeps the image in all of them. So
the spec and the decoder take the IDAT payloads, not their concatenation: which chunk the bytes lie in decides. Section 11 says
how the rule was tested against libpng.

**Chunking.** Fed in pieces, libpng depends on the pieces too (the numbers are in `checks/oracle/idat.lean` and
`checks/oracle/vm.lean`):

- a wrong Adler-32 in the IDAT that completes the image: fed whole, the last row is lost; fed a byte at a time, the call
  that fills the last row has not reached the Adler-32 yet, the row is delivered, and the error comes after it as
  "Truncated compressed data in IDAT" (the image is delivered);
- a late IDAT (departure 9) calls the info callback a second time, and "Extra compression data in IDAT" is warned once for each
  call of `png_process_IDAT_data` that sees bytes after the end of the zlib stream, so the number of those warnings is the number
  of pieces the bytes arrive in (one warning for a four-byte chunk fed whole, four fed byte by byte).

This is why the oracle has two entry points, one for the whole input (`decodeAll`, the column `Quirks.libpng` describes; what
`read-diff` and `decoder-diff` compare) and one for any chunking (`Png.Oracle.Vm.run`; `push-vm`). The spec models the whole
input only.

## 4. zlib

DEFLATE is outside v1. The decision, with the options weighed:

| option | what it costs | what it gives |
|---|---|---|
| (a) formalize DEFLATE: a Lean inflate, its spec, a proof | five to eight more tasks, hard ones (Huffman tables, the sliding window, a bit reader, a proof of agreement with a mathematical spec of RFC 1951), and the oracle would have to *mirror zlib's call-by-call behaviour* (how much input and output room each `inflate` call uses), which is what libpng's chunking-dependent corners depend on | end to end: a real PNG file decodes without C |
| (b) **abstract inflate** (chosen) | the theorems say "for every `Inflate`", and nothing about real zlib; tests use stored blocks; the fuzzers link the system zlib, which this repository does not vendor | the whole PNG layer (framing, filters, Adam7, palettes, quirks, libpng's state machine) formalized, proved and fuzzed in about a third of the work |
| (c) translate zlib's C | a second oracle the size of the first | none that (b) lacks for v1 |

How (b) shows in the code. The spec and the decoder take `Inflate`, a state and one call
(`step : State → List UInt8 → Nat → Inflated × State`: one `inflate(strm, Z_SYNC_FLUSH)` call with this input and this much
room, giving `out`, `used` and a `status` of `streamEnd`, `needMore` or `dataError`). They need the calls because what libpng
makes of the IDAT data depends on them (section 3): `readImage` makes libpng's calls (`pngpread.c:496-606`), and `decompress`
is the standard's one call on the whole stream or, under the three after-image quirks, libpng's reading.
`Png.Spec.Zlib.stored` and `Png.Decoder.Zlib.stored` are computable references for zlib streams made of stored blocks only
(anything else is `dataError`), with zlib's limits call by call: a stored byte is read only when there is room for it, and
headers and the trailer need none. The oracle takes `Png.Oracle.Zlib.Impl`, the same shape with `ByteArray`s, zlib's return
codes and messages, and a `reset` (`State`, `init`, `reset`, `inflate : State → ByteArray → Nat → Step × State`);
`Png.Oracle.Zlib.stored` is its stored-blocks reference. Real zlib comes in only through `fuzz/ffi` (`Png.Ffi.Zlib.real` for the
oracle and `Png.Ffi.Zlib.inflate` for the spec's and the decoder's `Inflate`, over one C shim), so no executable that
`lake test` runs needs it: the golden vectors are stored-block re-encodings of real PNG files.

The costs the reviewer should know: (1) the proofs assume nothing about zlib, so "decoder = spec" holds whatever the inflate;
(2) the fuzzers' value is bounded by the shim. The real zlib in the project image is 1.2.13, unvendored, and its call-by-call
behaviour (how much input a call takes, what it holds back when the room runs out) decides the corners of section 3, so a zlib
that buffered differently could move a datastream between "Extra compressed data" and "Not enough compressed data". Its error
*messages* do not reach the compared events: the IDAT path warns and fails with libpng's own fixed texts
(`pngpread.c:555-562`). zlib's text reaches only the warnings of the iCCP, zTXt and iTXt handlers, which the normalisation of
section 7 drops, and the error of a failed `png_inflate_claim` (`pngrutil.c:4684-4685`), which takes an allocation failure;
(3) DEFLATE can be added later as option (a) behind the same two interfaces, replacing the shim, without touching any
task of this plan.

## 5. Which reader

libpng has three ways in: the sequential reader (`png_read_info`, `png_read_row`), the simplified API
(`png_image_read...`, built on it) and the progressive reader (`png_process_data`, push mode). `docs/surface-area/read.md`
documents all three. The oracle mirrors the **progressive reader first**, for three reasons: it is the one that takes
*arbitrary chunking*, so one mirror serves both the whole-input comparison and the stateful (VM) one; its control flow is a
single state machine (`png_push_read_chunk`, `png_push_read_IDAT`, `png_process_IDAT_data`) driven by a buffer count, which
a total Lean function over `ByteArray`s mirrors directly; and the quirks it has that the sequential reader does not
(the unchecked chunk type after the last IDAT, late IDATs, silent truncation) are the interesting ones.

The **sequential reader follows**, not in v1: it shares `png_read_filter_row`, the row and pass geometry, the IHDR and PLTE
handlers and the zlib interface (the oracle modules `filter`, `rows`, `interlace`, `ihdr`, `plte-trns` are written so that a
sequential driver can call them), and differs in how the datastream is *fed* and in some flags: for instance
`PNG_HAVE_PNG_SIGNATURE` is set only by the sequential `png_read_sig` (`pngrutil.c:144`), so a filter-method warning of `png_check_IHDR`
appears in one reader and not the other (`png.c:2089-2110`), the sequential reader is fatal on invalid deflate data
(departure 22) and reports out-of-range palette indexes at `png_read_end` (departure 23) where the progressive reader says
nothing. The `Quirks` fields are the progressive reader's:
a sequential column would be a second `Quirks` value (`Quirks.libpngSequential`), not a second spec.

## 6. The 24 departures of `docs/surface-area/format.md` section 6

Each departure is a **Quirks field** (modelled: the spec and the decoder take it as data, `checks/spec/quirks.lean` has a
witness for it, `libpng/proofs/witnesses` proves the witness decodes both ways), a **libpng configuration** (a limit or an
option, not a departure of the code: the decoder takes it as `Limits` or the oracle as `Config`, the VM can set it), an
**application rule** (settled by "every row arrived and the end callback ran", section 3), **agrees** (libpng and the standard
say the same: no field), or **not modelled** (it concerns the content of an ancillary chunk or a transform, which v1's outcome
does not contain; the fuzzers' seeds contain such files, so a later version can compare them).

| # | departure | class | where |
|---|---|---|---|
| 1 | reserved bit set in a chunk type is fatal | Quirks field | `rejectReservedBit` |
| 2 | [prog] does not check the type of the chunk after the last IDAT | Quirks field | `skipTypeCheckAfterIdat` |
| 3 | length above 2^31-1 | agrees (the message the code means is unreachable) | `spec/chunk` rejects; dead code at `pngrutil.c:210-211` |
| 4 | MNG filter method 64 | libpng configuration: opt-in (`png_permit_mng_features`), never called by the application | the oracle mirrors `png_check_IHDR`'s branch with the flag clear; `unit-ihdr` |
| 5 | dimensions limited to 1,000,000 | libpng configuration | `Limits`/`decodeWith` (decoder), `Config` (oracle), VM `SETLIMITS` |
| 6 | an unknown ancillary chunk before IHDR is accepted | Quirks field | `allowUnknownBeforeIhdr` |
| 7 | PLTE entries beyond `2^bit_depth` dropped | Quirks field | `truncatePalette` |
| 8 | (a) empty PLTE fatal; (b) PLTE in a grey image ignored; (c) tRNS/bKGD before PLTE in a truecolour image, then the PLTE dropped, but only after a tRNS or bKGD that libpng accepted (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`); (d) bad-CRC PLTE in RGB used; (and an odd-length PLTE in RGB ignored) | (a) agrees (reject in every mode); (b) Quirks; (c) Quirks; (d) Quirks | (b) `ignorePlteInGrey`; (c) `allowMisplacedAncillary`, with `Palette.trns` and `Palette.bkgd` saying what was accepted; (d) `useBadCrcPlteInRgb`; odd length `ignoreInvalidPlteInRgb` |
| 9 | IDAT chunks that are not consecutive | Quirks field (and the second info callback: chunking, section 3) | `ignoreLateIdat` |
| 10 | IEND with data; a wrong IEND CRC | Quirks fields | `ignoreIendData`, `ignoreIendCrc` |
| 11 | data after IEND; a missing IEND | Quirks field; application rule | `ignoreTrailingData`; no end callback is an error |
| 12 | APNG chunks are unknown chunks | not modelled | v1 keeps them as unknown ancillary chunks; the seeds contain an APNG |
| 13 | eXIf may follow the IDATs | Quirks field (same outcome) | `allowMisplacedAncillary` |
| 14 | bKGD with unused high bits is rejected, not masked | Quirks field: the colour is not in the outcome, but whether libpng accepted the bKGD decides whether a later PLTE is dropped (row 8c), and the palette is | `ignoreUnmaskedBkgd` |
| 15 | cHRM values above 2^31-1 accepted | not modelled | |
| 16 | pHYs values and unit unchecked | not modelled | |
| 17 | keywords and names not validated | not modelled | |
| 18 | memory limits: ancillary data over 8,000,000 bytes, text and sPLT chunks beyond the first 998 | libpng configuration | VM `SETCHUNKMALLOC`, `SETCHUNKCACHE`; the oracle's `Config`; the effect is only on chunks the outcome does not contain |
| 19 | trailing data after the zlib stream of zTXt, iCCP... | not modelled | |
| 20 | too much image data tolerated; too little | Quirks fields (`allowExtraImageData`, `allowTrailingIdatData`), as `readImage` reads the IDAT data (section 3); too little: application rule. Unused bytes at the end of the final IDAT chunk are not a departure (`png-3.md §11.2.3`: a decoder should ignore them, and `Quirks.strict` does); `allowTrailingIdatData` is the rest | |
| 21 | a zlib stream without its end marker | agrees: cut before the last row, it is too little data (application rule); cut after it with no more IDAT data, it is libpng's fatal "Not enough compressed data" (`pngpread.c:420-425`), `readImage`'s `needMore`, rejected under every `Quirks`. IDAT data after the last row is read on: an error there is `ignoreZlibErrorAfterImage`, more output `allowExtraImageData` | section 3, `readImage` |
| 22 | invalid deflate data is a benign "ADLER32 mismatch" | before the last row: the row is lost, application rule; after it: "Truncated compressed data in IDAT" and the image is kept, Quirks field; which of the two depends on where the IDAT chunks end, and on the chunking | `ignoreZlibErrorAfterImage`; chunking: `checks/oracle/idat.lean`, `push-vm` |
| 23 | palette indexes beyond the palette | Quirks field, classed `spec_ambiguity`: `png-3.md §11.2.2` calls such a pixel value an error and `png-3.md §13.1` requires a viewer to show it as opaque black; `Quirks.strict` takes the error, since the outcome holds indexes and no displayed colours | `allowIndexBeyondPalette` |
| 24 | ancillary CRC errors are warnings | Quirks field | `ignoreAncillaryCrc` |

**Bugs.** The third class of the brief, "a bug: a finding, not a quirk", comes out as two things here. A departure that looks
unintended is still a `Quirks` field, because `Quirks.libpng` has to reproduce libpng for the decoder to be compared with the
oracle; its ledger entry is classified `suspected_bug`, so that a person can report it upstream: `skipTypeCheckAfterIdat` (2),
`allowUnknownBeforeIhdr` (6), `ignoreUnmaskedBkgd` (14: the standard says decoders must mask) and `keepUnmaskedTrns`
(`format.md` section 3.5). A bug with no effect on the outcome (the unreachable
"invalid length" message of departure 3) is classed *agrees*: there is nothing to model. What the fuzzers find (a sanitizer report or
undefined behaviour in libpng's own code, behaviour that contradicts libpng's documentation, an input on which the oracle and libpng
differ) is a *finding*: it is filed as a task, the oracle is made faithful to libpng, and when libpng is what is wrong it is also
written to `docs/upstream-bugs/<hash>.md` (`plan/fuzz.toml`'s `upstream_bugs`); it becomes a `Quirks` field only when a person adds one.

Three fields come from other sections of `format.md`: `allowDuplicateAncillary` (section 2.3: a repeated chunk that
may not repeat is skipped), and `ignoreInvalidTrns` and `keepUnmaskedTrns` (section 3.5, tRNS). 21 fields in all.
The ledger and the witnesses are `libpng/spec/quirks`'s; a departure found later by `decoder-diff` and not on this list
is a new field, added by a person (the witness lives in `checks/`, which no task may change).

## 7. The VM: the progressive reader as a program

A *program* is a byte string. It drives `png_process_data` with a chosen chunking and a few configuration calls, and the
*trace* is what the application's callbacks saw. The oracle (`Png.Oracle.Vm`, task `libpng/oracle/vm`) and libpng
(`fuzz/vm/vm.c`, task `libpng/fuzz/push-vm`) run the same program on the same datastream and must write the same trace.

**Program** (instructions back to back; an operand is little-endian):

| byte | instruction | operands | effect |
|---|---|---|---|
| `0x00` | `END` | | stop reading the program |
| `0x01` | `FEED n` | `n`: 2 bytes | `png_process_data` with the next `min(n, left)` input bytes (also 0 bytes) |
| `0x02` | `FEEDALL` | | `png_process_data` with all that is left |
| `0x03` | `SETINTERLACE on` | 1 byte | the info callback calls `png_set_interlace_handling` (before `png_start_read_image`) |
| `0x04` | `SETCRC critical ancillary` | 1 byte each | `png_set_crc_action(critical, ancillary)` |
| `0x05` | `SETBENIGN on` | 1 byte | `png_set_benign_errors(on)` (the default is on: `pngread.c:61-62`) |
| `0x06` | `SETLIMITS width height` | 4 bytes each | `png_set_user_limits` |
| `0x07` | `SETCHUNKCACHE n` | 4 bytes | `png_set_chunk_cache_max` |
| `0x08` | `SETCHUNKMALLOC n` | 4 bytes | `png_set_chunk_malloc_max` (0 is unlimited) |
| `0x09` | `RESUME on` | 1 byte | after an error, go on feeding the same struct instead of stopping |

The settings take effect before the next `FEED`; `SETINTERLACE` before the info callback fires. A byte that is no opcode, or an
operand cut short, ends the program like `END` (`decodeProgram` never fails). The harness input of `push-vm` is
one byte `n`, then `n` bytes of program, then the datastream.

**Trace** (events in order; numbers big-endian):

| tag | event | payload |
|---|---|---|
| 1 | info (the info callback) | `width` (4), `height` (4), `bitDepth` (1), `colorType` (1), `interlaced` (1) |
| 2 | row (the row callback) | `row` (4), `pass` (1), then `0x00` if `new_row` is NULL, else `0x01`, `length` (4), the bytes |
| 3 | finish (the end callback) | palette `count` (4) and `count` RGB triples; `0x00`, or `0x01`, `length` (4), the tRNS bytes |
| 4 | warning (`png_warning` and the benign errors it becomes) | `length` (2) and the message text |
| 5 | error (`png_error`, which ends the run unless `RESUME`) | `length` (2) and the message text |

A row's bytes are the first `ROWBYTES(pixel_depth, w)` bytes of the row buffer, `w` being `iwidth`, or `iwidth * png_pass_inc[pass]` after
interlace expansion (`pass < 6`). The palette and tRNS bytes of a finish event are as in the canonical encoding.

**Normalisation.** The traces do not contain the *warnings* about a known chunk the oracle does not interpret. libpng's side
drops every warning raised while libpng is processing such a chunk, whatever its text (`sPLT chunk has bad length`,
`pngrutil.c:1635`, does not begin with `sPLT: `); the oracle's side drops those whose text starts with the chunk's name, then
`: `, as all of the oracle's do. A warning raised between two `FEED`s is about no chunk and stays. The oracle mirrors IHDR,
PLTE, IDAT, IEND, tRNS and bKGD; the 19 others with a handler (cHRM, cICP, cLLI, eXIf, gAMA, hIST, iCCP, iTXt, mDCV, oFFs, pCAL,
pHYs, sBIT, sCAL, sPLT, sRGB, tEXt, tIME, zTXt) are skipped by `handleSkipped`, which reads, checks the CRC of and drops them.
acTL, fcTL and fdAT have no handler (`pngrutil.c:2980-2982`), so `png_handle_chunk` gives them to `png_handle_unknown`
(`pngrutil.c:3132-3136`) as it does unknown chunks, and so does the oracle (`handleUnknown`).

An *error* is *unmodelled* if it is raised while one of the 19 is processed and only one side can reach it, because the oracle
does not model the chunk's content. There are three kinds. libpng's handler, or a `png_set_*` function it calls, rejects the
content: with `SETBENIGN 0` that is an error, and the oracle goes on. libpng does not count a chunk it rejected as seen
(`pngrutil.c:3219-3223`), the oracle does: once libpng has complained about the content of a chunk that may occur only once, a
later `duplicate` of the oracle's is unmodelled. And libpng counts one chunk that the oracle does not: the handler of iCCP
ignores the result of its CRC check on a profile it has accepted (`pngrutil.c:1466`), so a wrong CRC that only warns leaves the
chunk seen, where `handleSkipped` gives `error`; after that, `iCCP: duplicate` of libpng's is unmodelled. When the next event of
one side is an unmodelled error and the other side's is not the same, or there is none, the comparison ends there without a
finding; if they are the same it goes on. All other errors are compared, in these chunks too: `CRC error`, and what
`png_handle_chunk` checks before it calls the handler (`missing IHDR`, `out of place`, `duplicate` of libpng's but for that of
iCCP above, `too short`, `too long`, `length exceeds libpng limit`; `pngrutil.c:3142-3193`). The handler of iCCP has a
`too short` of its own (`pngrutil.c:1360-1365`), which is unmodelled.

Some effects of these chunks are outside this rule, by way of the zlib stream: iCCP, zTXt and iTXt claim it
(`png_inflate_claim`, `pngrutil.c:426`; called at `pngrutil.c:1383` and, through `png_decompress_chunk`, at `pngrutil.c:711`),
and `handleSkipped` never does. `push-vm` reports these differences, which need `RESUME` to take libpng past an error:

- The handler of iCCP checks the CRC while it still owns the stream (`pngrutil.c:1466`). If that is an error (`SETCRC`), the
  stream keeps its owner, and the next IDAT warns `IDAT: iCCP using zstream` (`pngrutil.c:428-440`).
- After `Not enough compressed data` (`pngpread.c:425`) the stream of the image data is unfinished. A compressed zTXt or iTXt
  that follows resets it (`pngrutil.c:485`; an iCCP there is `out of place`, `pngrutil.c:3061`), so libpng reads later IDAT
  data differently: it can warn `Extra compression data in IDAT` where the oracle has a row.

## 8. The fuzzing layer

Every harness is a *unit harness* (`fuzz/unit/NAME_diff.c` and `fuzz/ffi/Png/Ffi/Unit/<Name>.lean`), built by glob, so tasks
never edit a shared file (this repository's `tools/check_plan.py` forbids two tasks owning one path). They share what
`libpng/fuzz/ffi` writes: `build.sh`, `run.sh`, `unit.h`, the zlib shim and the C reference application.

| harness | compares | task |
|---|---|---|
| `read_diff` | libpng's reference application and `Png.Oracle.App.decodeAll`, on canonical bytes | `fuzz/read-diff` |
| `decoder_diff` | `Png.Decoder` with `Quirks.libpng` and the oracle (and libpng, to say who is odd) | `fuzz/decoder-diff` |
| `push_vm_diff` | libpng's trace and the oracle's, for a byte-coded program; and libpng's allocator, which must end with no block live | `fuzz/push-vm` |
| `mutator_diff` | the mutator's CRCs and zlib streams against the oracle's CRC and real zlib | `fuzz/mutator` |
| `filter_diff` | `png_read_filter_row` and `Png.Oracle.Filter.readFilterRow` | `fuzz/unit-filter` |
| `rows_diff` | `png_read_start_row`, `png_read_push_finish_row`, `png_do_read_interlace` and the oracle's | `fuzz/unit-rows` |
| `ihdr_diff` | `png_check_IHDR` and `Png.Oracle.Ihdr.checkIHDR` | `fuzz/unit-ihdr` |

`plan/fuzz.toml` holds the standing campaigns (afe-fleet's fuzz runner: build on master, rerun open findings, fuzz, file each
new kind of failure as a task). It is valid once the harnesses exist: copy it to `tasks/libpng/fuzz.toml` when `libpng/tests/golden`
has merged (its `fix` texts refer to `tests/vectors/README.md`), and check it with
`python3 tools/check_fuzz.py --fuzz-toml PATH`. A campaign whose finding the oracle must fix has the oracle in its `paths`; a finding in
the decoder or in the quirks is a person's (a new quirk needs a witness in `checks/`).

Without a structure-aware mutator a PNG fuzzer stops at the first CRC and the zlib Adler-32; `fuzz/mutator` is part of the plan
for that reason, as `fix_crcs` is in bzip2's. `mutator_diff` is the one harness with no standing campaign: it tests the
mutator, a tool of the other campaigns, and not libpng or the oracle, so its task runs it once for a minute and
`check_fuzz.py --build` runs it over the seed corpus.

## 9. Tasks

| id | layer | deps | what |
|---|---|---|---|
| `spec/quirks` | spec | `surface-area/format` | `Png.Spec.Quirks` (21 Bool fields, `strict`, `libpng`) and `docs/DEVIATIONS.md`, one ledger entry per field |
| `spec/crc` | spec | `surface-area/format` | `Png.Spec.Crc.crc32`, the bitwise CRC-32 of `png-3.md §5.5` |
| `spec/outcome` | spec | - | `Png.Spec.Outcome`: the `Image` a datastream decodes to, `encode` (the shared canonical byte encoding) |
| `spec/adam7` | spec | - | `Png.Spec.Adam7`: pass geometry and de-interlacing (`png-3.md §8.1`) |
| `spec/filter` | spec | - | `Png.Spec.Filter`: reconstruction of scanlines by filter type 0-4 (`png-3.md §9`) |
| `spec/header` | spec | `surface-area/format` | `Png.Spec.Header`: IHDR validity (colour type and bit depth, Table 12 of `§11.2.1`), channels, row bytes |
| `spec/chunk` | spec | `spec/quirks`, `spec/crc` | `Png.Spec.Chunk`: the datastream as a list of chunks (`png-3.md §5.2-5.5`), for every `Quirks` |
| `spec/zlib` | spec | `spec/quirks` | `Png.Spec.Zlib`: the abstract inflate fed call by call (`Inflated`, `Inflate`), a stored-blocks reference, libpng's reading of the IDAT payloads (`readImage`), and what a datastream's compressed data must be |
| `spec/palette` | spec | `spec/quirks`, `spec/header` | `Png.Spec.Palette`: what a PLTE or tRNS chunk's data means for the image, when it is dropped or rejected, and whether a bKGD is kept |
| `spec/scanline` | spec | `spec/header`, `spec/adam7` | `Png.Spec.Scanline`: the sizes of the filtered rows and data, the layout of its passes, and unpacking a scanline into samples |
| `spec/sequence` | spec | `spec/quirks`, `spec/chunk`, `spec/header`, `spec/palette` | `Png.Spec.Sequence`: which chunks of a framed datastream take part in decoding (`png-3.md §5.6`, `§11.2`, `§13.1`) |
| `spec/decode` | spec | `spec/quirks`, `spec/outcome`, `spec/header`, `spec/palette`, `spec/zlib`, `spec/chunk`, `spec/sequence`, `spec/filter`, `spec/adam7`, `spec/scanline` | `Png.Spec.Decode.decode`: the whole standard for every `Quirks`, over an abstract inflate |
| `decoder/crc` | decoder | - | `Png.Decoder.Crc.crc32`, the fast CRC-32 (a 256-entry table) |
| `decoder/filter` | decoder | - | `Png.Decoder.Filter`: scanline reconstruction in tail-recursive form |
| `decoder/header` | decoder | `spec/quirks` | `Png.Decoder.Header`, `Png.Decoder.Palette`: IHDR validity, PLTE and tRNS dispositions, bKGD kept or not |
| `decoder/adam7` | decoder | `decoder/header` | `Png.Decoder.Adam7`, `Png.Decoder.Scanline`: pass geometry, data sizes, de-interlacing, sample unpacking |
| `decoder/chunk` | decoder | `spec/quirks`, `decoder/crc` | `Png.Decoder.Chunk.parse`: the datastream as a list of chunks, for every `Quirks` |
| `decoder/zlib` | decoder | `spec/quirks` | `Png.Decoder.Zlib`: the abstract inflate, the stored-blocks reference, `readImage` and `decompress` |
| `decoder/sequence` | decoder | `spec/quirks`, `decoder/chunk`, `decoder/header` | `Png.Decoder.Sequence.effective`: the chunks that take part in decoding |
| `decoder/decode` | decoder | `spec/quirks`, `decoder/crc`, `decoder/chunk`, `decoder/header`, `decoder/zlib`, `decoder/filter`, `decoder/adam7`, `decoder/sequence` | `Png.Decoder.Decode.decode` and `Png.Decoder.Outcome`: the executable decoder for every `Quirks` |
| `oracle/outcome` | oracle | - | `Png.Oracle.Outcome`: the oracle's `Image` and `encode`, a copy of the spec's |
| `oracle/zlib` | oracle | - | `Png.Oracle.Zlib`: the incremental `Impl` interface the oracle calls, and a stored-blocks reference |
| `oracle/state` | oracle | `oracle/zlib` | `Png.Oracle.State`: the reader's state, `Event`, the error monad `M`, warnings and errors |
| `oracle/buffer` | oracle | `oracle/state` | `Png.Oracle.Buffer`: `png_process_data`'s buffer, fill, save, restore |
| `oracle/chunk` | oracle | `oracle/state`, `oracle/buffer` | `Png.Oracle.Chunk`: `png_read_chunk_header`, the CRC functions, `png_get_uint_31`, chunk-name check |
| `oracle/filter` | oracle | `oracle/state` | `Png.Oracle.Filter`: `png_read_filter_row` and the Sub, Up, Avg and Paeth routines |
| `oracle/interlace` | oracle | `oracle/state` | `Png.Oracle.Interlace`: `png_do_read_interlace`, `png_set_interlace_handling`, the pass tables |
| `oracle/ihdr` | oracle | `oracle/state`, `oracle/chunk` | `Png.Oracle.Ihdr`: `png_handle_IHDR`, `png_check_IHDR`, `png_set_IHDR` |
| `oracle/plte-trns` | oracle | `oracle/state`, `oracle/chunk`, `oracle/ihdr` | `Png.Oracle.PlteTrns`: `png_handle_PLTE`, `png_handle_tRNS`, `png_handle_bKGD`, `png_set_PLTE`, `png_set_tRNS` |
| `oracle/dispatch` | oracle | `oracle/state`, `oracle/chunk`, `oracle/ihdr`, `oracle/plte-trns` | `Png.Oracle.Dispatch`: the chunk table, `png_handle_chunk`, IEND, unknown and skipped chunks |
| `oracle/rows` | oracle | `oracle/state`, `oracle/filter`, `oracle/interlace`, `oracle/buffer`, `oracle/chunk`, `oracle/ihdr` | `Png.Oracle.Rows`: `png_read_start_row`, `png_read_push_finish_row`, `png_push_process_row`, callbacks |
| `oracle/idat` | oracle | `oracle/state`, `oracle/buffer`, `oracle/chunk`, `oracle/ihdr`, `oracle/rows` | `Png.Oracle.Idat`: `png_push_read_IDAT` and `png_process_IDAT_data` |
| `oracle/push` | oracle | `oracle/state`, `oracle/buffer`, `oracle/chunk`, `oracle/dispatch`, `oracle/idat` | `Png.Oracle.Push`: `png_process_data`, `png_process_some_data`, `png_push_read_sig`, `png_push_read_chunk` |
| `oracle/vm` | oracle | `oracle/push` | `Png.Oracle.Vm`: the bytecode programs, their execution on the oracle, and the trace encoding |
| `oracle/app` | oracle | `oracle/vm`, `oracle/outcome` | `Png.Oracle.App`: the image the reference application builds from a run's events, `decode` |
| `proofs/crc` | proofs | `spec/crc`, `decoder/crc`, `oracle/chunk` | `Png.Proofs.Crc`: the decoder's and the oracle's CRC-32 equal the spec's |
| `proofs/filter` | proofs | `spec/filter`, `decoder/filter` | `Png.Proofs.Filter`: `Png.Decoder.Filter` = `Png.Spec.Filter` |
| `proofs/header` | proofs | `spec/header`, `spec/palette`, `decoder/header` | `Png.Proofs.Header`: `Png.Decoder.Header`, `Png.Decoder.Palette` = the spec's, through `toSpec` |
| `proofs/chunk` | proofs | `spec/chunk`, `decoder/chunk`, `proofs/crc` | `Png.Proofs.Chunk`: `Png.Decoder.Chunk.parse` = `Png.Spec.Chunk.parse` for every `Quirks` |
| `proofs/zlib` | proofs | `spec/zlib`, `decoder/zlib` | `Png.Proofs.Zlib`: `Png.Decoder.Zlib` = `Png.Spec.Zlib` through `toSpec` |
| `proofs/adam7` | proofs | `spec/adam7`, `spec/scanline`, `decoder/adam7`, `proofs/header` | `Png.Proofs.Adam7`: `Png.Decoder.Adam7`, `Png.Decoder.Scanline` = the spec's |
| `proofs/sequence` | proofs | `spec/sequence`, `decoder/sequence`, `proofs/chunk`, `proofs/header` | `Png.Proofs.Sequence`: `Png.Decoder.Sequence.effective` = `Png.Spec.Sequence.effective` |
| `proofs/witnesses` | proofs | `spec/quirks`, `spec/decode`, `decoder/decode` | `Png.Proofs.Witnesses`: the 21 quirk witnesses decode as `checks/spec/decode.lean` says, and differ |
| `proofs/oracle-adam7` | proofs | `spec/adam7`, `oracle/rows` | `Png.Proofs.OracleAdam7`: `readPushFinishRow` visits the rows `Png.Spec.Adam7` says, in order |
| `proofs/oracle-filter` | proofs | `spec/filter`, `oracle/filter` | `Png.Proofs.OracleFilter`: `Png.Oracle.Filter.readFilterRow` reconstructs rows as `Png.Spec.Filter` does |
| `proofs/decode` | proofs | `spec/decode`, `decoder/decode`, `proofs/chunk`, `proofs/sequence`, `proofs/header`, `proofs/zlib`, `proofs/filter`, `proofs/adam7` | `Png.Proofs.Decode`: `Png.Decoder.Decode.decodeWith` = `Png.Spec.Decode.decode` on every input |
| `proofs/oracle-ihdr` | proofs | `spec/header`, `oracle/ihdr` | `Png.Proofs.OracleIhdr`: `checkIHDR` succeeds iff `Png.Spec.Header.parse` does and the limits hold |
| `fuzz/ffi` | fuzz | `oracle/zlib`, `decoder/zlib` | `fuzz/build.sh`, `run.sh`, the zlib shim, the C reference application, `unit.h` and a smoke test |
| `fuzz/read-diff` | fuzz | `fuzz/ffi`, `fuzz/mutator`, `oracle/app` | `fuzz/unit/read_diff.c`: the C reference application against `Png.Oracle.App.decodeAll`, on the canonical encoding |
| `fuzz/decoder-diff` | fuzz | `fuzz/ffi`, `fuzz/mutator`, `decoder/decode`, `oracle/app` | `fuzz/unit/decoder_diff.c`: `Png.Decoder` with `Quirks.libpng` against `Png.Oracle` on the canonical encoding |
| `fuzz/mutator` | fuzz | `fuzz/ffi`, `oracle/chunk` | `fuzz/ffi/png_mutator.{c,h}`: fix the chunk CRCs, and mutate the filtered image data inside the zlib stream |
| `fuzz/push-vm` | fuzz | `fuzz/ffi`, `oracle/vm` | `fuzz/vm/`: libpng's side of the VM; `fuzz/unit/push_vm_diff.c`: the traces of C and oracle compared |
| `fuzz/seeds` | fuzz | - | `fuzz/make_seeds.py` and `fuzz/seeds/png/`: valid, ancillary-rich and quirk-witness datastreams |
| `fuzz/unit-filter` | fuzz | `fuzz/ffi`, `oracle/filter` | `fuzz/unit/filter_diff.c`: `png_read_filter_row` against `Png.Oracle.Filter.readFilterRow` |
| `fuzz/unit-rows` | fuzz | `fuzz/ffi`, `oracle/rows`, `oracle/interlace` | `fuzz/unit/rows_diff.c`: `png_read_start_row`, `png_read_push_finish_row` and `png_do_read_interlace` against the oracle |
| `fuzz/unit-ihdr` | fuzz | `fuzz/ffi`, `oracle/ihdr` | `fuzz/unit/ihdr_diff.c`: `png_check_IHDR` against `Png.Oracle.Ihdr.checkIHDR` |
| `tests/golden` | tests | `fuzz/read-diff`, `fuzz/push-vm`, `decoder/decode` | `tests/Png/Tests.lean`, `tests/vectors/`, `tests/tools/`: the oracle and the decoder on libpng's recorded outcomes |

Tasks run when their `deps` have merged (`libpng/surface-area/*` have). The waves below are the longest chain of `deps` each
task sits at the end of (a task is in wave n if its longest dependency chain has n tasks):

- wave 1: `decoder/crc`, `decoder/filter`, `fuzz/seeds`, `oracle/outcome`, `oracle/zlib`, `spec/adam7`, `spec/crc`, `spec/filter`, `spec/header`, `spec/outcome`, `spec/quirks`
- wave 2: `decoder/chunk`, `decoder/header`, `decoder/zlib`, `oracle/state`, `proofs/filter`, `spec/chunk`, `spec/palette`, `spec/scanline`, `spec/zlib`
- wave 3: `decoder/adam7`, `decoder/sequence`, `fuzz/ffi`, `oracle/buffer`, `oracle/filter`, `oracle/interlace`, `proofs/header`, `proofs/zlib`, `spec/sequence`
- wave 4: `decoder/decode`, `fuzz/unit-filter`, `oracle/chunk`, `proofs/adam7`, `proofs/oracle-filter`, `spec/decode`
- wave 5: `fuzz/mutator`, `oracle/ihdr`, `proofs/crc`, `proofs/witnesses`
- wave 6: `fuzz/unit-ihdr`, `oracle/plte-trns`, `oracle/rows`, `proofs/chunk`, `proofs/oracle-ihdr`
- wave 7: `fuzz/unit-rows`, `oracle/dispatch`, `oracle/idat`, `proofs/oracle-adam7`, `proofs/sequence`
- wave 8: `oracle/push`, `proofs/decode`
- wave 9: `oracle/vm`
- wave 10: `fuzz/push-vm`, `oracle/app`
- wave 11: `fuzz/decoder-diff`, `fuzz/read-diff`
- wave 12: `tests/golden`

Layer-level view of the dependencies (an edge `a --> b`: some task of `b` depends on some task of `a`):

```mermaid
graph LR
  SA[surface-area/*: read, write, core, types, format]
  spec[spec: 12 tasks]
  decoder[decoder: 8 tasks]
  oracle[oracle: 15 tasks]
  proofs[proofs: 12 tasks]
  fuzz[fuzz: 9 tasks]
  tests[tests: 1 task]
  SA --> spec
  decoder --> fuzz
  decoder --> proofs
  decoder --> tests
  fuzz --> tests
  oracle --> fuzz
  oracle --> proofs
  spec --> decoder
  spec --> proofs
```

The spec tasks and the oracle tasks do not depend on each other; the decoder tasks depend on the spec only through
`spec/quirks` (the decoder imports `Png.Spec.Quirks` and nothing else of the spec), and `proofs/*` is where the two
meet. The oracle's wave count is its longest chain: `oracle/zlib`, `state`, `buffer`, `chunk`, `ihdr`, then `plte-trns` and
`dispatch` or `rows` and `idat`, then `push`, `vm`, `app`: ten tasks; the fuzz tasks wait for it. `oracle/rows` (on `buffer`,
`chunk` and `ihdr`), `oracle/idat` and `oracle/plte-trns` (on `ihdr`) have a dependency that the C functions they mirror do not
need: their checks (`checks/oracle/rows.lean`, `idat.lean`, `plte-trns.lean`) start from the state after an IHDR chunk, built with
`restoreBuffer`, `readChunkHeader` and `handleIHDR`, and import those modules themselves.

## 10. Risks, and what this plan does not decide

- **Unvendored zlib** (section 4): the fuzzers and `fuzz/ffi` depend on the image's zlib. Vendoring a copy under `fuzz/` would
  make the messages reproducible; it needs a person's decision (licence, size) and `upstream/` is read-only.
- **Chunking and zlib's buffering.** The spec follows libpng's reading of the whole input, IDAT payload by payload and call by
  call (`readImage`, section 3). Other chunkings (the bad Adler-32 that keeps the last row when fed a byte at a time) are in the
  oracle and the VM only; if a reviewer wants the spec to say what libpng does under chunking, that is a new parameter of
  `decode`, not a quirk. `readImage` follows whatever `Inflate` it is given, so the decoder and the oracle agree when they are
  given the same zlib; that the rule is libpng's was measured with zlib 1.2.13 (section 11), and a zlib that holds back
  output differently could change which datastreams are images.
- **Unmirrored chunk handlers.** The oracle skips 19 known chunks' content. If one raises a fatal error on some input, `push-vm`
  finds it as a missing `error` event; the fix is a mirror of that handler's checks.
- **Resource limits.** The decoder's behaviour on a header that claims 10^6 x 10^6 pixels is tested, not proved; the harnesses
  skip headers that claim more than 2^24 samples (neither side's memory is what they test).
- **Proof statements not yet run.** The statements of `checks/proofs/*.lean` are the plan's; a statement that turns out false is
  a finding for the task's `debug` and for a person, never to be weakened by the agent.
- **Sequential reader, transforms, ancillary content, APNG, writing**: out of v1 (section 1), each a candidate for a later plan.
- **Task sizes.** The largest tasks are marked `effort = "max"`: `spec/quirks`, `spec/decode`, `decoder/decode`, every proof
  task, `oracle/app`, `fuzz/ffi` and `fuzz/push-vm`. If one proves too big it should be split rather than left open: report it
  in `followups`. `fuzz/ffi` is the likeliest to need it (the build scripts, the zlib shim, the C reference application, the
  unit-harness scaffolding and a smoke test); the shim and the reference application are files of their own and the natural
  pieces. The mark is `[agent] effort = "max"` in the task's `task.toml`, as the plan task asks. afe-fleet's README
  ("Models and effort") defines that table: it applies to a task's attempts and to their reviews, and an optional
  `[agent.work]` sub-table would limit it to the attempts, as the bzip2 tasks of afe-tasks that set an effort (9 of its 29,
  for example `tasks/bzip2/proofs/crc/task.toml`) have it: a person copying this tree may prefer that.

## 11. What was checked while planning

So that a reviewer knows which numbers to trust (scratch work, outside the repository, not part of the change):

- **What libpng does.** libpng 1.6.59 was built from `upstream/` (byte-identical sources, `pnglibconf.h.prebuilt`) against the
  zlib of the project image, 1.2.13, and run through a small application that records its callbacks. Every example of
  `checks/oracle/*.lean` that states a message, an event, a trace or an outcome was reproduced that way: the IHDR, chunk-header,
  PLTE, tRNS and unknown-chunk messages, the IDAT traces whole and byte by byte, the row traces of an interlaced 3x3 image with
  and without interlace handling, the signature errors, and the outcomes of all 21 witnesses (`checks/oracle/app.lean`). The
  zlib numbers of `checks/oracle/zlib.lean` come from a C program calling `inflate`. The internal values (`HandleResult` codes,
  `iwidth`, `num_rows`, the flag and mode constants, the chunk table) were read from the C source, not measured.
- **The zlib reading after the last row.** `readImage`'s rule was written in C over real zlib, calling it as
  `png_process_IDAT_data` does, and compared with libpng's outcome through the reference application on 35,000 random
  datastreams: grey, truecolour and RGBA images of every depth, interlaced or not, compressed stored, fixed, Huffman-only,
  RLE or default, in one block or several; then cut short, given trailing bytes, extra image data, a broken Adler-32 or
  flipped bits; and split into IDAT chunks at random, up to one per byte. They disagreed on none. Every `After` of that
  revision (`trailing` was the bytes left after the stream's end, wherever they lay) and the three quirks occurred among
  them. A Lean prototype of the new `Png.Spec.Zlib` passes `checks/spec/zlib.lean` (a false `#guard` added to it is
  reported), and `decompress .libpng stored` agreed with libpng on 799 of 800 random datastreams of stored blocks. The one
  it did not agree on had a fixed-Huffman block, made by a flipped bit, which `stored` rejects by design. Neither run was
  repeated for the split of `trailing` into `unused` and `trailing` (the last bullet says what was).
- **The spec and the decoder.** The first revision's 12 files of `checks/spec/` and 8 of `checks/decoder/` were run against a
  scratch implementation written from `png-3.md` (the decoder copy imports only `Png.Spec.Quirks`): every `#guard` held,
  with `Quirks.libpng` and, for each witness, with its field off. This revision changed eleven of those files.
  - Run against prototypes: the zlib checks of the spec and the decoder (above), the `bkgd` guards of `spec/palette` and
    `decoder/header`, the 21-field `checks/spec/quirks.lean` and the encodings of `checks/spec/outcome.lean`.
  - Worked out by hand: the `rowSizes` values of `spec/scanline`.
  - Not run against an implementation: the new guards of `spec/sequence` and `decoder/sequence`, and the two new
    witnesses' lines in `spec/decode` and `decoder/decode`. Their libpng values were measured. Their standard values follow
    from the parts' guards (`wIgnoreUnmaskedBkgd`'s is libpng's outcome on the same file with the bKGD sample masked).
  - The 21 witnesses are the same bytes in all four files that carry them, and `checks/proofs/witnesses.lean` pins their
    lengths and CRC-32s.
- **The oracle and the proofs.** The 15 files of `checks/oracle/` and the 12 of `checks/proofs/` were elaborated against stub
  declarations of the names and types they import (`#guard` turned into `#check`): the names, fields, constructors and types
  fit one another and the spec and decoder checks. That the oracle can be written to meet them, and that the proof statements
  are true, is what the tasks are for. This revision's `checks/proofs/zlib.lean`, `header.lean`, `witnesses.lean` (its
  `#guard`s on a scratch `all`) and `oracle-adam7.lean` were elaborated the same way.
- **The tools.** `tools/check_deviations.py` accepts `checks/spec/quirks.lean` with a 21-entry ledger and the scratch `Quirks`
  (a simulated tree); the toml check of `tools/check_fuzz.py` accepts `plan/fuzz.toml` against a simulated `fuzz/` tree;
  `tools/lint_style.py` passes. `tools/check_citations.py` does not read `plan/` or `checks/`: a copy of it pointed there
  accepted every citation of the task texts and checks.
- **After an earlier review.** The task graph was recomputed from the `task.toml` files by a script: the table of section 9,
  the waves, the edges of the layer diagram, each task's `## Files` against its `paths`, and, for every `checks/<id>.lean`,
  the modules it imports, opens or names against its task's own modules and transitive `deps`. That is how `oracle/rows` and
  `oracle/idat` were found to lack dependencies (section 9 has them now). The three checks that start from the state after an
  IHDR (`rows`, `idat`, `plte-trns`) were elaborated against scratch stub modules that import only what the C functions need:
  the earlier versions stop at `unknown namespace`, the ones with their `import` lines resolve. Every `§` citation of
  `plan/`, `checks/` and this file was read against the section it names (three that sent IHDR to the PLTE section were
  corrected); and the copy of `check_citations.py` over `plan/` and `checks/` still accepts every citation.
- **After the third review.** Three things were changed, and each was checked as far as it can be without an implementation:
  - *Unused bytes in the IDAT data (`png-3.md §11.2.3`).* Ten layouts of the 17-byte zlib stream `z` of the 2x2 grey image
    (`[z]`, `[z, []]`, `[z ++ [0]]`, `[z.take 13, z.drop 13 ++ [0, 0, 0]]`, `[z, [0]]`, `[z, [], [0]]`, `[z ++ [0], [0]]`,
    `[z ++ [0], []]`, `[z, [0], [0]]`, `[z, [0], []]`: the IDAT payloads) went through libpng 1.6.59 and the reference
    application whole, byte by byte and in pieces of three bytes. Each is an image at all three; the number of "Extra
    compression data in IDAT" warnings depends on the pieces, the outcome does not. That is what "libpng does the same"
    in section 3 rests on. The new witness is `[z ++ [0], [0]]` (88 bytes, CRC-32 `0xDBF827B1`); the old one, `[z ++ [0]]`
    (75 bytes, `0xB8F1972F`), is now `unusedInFinalIdat`, in `checks/spec/decode.lean`, `checks/decoder/decode.lean` and
    `checks/oracle/app.lean`.
  - *The zlib rule.* Lean prototypes of `Png.Spec.Zlib` and `Png.Decoder.Zlib` with `After.unused` and this `decompress` pass
    `checks/spec/zlib.lean` (54 `#guard`s) and `checks/decoder/zlib.lean` (33). The earlier `checks/spec/zlib.lean` fails
    on the spec prototype at exactly the three `#guard`s that gave the old reading, and two false `#guard`s added to a copy
    of the new one are reported. The IDAT payloads of `wAllowTrailingIdatData` (18 and 1 bytes), `wAllowExtraImageData`,
    `wIgnoreZlibErrorAfterImage` and `unusedInFinalIdat`, split out of the byte strings by a small chunk reader, give
    through the spec prototype's `decompress` the image under `Quirks.libpng`, and `none` with the witness's own field off
    (`wAllowTrailingIdatData` also under `Quirks.strict`); `unusedInFinalIdat` gives the image under `Quirks.strict`. The
    other changed checks (`spec/quirks`, `spec/decode`, `decoder/decode`, `oracle/app`, `oracle/ihdr`, `proofs/witnesses`)
    were parsed by Lean with their `import` lines removed, which reports no syntax error, and not run against an
    implementation. A script read the 21 witnesses of `checks/spec/quirks.lean` and compared them with the three other
    files that carry them (the same bytes), the three `unusedInFinalIdat`s with one another (the same), the 21 pins of
    `checks/proofs/witnesses.lean` (lengths and CRC-32s) with the witnesses (they match), and libpng's outcome on each
    witness with the `onEnc` the file pins (the same).
  - *The IHDR by type.* libpng on a chunk in front of the IHDR, measured: an unknown ancillary one (`teSt`) is skipped and the
    image decodes; an unknown critical one (`TeSt`) is "unhandled critical chunk" (`pngrutil.c:2964-2965`); a known one
    (`gAMA`) is "missing IHDR" (`pngrutil.c:3142-3144`); an IDAT is "Missing IHDR before IDAT" (`pngpread.c:212-213`). The
    unknown-chunk branch comes before the IHDR test (`pngrutil.c:3132-3144`). The three new IHDR strings of
    `checks/oracle/ihdr.lean` (a width, a height, and 2^31 - 1 as width) have the right CRC-32s, and libpng gives the messages
    their `#guard`s state; `png_get_uint_31` (`pngrutil.c:41-48`) and its two calls (`pngrutil.c:924-925`) were read.
  - *`[agent]`.* afe-fleet's README ("Models and effort") has `model` and `effort` in an `[agent]` table with optional
    `[agent.work]` and `[agent.review]` sub-tables, the sub-table before `[agent]`; the 9 bzip2 tasks of afe-tasks that set an
    effort use `[agent.work]` and none uses a plain `[agent]` (section 10). The 57 `task.toml` files of the tree parse; 18
    have `agent == {"effort": "max"}` (the 12 proofs and `spec/quirks`, `spec/decode`, `decoder/decode`, `oracle/app`,
    `fuzz/ffi`, `fuzz/push-vm`) and 39 have no `[agent]`.
  - *The tools.* The copy of `check_citations.py` over `plan/`, `checks/` and `docs/` accepts every citation (5,323, of which
    2,304 against the name they cite). `check_citations.py` itself (it does not read `plan/` or `checks/`), `check_plan.py
    --only-plan` and `lint_style.py` pass on the tree with this change.
