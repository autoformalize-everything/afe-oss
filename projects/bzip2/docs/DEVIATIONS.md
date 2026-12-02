# bzip2: where the decoder is more lenient than the format

bzip2 has no standard. The format is what its writer produces and its reader accepts, and the
two do not agree: the C decoder accepts streams the writer never produces and that break the
format's own rules. This ledger lists each such leniency. The specification makes each one a
switch: a field of `Bzip2.Spec.Quirks` (`spec/Bzip2/Spec/Quirks.lean`), taken by
`Bzip2.Spec.Format.decode`. `Quirks.upstream` turns them all on and is the C behaviour;
`Quirks.strict` turns them all off and is the format as written below.

**The rule for "strict".** A stream is strict when every field is in the range the format gives
it, every code table is a Huffman code, and nothing follows the last stream. The ranges are
the writer's limits where the writer states them (`BZ_MAX_SELECTORS`, runs of at most 255),
and otherwise the decoder's own checks. A choice the format leaves to the writer is not a
deviation, even when this writer always makes the same choice (see
[Not deviations](#not-deviations)). Strict mode only rejects more: it never changes what an
accepted stream decodes to.

**Each entry** gives the field, the C lines, the rule, what C does instead, a classification,
and the witness in `checks/spec/quirks.lean` (a stream C accepts that only this field
rejects). `tools/check_deviations.py` checks that every field of `Quirks` has exactly one entry
here with all of these parts, and the reverse. The classifications:

- `benign_extension`: C accepts more, on purpose or harmlessly; the output is well defined.
- `spec_ambiguity`: the format does not say, and C picks the lenient reading.
- `suspected_bug`: C accepts input whose meaning depends on its implementation details, and
  another decoder could reasonably read it differently.

## Ledger

### `ignoreExcessSelectors`

- **C:** `decompress.c:299-306`; the limit `BZ_MAX_SELECTORS` is `bzlib_private.h:125`.
- **Rule:** a block has at most `BZ_MAX_SELECTORS` = 2 + 900000 / 50 = 18002 selectors, enough
  for the largest block; the writer asserts it (`compress.c:456-458`).
- **C behaviour:** reads every selector the 15-bit count announces (up to 32767), keeps the
  first 18002 and discards the rest. The source comment gives the reason: some
  implementations "round up" the number of selectors.
- **Classification:** `benign_extension`
- **Witness:** `wIgnoreExcessSelectors`: 18003 selectors for a block that needs one.

### `allowIncompleteHuffman`

- **C:** `decompress.c:323-352`, `huffman.c:170-200`.
- **Rule:** each code table is a Huffman code: its Kraft sum is exactly 1. The writer builds
  every table as a Huffman tree over all symbols, giving unused ones weight 1
  (`huffman.c:80`).
- **C behaviour:** checks only that each length is in 1..20, then builds decoding tables from
  whatever lengths it got. With a Kraft sum below 1, the assigned codewords decode correctly
  and an unassigned bit string is a data error once it passes 20 bits (or runs out of input).
- **Classification:** `spec_ambiguity`
- **Witness:** `wAllowIncompleteHuffman`: the longest code one bit longer than the tree's.

### `allowOversubscribedHuffman`

- **C:** `decompress.c:323-352`, `huffman.c:170-200`.
- **Rule:** as above; a Kraft sum above 1 is not a prefix code at all.
- **C behaviour:** builds decoding tables anyway. At some length `limit` exceeds the codes that
  fit, so some symbols' codewords are never decoded. Which bit strings decode to which symbol
  follows from how `BZ2_hbCreateDecodeTables` lays out `limit`, `base` and `perm`
  (`Bzip2.Spec.Huffman` describes it), not from the lengths alone.
- **Classification:** `suspected_bug`
- **Witness:** `wAllowOversubscribedHuffman`: lengths 1, 2, 1 for RUNA, RUNB and EOB (Kraft sum
  5/4); the block uses only RUNA and EOB, which this layout can decode.

### `allowLongRuns`

- **C:** `bzlib.c:584`, `659`, `754`, `799` (the run length is the count byte plus 4).
- **Rule:** RLE1 encodes runs of 4 to 255 equal bytes, so a count byte is at most 251. The
  writer ends a run at 255 bytes (`bzlib.c:276-277`).
- **C behaviour:** accepts any count byte, giving runs of up to 259 bytes.
- **Classification:** `benign_extension`
- **Witness:** `wAllowLongRuns`: 259 bytes `a` as four bytes and the count 255.

### `ignorePaddingBits`

- **C:** `decompress.c:601-609` (the decoder stops after the combined CRC);
  `compress.c:46-54` (the writer pads with zero bits).
- **Rule:** the bits after a stream's combined CRC, up to the byte boundary, are zero.
- **C behaviour:** never reads them; the next stream starts at the next byte.
- **Classification:** `spec_ambiguity`
- **Witness:** `wIgnorePaddingBits`: a stream whose padding bits are ones.

### `allowTrailingGarbage`

- **C:** `bzip2.c:531-543`.
- **Rule:** a file is one or more streams and nothing else.
- **C behaviour:** when the bytes after a complete stream do not begin with a valid header
  (`BZ_DATA_ERROR_MAGIC`), `bzip2 -d` warns "trailing garbage after EOF ignored" and succeeds
  with the output so far. Only the program does this; each library decoder reads a single
  stream and leaves what follows to its caller.
- **Classification:** `benign_extension`
- **Witness:** `wAllowTrailingGarbage`: a stream followed by a newline.

## Not deviations

Choices the format leaves to the writer. Strict accepts them, as C does:

- **Randomised blocks.** The flag is always 0 when written (`compress.c:639-648`), but blocks
  with it set are part of the format: earlier versions wrote them, and the decoder undoes them
  (`decompress.c:251`).
- **Code lengths 18 to 20.** This writer limits codes to 17 bits, while versions up to 1.0.2
  allowed 20 (`compress.c:446-447`); the decoder accepts 1..20 (`decompress.c:327`).
- **Any group count from 2 to 6.** The writer chooses it from the number of symbols
  (`compress.c:273-277`); the format allows any count in that range.
- **More selectors than the symbols need, up to 18002.** The writer uses exactly as many as
  there are groups of 50 symbols; those past the last group are never used. The decoder's
  comment (`decompress.c:299-301`) names writers that round the count up.
- **Bytes marked in use that never occur.** The map only needs to cover the bytes the block
  has.
- **Several streams back to back.** `bzip2 -d` decodes them all (`docs/surface-area.md` §8.4).
- **The order of checks, and which error a broken stream gets.** Strict mode decides only what
  is accepted. When it rejects a stream C accepts, the error is `.data` (`.magic` for trailing
  garbage).

The library API has its own departures from its manual (`docs/surface-area.md` §9), and from
one-shot decoding: fast mode does not report the output of a call that fails on corrupt data
(§2.2), and a full block can end differently under `BZ_RUN` than under a single `BZ_FINISH`
(§2.1). Those are behaviours of calls, not of what a stream means. The streaming models in
`Bzip2.Oracle.Stream` reproduce them, and they are not `Quirks` fields.
