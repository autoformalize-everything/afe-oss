import Png.Oracle.Buffer

/-!
# The chunk layer: chunk headers, CRCs and the integers of a chunk

How the reader of libpng 1.6.59 (default `pnglibconf.h`) reads a chunk's header, runs the CRC over
its type and data, skips the data it does not use and checks the CRC at its end. The progressive
reader (`png_process_data`, `pngpread.c`) reads a header with `png_read_chunk_header` in
`png_push_read_chunk` (`pngpread.c:197`), for every chunk but the IDAT chunks after the first,
whose headers `png_push_read_IDAT` reads itself (`pngpread.c:412-418`, with `getUint31`,
`resetCrc` and `crcRead`); the sequential reader calls the same functions.

It mirrors:

* `png_get_uint_32` (`pngrutil.c:62-72`, and the macro `PNG_get_uint_32` of `png.h:2822-2826`
  that the default `PNG_USE_READ_MACROS` puts in its place) as `getUint32`, and
  `png_get_uint_31` (`pngrutil.c:40-49`) as `getUint31`;
* `png_sig_cmp` (`png.c:79-97`) as `sigCmp`;
* `check_chunk_name` (`pngrutil.c:152-177`) as `checkChunkName`, on the name as a `UInt32`, with
  the same arithmetic;
* zlib's `crc32(crc, buf, len)` as `crc32`;
* `png_reset_crc` (`png.c:139-144`) as `resetCrc` and `png_calculate_crc` (`png.c:151-200`) as
  `calculateCrc`;
* `png_read_chunk_header` (`pngrutil.c:182-222`) as `readChunkHeader`;
* `png_crc_read` (`pngrutil.c:225-233`) as `crcRead`, `png_crc_error` (`pngrutil.c:238-299`) as
  `crcError`, `png_crc_finish_critical` (`pngrutil.c:311-357`) as `crcFinishCritical` and
  `png_crc_finish` (`pngrutil.c:359-363`) as `crcFinish`;
* the macro `PNG_CHUNK_ANCILLARY` (`pngpriv.h:941`) as `chunkAncillary`, and
  `PNG_INFLATE_BUF_SIZE` (1024 in `scripts/pnglibconf.h.prebuilt`) as `inflateBufSize`.

## The CRC

`crc32` is zlib's `crc32` (zlib is not vendored; the project image has zlib 1.2.13): the CRC-32
of `png-3.md §5.5`, with the pre- and post-conditioning inside, so that `crc32 0` of no bytes is 0
and calls chain (`crc32 (crc32 c a) b = crc32 c (a ++ b)`). It is the oracle's own table-driven
implementation, one byte at a time (zlib works on several bytes at a time, which gives the same
value): the table of the reflected polynomial `0xEDB88320` and, per byte,
`c = table[(c ^ byte) & 0xff] ^ (c >> 8)`, the form of `png-3.md §D`. The oracle imports no
other layer, so it does not use the decoder's CRC; `libpng/proofs/crc` proves the two equal to
`Png.Spec.Crc.crc32`.

## Choices

* A `ByteArray` and an offset stand for a `png_const_bytep`. A byte past the end of the array
  reads as 0 (`getUint32`, `sigCmp`): in C that read is out of the buffer. The callers here never
  make one, except with input that ends early, which the push reader's callers check first
  (`PNG_PUSH_SAVE_BUFFER_IF_LT`).
* `png_calculate_crc` cuts its buffer into pieces of at most `(uInt)-1` bytes, a loop that only
  a buffer of 4 GiB or more goes round twice (`png.c:178-195`); because `crc32` chains, the
  pieces give the CRC of the whole buffer, so `calculateCrc` makes one call.
* `crcRead` gives the bytes it read (as `fillBuffer` does) instead of filling a caller's buffer.
* `sigCmp` gives `memcmp`'s result as the difference of the first two bytes that differ (as
  unsigned bytes), 0 if there is none. C only promises its sign; the callers only test it for 0.
* `io_state` (`PNG_IO_STATE_SUPPORTED`) is not kept by `PngStruct`, so its updates in
  `png_read_chunk_header` and `png_crc_error` are left out.
* The skip loop of `png_crc_finish_critical` is `crcFinishCritical.skipLoop`, recursive on the
  bytes left to skip.

## Edge cases

* `png_read_chunk_header` stores the new `chunk_name` before it checks anything, so its errors
  name the new chunk (`pngrutil.c:198`). The length is read by `png_get_uint_31`, which errors
  above `2^31 - 1` before the test `buf[0] >= 0x80` (`pngrutil.c:210-211`) is reached: that
  test's message, `bad header (invalid length)`, is never produced, but the test is kept as the
  C has it.
* `png_calculate_crc` and `png_crc_error` compute and compare no CRC for an ancillary chunk when
  both `PNG_FLAG_CRC_ANCILLARY_USE` and `PNG_FLAG_CRC_ANCILLARY_NOWARN` are set, and none for a
  critical chunk when `PNG_FLAG_CRC_CRITICAL_IGNORE` is set; the CRC is then not an error.
* On a CRC mismatch, `png_crc_finish_critical` warns (`CRC error`, a chunk warning) and returns
  1 for an ancillary chunk, or one handled as ancillary, unless `PNG_FLAG_CRC_ANCILLARY_NOWARN`
  is set; for a critical chunk it warns only if `PNG_FLAG_CRC_CRITICAL_USE` is set. Otherwise it
  is a chunk error (`pngrutil.c:345-351`). With the default flags (all clear) an ancillary chunk
  warns and a critical chunk errors.
* Handling a critical chunk as ancillary is cancelled when `PNG_FLAG_CRC_CRITICAL_IGNORE` is set
  (`pngrutil.c:336-338`): then no CRC was computed over it, so its CRC must not be compared.
-/

namespace Png.Oracle.Chunk

open Png.Oracle Png.Oracle.State Png.Oracle.Buffer

/-- `PNG_INFLATE_BUF_SIZE`: the size of the buffer `png_crc_finish_critical` skips data through
(1024 in the default `pnglibconf.h`, `scripts/pnglibconf.h.prebuilt`). -/
def inflateBufSize : UInt32 := 1024

/-- `PNG_UINT_31_MAX` (`png.h:647`): the largest length a chunk may have. -/
def uint31Max : UInt32 := 0x7fffffff

/-- `PNG_CHUNK_ANCILLARY(c)` (`pngpriv.h:941`): bit 5 of the first byte of the chunk name, the
ancillary bit (`png-3.md §5.4`). -/
def chunkAncillary (c : UInt32) : Bool :=
  ((1 : UInt32) &&& (c >>> 29)) != 0

/-- The byte at `i`, or 0 past the end of `buf` (the module doc says why). -/
def byteAt (buf : ByteArray) (i : Nat) : UInt8 :=
  buf[i]?.getD 0

/-- `png_get_uint_32` (`pngrutil.c:62-72`), as the macro `PNG_get_uint_32` (`png.h:2822-2826`):
the big-endian 32-bit integer at offset `off` of `buf`. -/
def getUint32 (buf : ByteArray) (off : Nat) : UInt32 :=
  ((byteAt buf off).toUInt32 <<< 24) +
  ((byteAt buf (off + 1)).toUInt32 <<< 16) +
  ((byteAt buf (off + 2)).toUInt32 <<< 8) +
  (byteAt buf (off + 3)).toUInt32

/-- `png_get_uint_31` (`pngrutil.c:40-49`): the big-endian integer at offset `off` of `buf`, which
must not be above `PNG_UINT_31_MAX`. -/
def getUint31 {I : Zlib.Impl} (buf : ByteArray) (off : Nat) : M I UInt32 := do
  let uval := getUint32 buf off
  if uval > uint31Max then
    error "PNG unsigned integer out of range"
  return uval

/-- The PNG signature, `png_signature` of `png_sig_cmp` (`png.c:82`). -/
def pngSignature : ByteArray := ⟨#[137, 80, 78, 71, 13, 10, 26, 10]⟩

/-- `memcmp(a + off, b + off, n)`: 0 if the `n` bytes from `off` are equal, else the difference of
the first two that are not. -/
def memcmp (a b : ByteArray) (off n : Nat) : Int := Id.run do
  for i in [off:off + n] do
    let x := byteAt a i
    let y := byteAt b i
    if x != y then
      return (x.toNat : Int) - y.toNat
  return 0

/-- `png_sig_cmp` (`png.c:79-97`): `memcmp` of the bytes `start` to `start + num_to_check` of `sig`
with the same bytes of the PNG signature, after `num_to_check` is clamped to the signature; -1 if
nothing is left to compare. -/
def sigCmp (sig : ByteArray) (start numToCheck : UInt64) : Int := Id.run do
  let mut numToCheck := numToCheck
  if numToCheck > 8 then
    numToCheck := 8
  else if numToCheck < 1 then
    return -1
  if start > 7 then
    return -1
  if start + numToCheck > 8 then
    numToCheck := 8 - start
  return memcmp sig pngSignature start.toNat numToCheck.toNat

/-- `check_chunk_name` (`pngrutil.c:152-177`): whether all four bytes of the chunk name are
letters, the third (the reserved bit, `png-3.md §5.4`) an upper-case one. -/
def checkChunkName (name : UInt32) : Bool := Id.run do
  let mut name := name
  name := name &&& ~~~0x20200020
  let mut t := (name &&& ~~~0x1f1f1f1f) ^^^ 0x40404040
  name := name - 0x41414141
  t := t ||| name
  name := name - 0x1919191a
  t := t ||| ~~~name
  return t &&& 0xe0e0e0e0 == 0

/-- The CRC table of zlib's `crc32` (`png-3.md §5.5`): entry `n` is the CRC register after the
eight bits of `n`, for the reflected polynomial `0xEDB88320`. -/
def crcTable : Vector UInt32 256 :=
  Vector.ofFn fun n => Id.run do
    let mut c := n.val.toUInt32
    for _ in [0:8] do
      c := if c &&& 1 != 0 then (0xedb88320 : UInt32) ^^^ (c >>> 1) else c >>> 1
    return c

/-- zlib's `crc32(crc, buf, len)`: the CRC-32 of `png-3.md §5.5` of the bytes of `buf`, continuing
from `crc`, the CRC of the bytes before them (0 for none); the conditioning is inside. -/
def crc32 (crc : UInt32) (buf : ByteArray) : UInt32 := Id.run do
  let mut c := ~~~crc
  for b in buf do
    let i := c.toUInt8 ^^^ b
    c := crcTable[i.toNat]'i.toNat_lt ^^^ (c >>> 8)
  return ~~~c

/-- `png_reset_crc` (`png.c:139-144`): the chunk's CRC starts over, at `crc32(0, Z_NULL, 0)`. -/
def resetCrc {I : Zlib.Impl} : M I Unit :=
  modify fun s => { s with crc := crc32 0 ByteArray.empty }

/-- `png_calculate_crc` (`png.c:151-200`): the chunk's CRC runs over `buf`, unless the flags say
that the CRC of a chunk of this class is not used. -/
def calculateCrc {I : Zlib.Impl} (buf : ByteArray) : M I Unit := do
  let s ← get
  let mut needCrc := true
  if chunkAncillary s.chunkName then
    if s.flags &&& Flag.crcAncillaryMask == Flag.crcAncillaryUse ||| Flag.crcAncillaryNowarn then
      needCrc := false
  else
    if s.flags &&& Flag.crcCriticalIgnore != 0 then
      needCrc := false
  -- `png.c:178-195`: one `crc32` call for the pieces of the C loop (the module doc says why).
  if needCrc && buf.size > 0 then
    set { s with crc := crc32 s.crc buf }

/-- `png_read_chunk_header` (`pngrutil.c:182-222`): the chunk's length and type, read; the type
becomes `chunk_name` and the CRC starts over it. Gives the length. -/
def readChunkHeader {I : Zlib.Impl} : M I UInt32 := do
  let buf ← readData 8
  let length ← getUint31 buf 0
  -- `PNG_CHUNK_FROM_STRING` (`pngpriv.h:923-924`) is `png_get_uint_32`'s arithmetic.
  let chunkName := getUint32 buf 4
  modify fun s => { s with chunkName := chunkName }
  resetCrc
  calculateCrc (buf.extract 4 8)
  if byteAt buf 0 >= 0x80 then
    chunkError "bad header (invalid length)"
  if !checkChunkName chunkName then
    chunkError "bad header (invalid type)"
  return length

/-- `png_crc_read` (`pngrutil.c:225-233`): the next `length` bytes of the chunk, read and run
through the CRC. -/
def crcRead {I : Zlib.Impl} (length : UInt32) : M I ByteArray := do
  let buf ← readData length.toNat
  calculateCrc buf
  return buf

/-- `png_crc_error` (`pngrutil.c:238-299`): the chunk's four CRC bytes, read; `true` if the CRC is
used and is not the one computed. -/
def crcError {I : Zlib.Impl} (handleAsAncillary : Bool) : M I Bool := do
  let s ← get
  let mut needCrc := true
  if handleAsAncillary || chunkAncillary s.chunkName then
    if s.flags &&& Flag.crcAncillaryMask == Flag.crcAncillaryUse ||| Flag.crcAncillaryNowarn then
      needCrc := false
  else
    if s.flags &&& Flag.crcCriticalIgnore != 0 then
      needCrc := false
  let crcBytes ← readData 4
  if needCrc then
    let crc := getUint32 crcBytes 0
    return crc != (← get).crc
  else
    return false

/-- `png_crc_finish_critical` (`pngrutil.c:311-357`): the `skip` bytes of the chunk left, read
through the CRC, then the CRC checked: a mismatch is a warning or an error as the flags and the
chunk's class (or `handleAsAncillary`) say. `true` if the CRC did not match. -/
def crcFinishCritical {I : Zlib.Impl} (skip : UInt32) (handleAsAncillary : Bool) : M I Bool := do
  skipLoop skip
  let handleAsAncillary :=
    if handleAsAncillary && (← get).flags &&& Flag.crcCriticalIgnore != 0 then false
    else handleAsAncillary
  if (← crcError handleAsAncillary) then
    let s ← get
    let warn :=
      if handleAsAncillary || chunkAncillary s.chunkName then
        s.flags &&& Flag.crcAncillaryNowarn == 0
      else
        s.flags &&& Flag.crcCriticalUse != 0
    if warn then
      chunkWarning "CRC error"
    else
      chunkError "CRC error"
    return true
  return false
where
  /-- The loop of `pngrutil.c:318-329`: `skip` bytes read through the CRC, at most
  `PNG_INFLATE_BUF_SIZE` at a time. -/
  skipLoop (skip : UInt32) : M I Unit := do
    if skip > 0 then
      let len := if inflateBufSize > skip then skip else inflateBufSize
      let _ ← crcRead len
      skipLoop (skip - len)
  termination_by skip.toNat
  decreasing_by
    rename_i hpos
    simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_zero] at hpos
    have hlen : 0 < len.toNat ∧ len.toNat ≤ skip.toNat := by
      simp only [len]
      split
      · omega
      · rename_i hc
        simp only [inflateBufSize, gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat] at hc ⊢
        omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hlen.2)]
    omega

/-- `png_crc_finish` (`pngrutil.c:359-363`): `crcFinishCritical` with the chunk's own class. -/
def crcFinish {I : Zlib.Impl} (skip : UInt32) : M I Bool :=
  crcFinishCritical skip false

end Png.Oracle.Chunk
