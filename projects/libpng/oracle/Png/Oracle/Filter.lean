import Png.Oracle.State

/-!
# The oracle's read filters: `png_read_filter_row` and the routines it picks

libpng's row unfilters, the portable C versions, as the progressive reader (`png_process_data`)
runs them: `png_push_process_row` hands `png_read_filter_row` the row and the previous row
without their filter byte, `row_buf + 1` and `prev_row + 1` (`pngpread.c:624-625`), after its own
test that the filter byte is below `PNG_FILTER_VALUE_LAST` (`pngpread.c:621-627`; the error for a
filter byte of 5 and above is that caller's, not this module's). In the default `pnglibconf.h`
configuration `PNG_FILTER_OPTIMIZATIONS` is not defined, so the SIMD overrides installed by
`png_init_filter_functions` (`pngrutil.c:4149-4159`) are not mirrored (the fuzzers build libpng
without them).

Mirrored, one Lean function per C function and named after it without the `png_` prefix:
`png_read_filter_row_sub` is `readFilterRowSub`, `png_read_filter_row_up` is `readFilterRowUp`,
`png_read_filter_row_avg` is `readFilterRowAvg`, `png_read_filter_row_paeth_1byte_pixel` is
`readFilterRowPaeth1byte`, `png_read_filter_row_paeth_multibyte_pixel` is
`readFilterRowPaethMultibyte`, `png_init_filter_functions` is `initFilterFunctions` and
`png_read_filter_row` is `readFilterRow`.

## In place, and the choices made

The C routines work in place on `row`. Here each takes the row and the previous row as
`ByteArray`s and returns the new row; it has the size of the input row, and the input is not
touched. The arithmetic is C's: bytes widen to `int` (`Int32`), sums and differences are formed
in `int`, and the result is truncated to a byte. `bpp` is `(pixel_depth + 7) >> 3` computed in
`int` (`pixel_depth` is a `png_byte`, so `255 + 7` does not wrap), and `rowbytes` is a `size_t`.

Every routine reads `row_info` for `rowbytes` and `pixel_depth`, and works on the first
`rowbytes` bytes of `row`. A caller always has `rowbytes = PNG_ROWBYTES(pixel_depth, width)`, at
least one byte, and buffers of at least that size (`png_read_start_row` allocates `row_buf` and
`prev_row` for the largest row); where they are not, the C code reads and writes out of bounds
(undefined). Here a read outside a buffer gives 0 and a write outside the row is dropped, so the
functions are total and keep the size of `row`.

The choice of routine, `png_init_filter_functions`, runs once per image in C, the first time a
filter byte above 0 is seen (`pp->read_filter[0] == NULL`, `pngrutil.c:4172-4173`) and keeps it
in `png_struct`. It depends only on `pp->pixel_depth` (`pngrutil.c:4137`), so `readFilterRow`
recomputes it from `row_info.pixel_depth`, which `png_push_process_row` sets from
`png_ptr->pixel_depth` (`pngpread.c:618`): the same value for every row of an image.
-/

namespace Png.Oracle.Filter

open Png.Oracle.State (RowInfo)

/-- The type of the row routines, the elements of `png_struct`'s `read_filter`,
`void (*)(png_row_infop, png_bytep, png_const_bytep)` (`pngstruct.h:461-462`), with the row
returned instead of changed in place. -/
abbrev ReadFilter := RowInfo → ByteArray → ByteArray → ByteArray

/-- `bpp`, bytes per complete pixel: `(pixel_depth + 7) >> 3` in `int`
(`pngrutil.c:3968`, `pngrutil.c:4003`, `pngrutil.c:4078`, `pngrutil.c:4137`). -/
def bytesPerPixel (info : RowInfo) : Nat :=
  (info.pixelDepth.toNat + 7) >>> 3

/-- The byte at `i` as an `int`; 0 outside the buffer, where the C code would read out of
bounds. -/
def byteAt (a : ByteArray) (i : Nat) : Int32 :=
  if h : i < a.size then Int32.ofNat a[i].toNat else 0

/-- The conversion `(png_byte)x` of an `int`: its low eight bits. -/
def toByte (x : Int32) : UInt8 :=
  (x.toInt % 256).toNat.toUInt8

/-- `*rp = (png_byte)(...)`: store the byte `x` at `i`; dropped outside the row. -/
def store (row : ByteArray) (i : Nat) (x : Int32) : ByteArray :=
  row.set! i (toByte x)

/-- The loop of `png_read_filter_row_sub` (`pngrutil.c:3973-3977`): from byte `i`, `fuel` more
bytes, each plus the byte `bpp` before it. -/
def readFilterRowSub.loop (bpp : Nat) (row : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    -- `*rp = (png_byte)(((int)(*rp) + (int)(*(rp-bpp))) & 0xff)` (`pngrutil.c:3975`)
    readFilterRowSub.loop bpp (store row i (byteAt row i + byteAt row (i - bpp))) (i + 1) fuel

/-- `png_read_filter_row_sub` (`pngrutil.c:3962-3978`), filter type 1: each byte plus the byte
`bpp` before it, from the second pixel on. The previous row is not used
(`PNG_UNUSED(prev_row)`, `pngrutil.c:3971`). Works in place in C; here the new row is returned. -/
def readFilterRowSub (info : RowInfo) (row : ByteArray) (_prevRow : ByteArray) : ByteArray :=
  let istop := info.rowbytes.toNat
  let bpp := bytesPerPixel info
  readFilterRowSub.loop bpp row bpp (istop - bpp)

/-- The loop of `png_read_filter_row_up` (`pngrutil.c:3989-3993`): from byte `i`, `fuel` more
bytes, each plus the byte above it. -/
def readFilterRowUp.loop (prevRow : ByteArray) (row : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    -- `*rp = (png_byte)(((int)(*rp) + (int)(*pp++)) & 0xff)` (`pngrutil.c:3991`)
    readFilterRowUp.loop prevRow (store row i (byteAt row i + byteAt prevRow i)) (i + 1) fuel

/-- `png_read_filter_row_up` (`pngrutil.c:3980-3994`), filter type 2: each byte plus the byte
above it. Works in place in C; here the new row is returned. -/
def readFilterRowUp (info : RowInfo) (row : ByteArray) (prevRow : ByteArray) : ByteArray :=
  readFilterRowUp.loop prevRow row 0 info.rowbytes.toNat

/-- The first loop of `png_read_filter_row_avg` (`pngrutil.c:4006-4012`), the first pixel: from
byte `i`, `fuel` more bytes, each plus half the byte above it. -/
def readFilterRowAvg.first (prevRow : ByteArray) (row : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    -- `*rp = (png_byte)(((int)(*rp) + ((int)(*pp++) / 2 )) & 0xff)` (`pngrutil.c:4008-4009`)
    readFilterRowAvg.first prevRow (store row i (byteAt row i + byteAt prevRow i / 2)) (i + 1) fuel

/-- The second loop of `png_read_filter_row_avg` (`pngrutil.c:4014-4020`), the rest of the row:
from byte `i`, `fuel` more bytes, each plus the floor of the mean of the byte `bpp` before it
and the byte above it. -/
def readFilterRowAvg.rest (bpp : Nat) (prevRow : ByteArray) (row : ByteArray) (i : Nat) :
    Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    -- `*rp = (png_byte)(((int)(*rp) + (int)(*pp++ + *(rp-bpp)) / 2 ) & 0xff)`
    -- (`pngrutil.c:4016-4017`)
    readFilterRowAvg.rest bpp prevRow
      (store row i (byteAt row i + (byteAt prevRow i + byteAt row (i - bpp)) / 2)) (i + 1) fuel

/-- `png_read_filter_row_avg` (`pngrutil.c:3996-4021`), filter type 3: each byte plus the floor of
the mean of the byte `bpp` before it and the byte above it; in the first pixel the byte before is
taken as 0 and only half of the one above counts. Works in place in C; here the new row is
returned. `istop = rowbytes - bpp` is a `size_t` subtraction (`pngrutil.c:4004`; natural
subtraction here, so 0 where C wraps, which a row of at least one pixel never does); the second loop
runs `istop` times from byte `bpp`, so that the loops together cover `rowbytes` bytes. -/
def readFilterRowAvg (info : RowInfo) (row : ByteArray) (prevRow : ByteArray) : ByteArray :=
  let bpp := bytesPerPixel info
  let istop := info.rowbytes.toNat - bpp
  readFilterRowAvg.rest bpp prevRow (readFilterRowAvg.first prevRow row 0 bpp) bpp istop

/-- `abs` as the C code spells it without `PNG_USE_ABS`: `p < 0 ? -p : p`
(`pngrutil.c:4051`, `pngrutil.c:4109`). -/
def cAbs (p : Int32) : Int32 :=
  if p < 0 then -p else p

/-- The choice of predictor in both Paeth routines, from `a` (left), `b` (above) and `c` (above
left): `p = b - c`, `pc = a - c`, `pa = |p|`, `pb = |pc|`, `pc = |p + pc|`, then `b` if `pb < pa`
and `c` if `pc` is below the least so far (`pngrutil.c:4041-4063`, `pngrutil.c:4097-4118`). It
returns `a` itself where no other predictor is strictly closer. -/
def paethPredictor (a b c : Int32) : Int32 :=
  let p := b - c
  let pc := a - c
  let pa := cAbs p
  let pb := cAbs pc
  let pc := cAbs (p + pc)
  let (pa, a) := if pb < pa then (pb, b) else (pa, a)
  if pc < pa then c else a

/-- The loop of `png_read_filter_row_paeth_1byte_pixel` (`pngrutil.c:4036-4071`) over the
remaining bytes from byte `i`, carrying the left neighbour `a` and the upper-left one `c`. -/
def readFilterRowPaeth1byte.loop (prevRow : ByteArray) (row : ByteArray) (i : Nat) (a c : Int32) :
    Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    let a := Int32.ofInt (a.toInt % 256) -- `a &= 0xff` (`pngrutil.c:4040`)
    let b := byteAt prevRow i
    let a := paethPredictor a b c
    -- `c = b; a += *row; *row++ = (png_byte)a` (`pngrutil.c:4068-4070`)
    let a := a + byteAt row i
    readFilterRowPaeth1byte.loop prevRow (store row i a) (i + 1) a b fuel

/-- `png_read_filter_row_paeth_1byte_pixel` (`pngrutil.c:4023-4072`), filter type 4 for one-byte
pixels: each byte plus the Paeth predictor of its left, upper and upper-left neighbours; the first
byte has no left or upper-left neighbour and is the byte plus the one above it
(`pngrutil.c:4030-4033`). It always processes the first byte, as the C code does (a row of
`rowbytes = 0` is out of bounds there). The left neighbour is carried in `a` from the previous
iteration, and the upper-left one in `c` (`pngrutil.c:4068-4070`). Works in place in C; here the
new row is returned. -/
def readFilterRowPaeth1byte (info : RowInfo) (row : ByteArray) (prevRow : ByteArray) :
    ByteArray :=
  let rpEnd := info.rowbytes.toNat
  -- first pixel/byte (`pngrutil.c:4031-4033`)
  let c := byteAt prevRow 0
  let a := byteAt row 0 + c
  let row := store row 0 a
  readFilterRowPaeth1byte.loop prevRow row 1 a c (rpEnd - 1)

/-- The first loop of `png_read_filter_row_paeth_multibyte_pixel` (`pngrutil.c:4084-4088`), the
first pixel: from byte `i`, `fuel` more bytes, each plus the byte above it. -/
def readFilterRowPaethMultibyte.first (prevRow : ByteArray) (row : ByteArray) (i : Nat) :
    Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    -- `int a = *row + *prev_row++; *row++ = (png_byte)a` (`pngrutil.c:4086-4087`)
    readFilterRowPaethMultibyte.first prevRow (store row i (byteAt row i + byteAt prevRow i))
      (i + 1) fuel

/-- The second loop of `png_read_filter_row_paeth_multibyte_pixel` (`pngrutil.c:4093-4122`), the
rest of the row: from byte `i`, `fuel` more bytes, each plus the Paeth predictor of the byte `bpp`
before it (`a`), the byte above (`b`) and the byte `bpp` before that (`c`). -/
def readFilterRowPaethMultibyte.rest (bpp : Nat) (prevRow : ByteArray) (row : ByteArray)
    (i : Nat) : Nat → ByteArray
  | 0 => row
  | fuel + 1 =>
    let c := byteAt prevRow (i - bpp)
    let a := byteAt row (i - bpp)
    let b := byteAt prevRow i
    let a := paethPredictor a b c
    readFilterRowPaethMultibyte.rest bpp prevRow (store row i (a + byteAt row i)) (i + 1) fuel

/-- `png_read_filter_row_paeth_multibyte_pixel` (`pngrutil.c:4074-4123`), filter type 4 for pixels
of two or more bytes: the first pixel is each byte plus the one above it
(`pngrutil.c:4084-4088`), then each byte plus the Paeth predictor of the byte `bpp` before it
(`a`, already unfiltered), the byte above (`b`) and the byte `bpp` before that (`c`)
(`pngrutil.c:4091-4122`). Works in place in C; here the new row is returned. -/
def readFilterRowPaethMultibyte (info : RowInfo) (row : ByteArray) (prevRow : ByteArray) :
    ByteArray :=
  let bpp := bytesPerPixel info
  let rowbytes := info.rowbytes.toNat
  readFilterRowPaethMultibyte.rest bpp prevRow (readFilterRowPaethMultibyte.first prevRow row 0 bpp)
    bpp (rowbytes - bpp)

/-- `png_init_filter_functions` (`pngrutil.c:4125-4160`): the table `pp->read_filter` for the
filter types 1 to 4 (index `filter - 1`): `sub`, `up`, `avg`, and Paeth by the one-byte routine if
`bpp = (pixel_depth + 7) >> 3` is 1 and by the multi-byte routine otherwise
(`pngrutil.c:4142-4147`). The `PNG_FILTER_OPTIMIZATIONS` hook (`pngrutil.c:4149-4159`) is not
compiled in the default configuration. -/
def initFilterFunctions (pixelDepth : UInt8) : Array ReadFilter :=
  let bpp := (pixelDepth.toNat + 7) >>> 3
  #[readFilterRowSub, readFilterRowUp, readFilterRowAvg,
    if bpp == 1 then readFilterRowPaeth1byte else readFilterRowPaethMultibyte]

/-- `png_read_filter_row` (`pngrutil.c:4162-4177`): undo the filter `filter` on `row`, given the
previous row `prior`, neither with its filter byte, and return the new row. Filter 0 (none) and
values of 5 and above do nothing (`pngrutil.c:4170`, the test
`filter > PNG_FILTER_VALUE_NONE && filter < PNG_FILTER_VALUE_LAST`); the progressive reader
rejects the latter before calling (`pngpread.c:623-627`). Works in place in C; here the new row is
returned. The `png_struct` argument is replaced by `initFilterFunctions info.pixelDepth`. -/
def readFilterRow (info : RowInfo) (row : ByteArray) (prior : ByteArray) (filter : UInt8) :
    ByteArray :=
  if 0 < filter ∧ filter < 5 then
    match (initFilterFunctions info.pixelDepth)[(filter - 1).toNat]? with
    | some f => f info row prior
    | none => row
  else row

end Png.Oracle.Filter
