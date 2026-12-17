import Png.Oracle.State

/-!
# Interlace handling of the progressive reader

The part of the reader that spreads an Adam7 pass row over the full width when the application
asked for interlace handling. It mirrors, of libpng 1.6.59 in its default `pnglibconf.h`
configuration (`PNG_READ_INTERLACING_SUPPORTED` and `PNG_READ_PACKSWAP_SUPPORTED` are defined,
`scripts/pnglibconf.h.prebuilt:68`, `scripts/pnglibconf.h.prebuilt:73`), as the progressive reader
(`png_process_data`) uses them:

* the four tables `png_pass_start`, `png_pass_inc`, `png_pass_ystart` and `png_pass_yinc`
  (`pngpread.c:38-44`; `pngrutil.c` has the same four, `pngrutil.c:29-35`);
* `png_do_read_interlace` (`pngrutil.c:3719-3959`), which repeats each pixel of a pass row
  `png_pass_inc[pass]` times, in place and from the right, so that the row has the width of the
  image; the application's `png_progressive_combine_row` then puts the pixels where they belong;
* `png_set_interlace_handling` (`pngtrans.c:126-138`).

## Choices

* The row is a `ByteArray` and the pointers `sp` and `dp` are offsets into it (`UInt64`, wrapping as
  a pointer difference does). The buffer is the reader's row buffer, bigger than the expanded row,
  and `doReadInterlace` returns the whole buffer: the bytes after the expanded row are not touched,
  and the application can observe them. The C code writes only inside the row buffer, which
  `png_read_start_row` makes large enough for the whole image width; here a read outside the buffer
  gives 0 and a write outside it is dropped, so that the function is total.
* `row != NULL && row_info != NULL` (`pngrutil.c:3724`) is always true, and so is
  `png_ptr != 0` in `png_set_interlace_handling`.
* The pass is an index into the tables, 0 to 6; a larger one gives 0 (C reads outside the table).
* The three packed depths (1, 2 and 4 bits: `pngrutil.c:3732-3792`, `pngrutil.c:3795-3856`,
  `pngrutil.c:3859-3919`) differ only in constants, which `expandPacked` and `writeRepeated` take
  as arguments; the loops are written once, as tail recursion on a counter that stands for `i`
  and `j`, instead of three times. The whole-byte depths (`default:`, `pngrutil.c:3922-3949`)
  copy `pixel_depth >> 3` bytes per pixel.
* `PNG_PACKSWAP` (`Transformation.packswap`) is not a transformation the oracle's reader sets
  (`png_set_packswap` is never called), but `transformations` is an argument of the C function and
  so of `doReadInterlace`, and its bit is honoured as in the C code.
-/

namespace Png.Oracle.Interlace

open Png.Oracle.State

/-- `png_pass_start` (`pngpread.c:38`; `pngrutil.c:29`): the first column of each pass, in a block
of 8 columns. -/
def passStart : Array UInt8 := #[0, 4, 0, 2, 0, 1, 0]

/-- `png_pass_inc` (`pngpread.c:40`; `pngrutil.c:31`): the distance between two pixels of a pass
row, in the image. -/
def passInc : Array UInt8 := #[8, 8, 4, 4, 2, 2, 1]

/-- `png_pass_ystart` (`pngpread.c:42`; `pngrutil.c:33`): the first row of each pass, in a block of
8 rows. -/
def passYStart : Array UInt8 := #[0, 0, 4, 0, 2, 0, 1]

/-- `png_pass_yinc` (`pngpread.c:44`; `pngrutil.c:35`): the distance between two rows of a pass, in
the image. -/
def passYInc : Array UInt8 := #[8, 8, 8, 4, 4, 2, 2]

/-- The byte at offset `p` of the row buffer; 0 outside it (C would read outside the buffer). -/
def getAt (row : ByteArray) (p : UInt64) : UInt8 :=
  if h : p.toNat < row.size then row.get p.toNat h else 0

/-- Sets the byte at offset `p` of the row buffer; nothing outside it (C would write outside the
buffer). -/
def setAt (row : ByteArray) (p : UInt64) (v : UInt8) : ByteArray :=
  if h : p.toNat < row.size then row.set p.toNat v h else row

/-- `PNG_ROWBYTES` (`pngpriv.h:754-757`): the bytes in a row of `width` pixels of `pixel_bits`
bits. -/
def pngRowbytes (pixelBits : UInt8) (width : UInt32) : UInt64 :=
  if pixelBits >= 8 then width.toUInt64 * (pixelBits.toUInt64 >>> 3)
  else (width.toUInt64 * pixelBits.toUInt64 + 7) >>> 3

/-- One destination pixel of the packed depths: the inner `for (j = 0; j < jstop; j++)` loop of
`png_do_read_interlace` (`pngrutil.c:3767-3781`, `pngrutil.c:3831-3845`, `pngrutil.c:3894-3908`): it
writes the value `v` `j` more times at `dshift` of the byte at `dp`, moving left, and returns the
row, `dp` and `dshift`. `keep` and `top` are the constants of the mask `keep >> (top - dshift)`,
`sEnd` and `sStart` the shift at which the byte is full and the one that starts the byte before it,
and `sInc` the step (it wraps for the negative step of `PNG_PACKSWAP`). -/
def writeRepeated (keep top sStart sEnd sInc : UInt32) (v : UInt8) :
    Nat → ByteArray → UInt64 → UInt32 → ByteArray × UInt64 × UInt32
  | 0, row, dp, dshift => (row, dp, dshift)
  | j + 1, row, dp, dshift =>
    let tmp : UInt32 := (getAt row dp).toUInt32 &&& (keep >>> (top - dshift))
    let tmp := tmp ||| (v.toUInt32 <<< dshift)
    let row := setAt row dp (tmp &&& 0xff).toUInt8
    if dshift == sEnd then writeRepeated keep top sStart sEnd sInc v j row (dp - 1) sStart
    else writeRepeated keep top sStart sEnd sInc v j row dp (dshift + sInc)

/-- The outer loop `for (i = 0; i < row_info->width; i++)` of the packed depths of
`png_do_read_interlace` (`pngrutil.c:3764-3791`, `pngrutil.c:3825-3855`, `pngrutil.c:3889-3918`):
`n` pixels are left to expand, read at `sp` and `sshift`, written from `dp` and `dshift`. `vmask` is
the mask of one pixel (`0x01`, `0x03`, `0x0f`) and `jstop` is `png_pass_inc[pass]`; the other
arguments are those of `writeRepeated`. -/
def expandPacked (keep top sStart sEnd sInc vmask : UInt32) (jstop : Nat) :
    Nat → ByteArray → UInt64 → UInt32 → UInt64 → UInt32 → ByteArray
  | 0, row, _, _, _, _ => row
  | n + 1, row, sp, sshift, dp, dshift =>
    let v : UInt8 := ((getAt row sp).toUInt32 >>> sshift &&& vmask).toUInt8
    let (row, dp, dshift) := writeRepeated keep top sStart sEnd sInc v jstop row dp dshift
    if sshift == sEnd then
      expandPacked keep top sStart sEnd sInc vmask jstop n row (sp - 1) sStart dp dshift
    else expandPacked keep top sStart sEnd sInc vmask jstop n row sp (sshift + sInc) dp dshift

/-- The inner loop of the whole-byte depths (`pngrutil.c:3941-3945`): the pixel `v` is written `j`
more times, from `dp` going left by `pb` bytes each time; returns the row. -/
def copyPixel (pb : UInt64) (v : ByteArray) :
    Nat → ByteArray → UInt64 → ByteArray × UInt64
  | 0, row, dp => (row, dp)
  | j + 1, row, dp =>
    let row := (List.range pb.toNat).foldl
      (fun row k => setAt row (dp + k.toUInt64) (getAt v k.toUInt64)) row
    copyPixel pb v j row (dp - pb)

/-- The whole-byte depths (`default:` of the `switch`, `pngrutil.c:3922-3949`): `n` pixels of `pb`
bytes are left to expand, read at `sp` and written, `jstop` times each, from `dp`, going left. -/
def expandBytes (pb : UInt64) (jstop : Nat) :
    Nat → ByteArray → UInt64 → UInt64 → ByteArray
  | 0, row, _, _ => row
  | n + 1, row, sp, dp =>
    let v := row.extract sp.toNat (sp.toNat + pb.toNat)
    let (row, dp) := copyPixel pb v jstop row dp
    expandBytes pb jstop n row (sp - pb) dp

/-- `png_do_read_interlace` (`pngrutil.c:3719-3959`): spreads the pass row at the start of `row`
over the width of the image, each pixel repeated `png_pass_inc[pass]` times, from the right, in
place.
`row_info` gets the new `width` and `rowbytes` (`pngrutil.c:3953-3954`). Bytes of `row` behind the
expanded row are left alone. `transformations` matters only for `PNG_PACKSWAP`, which changes the
order of the pixels in a byte. -/
def doReadInterlace (rowInfo : RowInfo) (row : ByteArray) (pass : UInt8)
    (transformations : UInt32) : RowInfo × ByteArray :=
  let jstop := (passInc.getD pass.toNat 0).toNat
  let finalWidth : UInt32 := rowInfo.width * (passInc.getD pass.toNat 0).toUInt32
  let w := rowInfo.width
  let swap := transformations &&& Transformation.packswap != 0
  let row : ByteArray :=
    match rowInfo.pixelDepth with
    | 1 =>
      let sp : UInt64 := ((w - 1) >>> 3).toUInt64
      let dp : UInt64 := ((finalWidth - 1) >>> 3).toUInt64
      if swap then
        expandPacked 0x7f7f 7 7 0 (0 - 1) 0x01 jstop w.toNat row sp ((w + 7) &&& 0x07)
          dp ((finalWidth + 7) &&& 0x07)
      else
        expandPacked 0x7f7f 7 0 7 1 0x01 jstop w.toNat row sp (7 - ((w + 7) &&& 0x07))
          dp (7 - ((finalWidth + 7) &&& 0x07))
    | 2 =>
      let sp : UInt64 := ((w - 1) >>> 2).toUInt64
      let dp : UInt64 := ((finalWidth - 1) >>> 2).toUInt64
      if swap then
        expandPacked 0x3f3f 6 6 0 (0 - 2) 0x03 jstop w.toNat row sp (((w + 3) &&& 0x03) <<< 1)
          dp (((finalWidth + 3) &&& 0x03) <<< 1)
      else
        expandPacked 0x3f3f 6 0 6 2 0x03 jstop w.toNat row sp
          ((3 - ((w + 3) &&& 0x03)) <<< 1) dp ((3 - ((finalWidth + 3) &&& 0x03)) <<< 1)
    | 4 =>
      let sp : UInt64 := ((w - 1) >>> 1).toUInt64
      let dp : UInt64 := ((finalWidth - 1) >>> 1).toUInt64
      if swap then
        expandPacked 0x0f0f 4 4 0 (0 - 4) 0x0f jstop w.toNat row sp (((w + 1) &&& 0x01) <<< 2)
          dp (((finalWidth + 1) &&& 0x01) <<< 2)
      else
        expandPacked 0x0f0f 4 0 4 4 0x0f jstop w.toNat row sp
          ((1 - ((w + 1) &&& 0x01)) <<< 2) dp ((1 - ((finalWidth + 1) &&& 0x01)) <<< 2)
    | pixelDepth =>
      let pb : UInt64 := (pixelDepth >>> 3).toUInt64
      expandBytes pb jstop w.toNat row ((w - 1).toUInt64 * pb) ((finalWidth - 1).toUInt64 * pb)
  ({ rowInfo with width := finalWidth, rowbytes := pngRowbytes rowInfo.pixelDepth finalWidth },
    row)

/-- `png_set_interlace_handling` (`pngtrans.c:126-138`): for an interlaced image sets
`PNG_INTERLACE` in `transformations` and returns the number of passes, 7; for the others it
changes nothing and returns 1. -/
def setInterlaceHandling {I : Zlib.Impl} : M I UInt8 := do
  let s ← get
  if s.interlaced != 0 then
    modify fun s => { s with transformations := s.transformations ||| Transformation.interlace }
    return 7
  return 1

end Png.Oracle.Interlace
