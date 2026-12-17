import Png.Oracle.Rows
import Png.Ffi.Unit.Bytes

/-!
# The Lean side of the `rows` unit harness

`fuzz/unit/rows_diff.c` compares libpng's row and pass geometry with `Png.Oracle.Rows` and
`Png.Oracle.Interlace`: the values `png_read_start_row` computes from an image header
(`pngrutil.c:4412-4688`), the stepping of `png_read_push_finish_row` after each row
(`pngpread.c:838-881`), and the expansion `png_do_read_interlace` makes of an Adam7 row
(`pngrutil.c:3719-3959`). This module runs the oracle's counterparts, `readStartRow`,
`readPushFinishRow` and `doReadInterlace`, on the same header and hands the results back as
`ByteArray`s of words (`Png.Ffi.Unit.Bytes`). The input layout, the preconditions and what the C
side does are in the header comment of `rows_diff.c`.

## The calls

* `png_rows_lean_start` takes the parameter words (below) and returns the start record, the ten
  words `startWords` lists, read from the state after `readStartRow`.
* `png_rows_lean_steps` takes the parameter words and returns the four words `(pass, row_number,
  num_rows, iwidth)` of the state after each `readPushFinishRow` call, in order.
* `png_rows_lean_expand` takes the parameter words and the bytes of the input that follow the
  header, and returns, for each call of the stepping at which `png_pass_inc` applies, the row
  after `doReadInterlace`: its `width` and `rowbytes` as two words, then the whole row buffer.

The parameter words are `width`, `height`, `color_type`, `bit_depth`, `interlaced` and
`transformations`, the last as libpng's bits (`PNG_INTERLACE` and `PNG_PACKSWAP`, `pngpriv.h`), so
that a wrong constant in the oracle shows up as a difference.

## Choices

* `readStartRow` claims the zstream (`pngrutil.c:4684-4685`), which needs a `Zlib.Impl`. It never
  inflates here, so `noZlib` is an `Impl` that never does anything, and the harness does not
  depend on the zlib shim.
* The header fields are set as `png_handle_IHDR` sets them in the read struct
  (`pngrutil.c:933-967`): `channels` from the colour type, `pixel_depth` and `rowbytes` from them.
* The loop of `steps` and `expand` is the harness's, not the C functions': it stops when `pass` is
  7, at `maxCalls` calls at the latest (`70 * 70 * 7`, as the harness), and, since the `pass` of a
  non-interlaced image never leaves 0, after `height + 1` calls for such an image: one call past
  the last row shows that the row number keeps counting and `pass` does not move
  (`pngpread.c:841-842`). The C side applies the same rule.
* A row's buffer is `PNG_ROWBYTES(pixel_depth, iwidth * png_pass_inc[pass])` bytes (the width
  `png_do_read_interlace` writes, `pngrutil.c:3728`) and `slack` more, zero but for the pass row
  at its start. The whole buffer is returned, so that a byte written outside the expanded row
  is a difference.
-/

namespace Png.Ffi.Unit.Rows

open Png.Oracle.State Png.Oracle.Rows Png.Oracle.Interlace

/-- A `Zlib.Impl` that does nothing: the harness never inflates. -/
def noZlib : Png.Oracle.Zlib.Impl where
  State := Unit
  init := ()
  reset := fun _ => ()
  inflate := fun _ _ _ => ({ code := .ok, used := 0, out := ByteArray.empty, msg := none }, ())

/-- The most calls of `readPushFinishRow` the harness makes: `70 * 70 * 7`, an image of 70 rows
of 70 columns and the seven passes. -/
def maxCalls : Nat := 70 * 70 * 7

/-- The bytes of a row buffer after the expanded row: zero in both programs. -/
def slack : Nat := 16

/-- The fields of the parameter words. -/
structure Params where
  /-- `png_struct::width`. -/
  width : UInt32
  /-- `png_struct::height`. -/
  height : UInt32
  /-- `png_struct::color_type`. -/
  colorType : UInt8
  /-- `png_struct::bit_depth`. -/
  bitDepth : UInt8
  /-- `png_struct::interlaced`. -/
  interlaced : UInt8
  /-- `png_struct::transformations`. -/
  transformations : UInt32

/-- The parameter words of `rows_diff.c`: `width`, `height`, `color_type`, `bit_depth`,
`interlaced` and `transformations`. -/
def Params.ofWords (b : ByteArray) : Params :=
  let w := Png.Ffi.Unit.Bytes.words b
  { width := (w.getD 0 0).toUInt32, height := (w.getD 1 0).toUInt32,
    colorType := (w.getD 2 0).toUInt8, bitDepth := (w.getD 3 0).toUInt8,
    interlaced := (w.getD 4 0).toUInt8, transformations := (w.getD 5 0).toUInt32 }

/-- The channels of a colour type, as `png_handle_IHDR` counts them (`pngrutil.c:943-965`); an
invalid colour type has one. -/
def channelsOf (colorType : UInt8) : UInt8 :=
  match colorType with
  | 2 => 3
  | 4 => 2
  | 6 => 4
  | _ => 1

/-- The read struct `png_handle_IHDR` leaves for the header `p` (`pngrutil.c:933-967`), with the
transformations the application set. -/
def initial (p : Params) : PngStruct noZlib :=
  let channels := channelsOf p.colorType
  let pixelDepth := p.bitDepth * channels
  { PngStruct.init noZlib {} with
    width := p.width
    height := p.height
    bitDepth := p.bitDepth
    colorType := p.colorType
    interlaced := p.interlaced
    channels := channels
    pixelDepth := pixelDepth
    rowbytes := pngRowbytes pixelDepth p.width
    transformations := p.transformations }

/-- `png_read_start_row` on the read struct of `p`; the state after it. -/
def started (p : Params) : PngStruct noZlib :=
  (run (readStartRow (I := noZlib)) (initial p)).2

/-- The words `(pass, row_number, num_rows, iwidth)` of a state. -/
def tuple (s : PngStruct noZlib) : Array Nat :=
  #[s.pass.toNat, s.rowNumber.toNat, s.numRows.toNat, s.iwidth.toNat]

/-- The start record: the tuple, then `maximum_pixel_depth`, `transformed_pixel_depth`, the size
of the row buffers (`old_big_row_buf_size`: `row_bytes + 48`, `pngrutil.c:4608-4645`), the owner of
the zstream (`png_IDAT`, `pngrutil.c:4684`), whether `PNG_FLAG_ROW_INIT` is set
(`pngrutil.c:4687`) and the `PNG_INTERLACE` bit of `transformations`. -/
def startWords (s : PngStruct noZlib) : Array Nat :=
  tuple s ++ #[s.maximumPixelDepth.toNat, s.transformedPixelDepth.toNat, s.rowBuf.size,
    s.zowner.toNat, if s.flags &&& Flag.rowInit != 0 then 1 else 0,
    (s.transformations &&& Transformation.interlace).toNat]

/-- Whether the harness calls `png_do_read_interlace` for the row the state is at: an interlaced
image with `PNG_INTERLACE` and a pass below 6 (`pngpread.c:656-661`). -/
def expands (s : PngStruct noZlib) : Bool :=
  s.interlaced != 0 && s.transformations &&& Transformation.interlace != 0 && s.pass < 6

/-- The number of calls of `readPushFinishRow` the harness makes: until `pass` is 7, `maxCalls` at
most, and `height + 1` for a non-interlaced image. -/
def callLimit (s : PngStruct noZlib) : Nat :=
  if s.interlaced != 0 then maxCalls else min maxCalls (s.height.toNat + 1)

/-- The run: for each call, the state it starts at and the state after it, in order. -/
def calls (p : Params) : Array (PngStruct noZlib × PngStruct noZlib) := Id.run do
  let mut s := started p
  let limit := callLimit s
  let mut out := #[]
  for _ in [0:limit] do
    if s.pass ≥ 7 then break
    let t := (run (readPushFinishRow (I := noZlib)) s).2
    out := out.push (s, t)
    s := t
  return out

/-- The start record of `p`, as words. -/
def start (p : Params) : ByteArray :=
  Png.Ffi.Unit.Bytes.ofNats (startWords (started p))

/-- The tuples after each call, as words. -/
def steps (p : Params) : ByteArray :=
  Png.Ffi.Unit.Bytes.ofNats ((calls p).foldl (fun acc (_, t) => acc ++ tuple t) #[])

/-- The row buffer of the call that starts at `s`: the `PNG_ROWBYTES(pixel_depth, iwidth)` bytes of
the pass row from `data` at `pos` (0 past its end), then zeros up to the expanded row and
`slack`. -/
def rowBuffer (s : PngStruct noZlib) (data : ByteArray) (pos : Nat) : ByteArray :=
  let inc := passIncAt s.pass
  let irowbytes := (pngRowbytes s.pixelDepth s.iwidth).toNat
  let size := (pngRowbytes s.pixelDepth (s.iwidth * inc)).toNat + slack
  ByteArray.mk <| Array.ofFn (n := size) fun i =>
    if i.val < irowbytes then data.get! (pos + i.val) else 0

/-- The expanded rows of `p` over the input bytes `data`, as `rows_diff.c` lists them. -/
def expand (p : Params) (data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  for (s, _) in calls p do
    if expands s then
      let rowInfo : RowInfo :=
        { width := s.iwidth, rowbytes := pngRowbytes s.pixelDepth s.iwidth,
          colorType := s.colorType, bitDepth := s.bitDepth, channels := s.channels,
          pixelDepth := s.pixelDepth }
      let (info, row) := doReadInterlace rowInfo (rowBuffer s data pos) s.pass s.transformations
      out := Png.Ffi.Unit.Bytes.pushWord out info.width.toNat
      out := Png.Ffi.Unit.Bytes.pushWord out info.rowbytes.toNat
      out := out ++ row
      pos := pos + rowInfo.rowbytes.toNat
  return out

/-- `png_rows_lean_start`: the start record (`start`) for the parameter words `params`. -/
@[export png_rows_lean_start]
def exportStart (params : ByteArray) : ByteArray := start (Params.ofWords params)

/-- `png_rows_lean_steps`: the tuples after each call (`steps`) for the parameter words
`params`. -/
@[export png_rows_lean_steps]
def exportSteps (params : ByteArray) : ByteArray := steps (Params.ofWords params)

/-- `png_rows_lean_expand`: the expanded rows (`expand`) for the parameter words `params` and the
input bytes `data`. -/
@[export png_rows_lean_expand]
def exportExpand (params data : ByteArray) : ByteArray := expand (Params.ofWords params) data

end Png.Ffi.Unit.Rows
