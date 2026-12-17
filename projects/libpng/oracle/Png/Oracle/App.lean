import Png.Oracle.Vm
import Png.Oracle.Outcome
import Png.Oracle.Interlace

/-!
# The reference application and the whole decode

libpng does not decode a PNG, it calls an application back, so "libpng's outcome" is defined by one
small application (`docs/PLAN.md`, section 3, "The reference application"). This module is that
application's half of the oracle: what it makes of the events of a run (`Png.Oracle.Vm.run`: the
calls of its callbacks and of its error and warning functions), and the two entry points that run
the progressive reader (`png_process_data`, `pngpread.c:49-62`) and then the application: `decode`
for any program of the VM, `decodeAll` for the whole input in one call. The reader is the
progressive one of libpng 1.6.59 in its default `pnglibconf.h` configuration, with the read struct
as left by `png_create_read_struct_2` (`pngread.c:61-70`): a benign error is a warning
(`png_benign_error`, `pngerror.c:308-319`), but an application error is an error
(`png_app_error`, `pngerror.c:351-356`), since only `png_set_benign_errors` sets
`PNG_FLAG_APP_ERRORS_WARN` (`pngset.c:1936-1938`) and the application does not call it. The result
is an `Option Png.Oracle.Outcome.Image`, whose `encode` is what the spec, the decoder and the C
application print, so that all of them are compared by `==` on bytes (`docs/PLAN.md`, "How the
decoder and the oracle meet").

## What is mirrored

No function of libpng: this is the code libpng calls. Its C counterpart, `fuzz/ffi/libpng_app.c`,
is written by the task `libpng/fuzz/ffi` from the same section of the plan, and the two must agree
on every input (`read-diff` fuzzes that). What the module mirrors of libpng is the interface the
application is called through and reads from:

* the three functions given to `png_set_progressive_read_fn` (`pngpread.c:922-935`), which libpng
  calls from `png_push_have_info`, `png_push_have_end` and `png_push_have_row`
  (`pngpread.c:883-903`) and which `png_struct` keeps as `info_fn`, `row_fn` and `end_fn`
  (`pngstruct.h:313-315`): here `infoFn`, `rowFn` and `endFn`, each the effect of one `Event`
  (`Png.Oracle.Rows` emits the event where libpng makes the call);
* the error function, which records the error (`png_error` does not return, `pngerror.c:38-49`),
  and the warning function, which does nothing;
* what the callbacks read from the info struct: `png_get_IHDR` (`pngget.c:937-979`) in the info
  callback, `png_get_PLTE` (`pngget.c:1130-1146`) and `png_get_tRNS` (`pngget.c:1211-1254`) in the
  end callback (`Png.Oracle.Rows.pushHaveEnd` gives the event what they return).

## What the application does

1. The info callback, the first time it is called, keeps the header that `png_get_IHDR` gives and
   calls `png_start_read_image` (`pngread.c:202-217`; `Png.Oracle.Rows.pushHaveInfo` makes the
   call). A second call of `png_start_read_image` is an application error (`pngread.c:212-215`), so
   a later call of the info callback, which a late IDAT provokes (departure 9, `docs/PLAN.md`,
   section 6), is ignored: `infoFn` keeps the first header only. The application calls no
   `png_set_*` of a read transform, so the rows arrive as stored, pass by pass for an interlaced
   image.
2. The row callback ignores a `NULL` row (`new_row`; libpng gives one, `pngpread.c:678`, only after
   `png_set_interlace_handling`) and keeps the others, with their row number and pass.
3. The end callback keeps the palette and the tRNS data of the info struct.
4. The outcome is an image only if there was no error, the info callback ran, the end callback ran
   and every row of the image arrived: `Recorded.image`. The last rule is the application's and
   not libpng's, which can finish without error having delivered fewer rows (`docs/PLAN.md`,
   section 3; `docs/surface-area/format.md`, section 4.5): libpng does not check that all the rows
   came, since after the image data a chunk that is not IDAT is an error only while the zlib
   stream has not ended (`pngpread.c:420-427`). An image whose data stops early is an unexpected
   end of the stream, which `png-3.md §13.1` says "may be regarded as a fatal error", and the rule
   is what lets the spec say that every `Quirks` rejects too little image data. The rows of the
   image are counted: the height for an image that is not interlaced, and for an interlaced one
   the sum over the passes (`png-3.md §8.1`) of the rows of each pass that has pixels.

## Where a pixel goes

A sample is `bit_depth` bits wide, the leftmost sample of a row in the high-order bits of its byte,
and a sixteen-bit sample is two bytes, the most significant first (`png-3.md §7.2`). The row of an
image that is not interlaced is the image's row `row_num`. A row of pass `pass` of an interlaced
image holds the pixels of that pass: its pixel `x_in` is the image's pixel at column
`PNG_COL_FROM_PASS_COL(x_in, pass)` and row `PNG_ROW_FROM_PASS_ROW(y_in, pass)`
(`png.h:2716-2719`), `y_in` being `row_num`, which is how `png.h:805-813` tells the application to
place them. Those macros, and `PNG_PASS_COLS` and `PNG_PASS_ROWS` (`png.h:2707-2710`) which count
the pixels and the rows, are the tables `png_pass_start`, `png_pass_inc`, `png_pass_ystart` and
`png_pass_yinc` that the reader uses (`pngpread.c:38-44`, `Png.Oracle.Interlace`):
`tests/Png/Test/OracleApp.lean` checks that on every pass. A pass without pixels does not arrive
(`png_read_push_finish_row` skips it, `pngpread.c:853-878`).

## The two entry points

`decodeAll` is the application of the plan: the whole input in one `png_process_data` call, the
column `Quirks.libpng` describes. `decode` takes any program of the VM (`Png.Oracle.Vm.chunked` is
the input in pieces of one size), and the outcome can depend on the chunking (`docs/PLAN.md`,
section 3, "Chunking"): a wrong Adler-32 in the IDAT that completes the image makes the call that
fills the last row fail before the row is processed (`pngpread.c:544-567`, the row is processed at
`pngpread.c:591-592`), so the last row is lost and the file is an error when it arrives whole; a
byte at a time, the call that fills the last row has not reached the Adler-32, the row is
delivered, and the error afterwards is a warning, "Truncated compressed data in IDAT"
(`pngpread.c:553-555`), so the same file is an image (`checks/oracle/app.lean`).

## Choices

* The application's state is `Recorded` and `assemble` runs the events through it: the events of a
  run are the calls of its callbacks, in order. The rows that arrive are kept, and nothing is
  allocated by the header's claim until `Recorded.image` has found that every row came, as the C
  application does not allocate by the header's claim either (`plan/tasks/fuzz/ffi/TASK.md`): a
  header that claims 10^12 samples is an error unless that many arrive.
* The header's numbers are `Nat`s, as in `Png.Oracle.Outcome.Image`, so counting rows and placing
  pixels do not wrap as `png_uint_32` arithmetic does; for the widths and heights libpng delivers
  (at most 10^6, `docs/PLAN.md`, section 1) the two agree.
* The event does not carry the channels of a pixel; they are those of `png_handle_IHDR`
  (`pngrutil.c:943-963`): 1 for colour types 0 and 3, 2 for 4, 3 for 2 and 4 for 6.
* A run without an error has at most one end callback (IEND ends the progressive reader's work,
  `pngpread.c:249-256`, `pngpread.c:133-137`); a run with an error is an error. `endFn` keeps what
  the last call gave, as a C application that stores into its state does.
* The header is as `png_check_IHDR` accepted it (`png.c:1961-2122`): a bit depth of 1, 2, 4, 8 or
  16 (`png.c:2044-2049`), a colour type of 0, 2, 3, 4 or 6 (`png.c:2051-2056`) and an interlace
  type below 2 (`png.c:2067-2071`). The functions here are total for any header, but mean
  something only for those.
* A row's bytes are `PNG_ROWBYTES(pixel_depth, iwidth)` of them (`pngpriv.h:754-757`); a sample
  that would lie beyond them is read as 0, where a C application would read outside the row. A
  row of a pass that does not exist (`pass > 6`), or at a place beyond the image, has no pixel in
  the image and is not placed, though it counts as a row that arrived. libpng delivers neither.
* A run in which the application had called `png_set_interlace_handling` (the VM's
  `Png.Oracle.Vm.Op.setInterlace`, which `push-vm` uses to compare traces, not an instruction of
  this application) gives rows spread over the image's width and numbered by image row
  (`pngpread.c:654-661`). `assemble` does not undo that, so the result for such a run is, in
  general, not an image of the file. `decode` is for the programs this application runs: the
  chunking of the input.
-/

namespace Png.Oracle.App

open Png.Oracle.State Png.Oracle.Outcome Png.Oracle.Interlace

/-! ## The header and the geometry of the image -/

/-- What the info callback read with `png_get_IHDR` (`pngget.c:937-979`) the first time it ran:
the width, the height, the bit depth, the colour type and whether the image is interlaced (the
interlace type is not 0: Adam7, `png-3.md §8.1`). -/
structure Header where
  /-- The width in pixels. -/
  width : Nat
  /-- The height in pixels. -/
  height : Nat
  /-- The number of bits per sample. -/
  bitDepth : Nat
  /-- The colour type. -/
  colorType : Nat
  /-- Whether the interlace type is not 0. -/
  interlaced : Bool
  deriving BEq, Repr

/-- The number of channels of a colour type, as `png_handle_IHDR` sets `png_struct::channels`
(`pngrutil.c:943-963`): one for a grey or an indexed image, three for a colour image, two and four
with an alpha channel; the C `default:` (an invalid colour type) is one channel. -/
def channels (colorType : Nat) : Nat :=
  match colorType with
  | 2 => 3
  | 4 => 2
  | 6 => 4
  | _ => 1

/-- `PNG_PASS_COLS(width, pass)` (`png.h:2709-2710`): the pixels in a row of the pass of an image
`width` pixels wide, which the tables `png_pass_start` and `png_pass_inc` give (`pngpread.c:38-40`,
`pngpread.c:865-868`). A pass that does not exist, 7 or more, has none. -/
def passCols (width pass : Nat) : Nat :=
  if pass < 7 then
    let inc := (passInc.getD pass 1).toNat
    (width + inc - 1 - (passStart.getD pass 0).toNat) / inc
  else 0

/-- `PNG_PASS_ROWS(height, pass)` (`png.h:2707-2708`): the rows of the pass of an image `height`
pixels high, which the tables `png_pass_ystart` and `png_pass_yinc` give (`pngpread.c:42-44`,
`pngpread.c:873-876`). A pass that does not exist, 7 or more, has none. -/
def passRows (height pass : Nat) : Nat :=
  if pass < 7 then
    let yinc := (passYInc.getD pass 1).toNat
    (height + yinc - 1 - (passYStart.getD pass 0).toNat) / yinc
  else 0

/-- The number of rows an image has, which is how many rows the application waits for: the height
of an image that is not interlaced; for an interlaced image the sum over the seven passes of the
rows of those that have pixels, as the reader skips the others (`pngpread.c:853-878`): some passes
of a small image are empty (`png-3.md §8.1`), and no filter type bytes are present in an empty
pass (`png-3.md §9.1`), so it has no data. -/
def Header.rowCount (h : Header) : Nat :=
  if h.interlaced then
    (List.range 7).foldl
      (fun n pass => if passCols h.width pass == 0 then n else n + passRows h.height pass) 0
  else h.height

/-! ## The rows -/

/-- A row that arrived with data: the arguments of the row callback, `row_fn(png_ptr, new_row,
row_num, pass)` (`pngpread.c:897-903`), when `new_row` is not `NULL`. -/
structure Row where
  /-- `row_num`: the row's number in its pass, which is the image's row number for an image that
  is not interlaced. -/
  number : UInt32
  /-- `pass`: 0 to 6 for an interlaced image, 0 for the others. -/
  pass : UInt8
  /-- The bytes of the row, `PNG_ROWBYTES(pixel_depth, iwidth)` of them (`pngpriv.h:754-757`),
  `iwidth` being the pixels of a row of the pass. -/
  data : Array UInt8
  deriving BEq, Repr

/-- The `k`-th sample of a row's bytes: `bitDepth` bits (1, 2, 4 or 8) at bit offset `k * bitDepth`,
the leftmost sample in the high-order bits of its byte, or two bytes, the more significant first,
for sixteen bits (`png-3.md §7.2`). A byte beyond the data is 0. -/
def sampleAt (data : Array UInt8) (bitDepth k : Nat) : Nat :=
  if bitDepth == 16 then
    (data.getD (2 * k) 0).toNat * 256 + (data.getD (2 * k + 1) 0).toNat
  else
    let bit := k * bitDepth
    ((data.getD (bit / 8) 0).toNat >>> (8 - bitDepth - bit % 8)) % 2 ^ bitDepth

/-- Where the pixels of a row of `pass` go in the image, as the first column, the distance between
two columns, the first row and the distance between two rows: for an interlaced image the pass's
(`png_pass_start`, `png_pass_inc`, `png_pass_ystart`, `png_pass_yinc`, `pngpread.c:38-44`), for
the others the whole image. `none` for a pass that does not exist. -/
def passPlace (interlaced : Bool) (pass : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if !interlaced then some (0, 1, 0, 1)
  else if pass < 7 then
    some ((passStart.getD pass 0).toNat, (passInc.getD pass 1).toNat,
      (passYStart.getD pass 0).toNat, (passYInc.getD pass 1).toNat)
  else none

/-- The samples of the image with the row `row` placed in them: pixel `x_in` of the row goes to
column `PNG_COL_FROM_PASS_COL(x_in, pass)` of row `PNG_ROW_FROM_PASS_ROW(row_num, pass)`
(`png.h:2716-2719`), each of its channels to the next place; the row is the image's row `row_num`
for an image that is not interlaced. `out` holds the `width * height * channels` samples of the
image, row by row. A row at no place in the image is not placed. -/
def placeRow (h : Header) (out : Array Nat) (row : Row) : Array Nat := Id.run do
  let ch := channels h.colorType
  let mut out := out
  match passPlace h.interlaced row.pass.toNat with
  | none => pure ()
  | some (x0, dx, y0, dy) =>
    let y := y0 + row.number.toNat * dy
    if y < h.height then
      for xIn in [0:(h.width + dx - 1 - x0) / dx] do
        let x := x0 + xIn * dx
        for c in [0:ch] do
          out := out.set! ((y * h.width + x) * ch + c) (sampleAt row.data h.bitDepth (xIn * ch + c))
  return out

/-- The `width * height * channels` samples of the image, row by row, from the rows that arrived:
each is placed by `placeRow`, a later one over an earlier at the same place. Samples that no
row gives are 0. -/
def place (h : Header) (rows : Array Row) : Array Nat :=
  rows.foldl (placeRow h) (Array.replicate (h.width * h.height * channels h.colorType) 0)

/-! ## The application -/

/-- What the application kept of a run: the state its callbacks write. -/
structure Recorded where
  /-- The header the info callback read the first time it ran; `none` before it ran. -/
  header : Option Header := none
  /-- The rows that arrived with data, in order. -/
  rows : Array Row := #[]
  /-- What the end callback read: `png_get_PLTE`'s palette and `png_get_tRNS`'s data; `none` until
  the end callback ran. -/
  finish : Option (Array Color × Option (Array UInt8)) := none
  /-- Whether the error function ran: libpng called `png_error`, which does not return. -/
  failed : Bool := false
  deriving BEq, Repr

/-- The application's info callback, `info_fn` (`pngpread.c:883-888`): the first time, the header
of `png_get_IHDR` is kept and `png_start_read_image` is called, which `Png.Oracle.Rows.pushHaveInfo`
does where it emits the event; the later times nothing is kept. -/
def infoFn (a : Recorded) (width height : UInt32) (bitDepth colorType interlaceType : UInt8) :
    Recorded :=
  match a.header with
  | some _ => a
  | none =>
    let h : Header :=
      { width := width.toNat, height := height.toNat, bitDepth := bitDepth.toNat,
        colorType := colorType.toNat, interlaced := interlaceType != 0 }
    { a with header := some h }

/-- The application's row callback, `row_fn` (`pngpread.c:897-903`): a `NULL` row is ignored, any
other is kept with its row number and pass. -/
def rowFn (a : Recorded) (rowNumber : UInt32) (pass : UInt8) (newRow : Option (Array UInt8)) :
    Recorded :=
  match newRow with
  | none => a
  | some data => { a with rows := a.rows.push { number := rowNumber, pass := pass, data := data } }

/-- The application's end callback, `end_fn` (`pngpread.c:890-895`): the palette of `png_get_PLTE`
and the data of `png_get_tRNS` are kept, and with them that the end was reached. -/
def endFn (a : Recorded) (palette : Array Color) (trns : Option (Array UInt8)) : Recorded :=
  { a with finish := some (palette, trns) }

/-- One event of the run as the call of the application's function it stands for: the info, row and
end callbacks; the error function, which records that libpng failed (the application's `setjmp`
catches the `longjmp` of `png_error`); and the warning function, which ignores what it is told. -/
def callback (a : Recorded) : Event → Recorded
  | .warning _ => a
  | .error _ => { a with failed := true }
  | .info width height bitDepth colorType interlaceType =>
    infoFn a width height bitDepth colorType interlaceType
  | .row rowNumber pass newRow => rowFn a rowNumber pass newRow
  | .finish palette trns => endFn a palette trns

/-- The image the application delivers, from what it kept: an error (`none`) unless the info
callback ran, no error was recorded, the end callback ran and exactly as many rows arrived as the
image has (`Header.rowCount`). Then the header's fields, the palette and the tRNS bytes of the end
callback, and the samples of the rows each at its place (`place`). -/
def Recorded.image (a : Recorded) : Option Image :=
  match a.header, a.finish with
  | some h, some (palette, trns) =>
    if !a.failed && a.rows.size == h.rowCount then
      some { width := h.width, height := h.height, bitDepth := h.bitDepth,
             colorType := h.colorType, interlaced := h.interlaced,
             palette := palette.toList.map fun c => (c.red, c.green, c.blue),
             trns := trns.map Array.toList, samples := (place h a.rows).toList }
    else none
  | _, _ => none

/-- The image the application delivers for the events of a run (`Png.Oracle.Vm.run`): the events
are run through the application's callbacks, in order, and `Recorded.image` makes the outcome from
what they kept. `none` is an error, of whatever cause. -/
def assemble (events : List Event) : Option Image :=
  (events.foldl callback {}).image

/-- The outcome of libpng's progressive reader on the zlib `I`, the program `prog` of the VM driving
`png_process_data` on `input`, and the application above: `assemble (Vm.run I prog input)`. -/
def decode (I : Zlib.Impl) (prog : List Vm.Op) (input : ByteArray) : Option Image :=
  assemble (Vm.run I prog input)

/-- The outcome of libpng's progressive reader fed the whole input in one `png_process_data` call
(`decode` with the program `FEEDALL`): the reference column of the quirk witnesses, and the oracle
side of the comparison of `libpng/fuzz/read-diff`. -/
def decodeAll (I : Zlib.Impl) (input : ByteArray) : Option Image :=
  decode I [Vm.Op.feedAll] input

end Png.Oracle.App
