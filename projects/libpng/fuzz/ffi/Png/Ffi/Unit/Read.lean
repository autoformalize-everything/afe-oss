import Png.Oracle.App
import Png.Oracle.Outcome
import Png.Ffi.Zlib

/-!
# `read_diff`: the oracle's half of the whole-datastream harness

The Lean module of `fuzz/unit/read_diff.c` (`docs/PLAN.md`, "How the decoder and the oracle meet").
The harness gives one datastream to libpng's reference application (`libpng_app_decode`: the
progressive reader, `png_process_data` once on the whole input) and to the oracle, and compares the
canonical bytes of the two outcomes (`Png.Oracle.Outcome.encode`). This module is what the C
harness calls for the oracle's bytes.

## What it computes

`decode fault input` is `Png.Oracle.Outcome.encode` of `Png.Oracle.App.decodeAll` on `input`, with
real zlib (`Png.Ffi.Zlib.real`, the zlib libpng links), as a `ByteArray`: `[0]` for an error, else
the image as `fuzz/ffi/libpng_app.h` describes it.

## The deliberately wrong oracle

The harness is itself tested by giving it an oracle that is wrong in one way at a time, so that
each kind of disagreement it reports can be seen to be found. `fault` is a byte the C harness reads
from the environment variable `AFE_FUZZ_READ_FAULT` (0 when it is not set):

* `0`: the oracle as it is;
* `1`: the oracle accepts and one sample of its image is flipped (`flipSample`): the images differ;
* `2`: the oracle rejects what it accepts (`reject`): libpng accepts and the oracle rejects;
* `3`: the oracle accepts what it rejects, as a 1 by 1 grey image (`invented`): libpng rejects and
  the oracle accepts.

Any other value is the oracle as it is.

## Choices

* The two inputs are one `ByteArray` and one byte, the export takes them as arguments, owned, and
  returns an owned `ByteArray`, as `fuzz/README.md` ("Unit harnesses") describes.
* The export is named after the module (`png_read_lean_decode`): the exports of all the harnesses
  share one namespace of C symbols.
* The fault is an argument, not state read from the environment by Lean, so that the module
  stays pure and the C side is the only one that reads the environment.
-/

namespace Png.Ffi.Unit.Read

open Png.Oracle

/-- The image `img` with its first sample flipped in its lowest bit (an image has at least one
sample, so this is always a change). -/
def flipSample (img : Outcome.Image) : Outcome.Image :=
  match img.samples with
  | [] => img
  | s :: rest => { img with samples := (s ^^^ 1) :: rest }

/-- The 1 by 1, 8-bit grey image of sample 0 that the oracle with fault 3 invents for an error. -/
def invented : Outcome.Image :=
  { width := 1, height := 1, bitDepth := 8, colorType := 0, interlaced := false, palette := [],
    trns := none, samples := [0] }

/-- The oracle's outcome on `input` with real zlib, spoilt in the way `fault` says (above). -/
def outcome (fault : UInt8) (input : ByteArray) : Option Outcome.Image :=
  match fault, App.decodeAll Png.Ffi.Zlib.real input with
  | 1, some img => some (flipSample img)
  | 2, some _ => none
  | 3, none => some invented
  | _, o => o

/-- The canonical bytes of the oracle's outcome on `input` (`outcome`), as a `ByteArray`. -/
def decode (fault : UInt8) (input : ByteArray) : ByteArray :=
  ⟨(Outcome.encode (outcome fault input)).toArray⟩

/-- `decode`, for the C harness. -/
@[export png_read_lean_decode]
def exportDecode (fault : UInt8) (input : ByteArray) : ByteArray :=
  decode fault input

end Png.Ffi.Unit.Read
