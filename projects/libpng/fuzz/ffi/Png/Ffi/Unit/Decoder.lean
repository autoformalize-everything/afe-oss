import Png.Spec.Quirks
import Png.Decoder.Decode
import Png.Oracle.App
import Png.Ffi.Zlib

/-!
# The unit harness `decoder`, Lean side: the decoder against the oracle

The Lean module of `fuzz/unit/decoder_diff.c`. The harness decodes one datastream three ways and
compares the canonical bytes of the outcomes (`docs/PLAN.md`, "How the decoder and the oracle
meet"): the decoder, written from the standard, under `Png.Spec.Quirks.libpng`; the oracle,
libpng's progressive reader mirrored in Lean, with the reference application; and, only when those
two differ, libpng itself through the C reference application (`libpng_app_decode`,
`fuzz/ffi/libpng_app.h`), to say which of the two is the odd one out. This module gives the C
harness the first two.

## The calls

Each takes the datastream as a `ByteArray` and returns the canonical bytes of its outcome as a
`ByteArray` (`[0]` for an error, else `[1]` and the image, `Png.Decoder.Outcome.encode`):

* `decoder input` is `Png.Decoder.Decode.decode Png.Ffi.Zlib.inflate Png.Spec.Quirks.libpng`
  on the bytes of `input`, encoded by `Png.Decoder.Outcome.encode`. The zlib is the real one
  (`Png.Ffi.Zlib.inflate`, the zlib libpng links), call by call, so that both sides see the same
  `inflate` results.
* `oracle input` is `Png.Oracle.App.decodeAll Png.Ffi.Zlib.real` on `input` (the whole input in
  one `png_process_data` call, `pngpread.c:49-62`, and the reference application), encoded by
  `Png.Oracle.Outcome.encode`.

## Choices

* The two calls are separate exports, so that the C harness can show each result on its own
  line and run them in either order. Their arguments are owned `ByteArray`s, and so are their
  results (`fuzz/README.md`, "Unit harnesses"); they are named after the module
  (`png_decoder_lean_...`), since the exports of all the harnesses share one namespace of C
  symbols.
* The decoder reads a `List UInt8` and both encodings are lists of bytes; the conversions to and
  from `ByteArray` are the only work done here. The harness bounds the work: it skips inputs above
  64 kB and those whose first IHDR claims more than `2 ^ 24` samples (`libpng_app_skip`).
* There are no `#guard`s here: both calls run zlib through the C shim of `Png.Ffi.Zlib`
  (`fuzz/ffi/zlib_shim.c`), which only the programs `fuzz/build.sh` links have. `build/ffi_smoke`
  checks that shim, and `tools/check_fuzz.py --build` runs the harness on `fuzz/corpus/seed`.
-/

namespace Png.Ffi.Unit.Decoder

/-- The canonical bytes of the decoder's outcome on the datastream `input`, under
`Quirks.libpng` with the real zlib. -/
def decoder (input : ByteArray) : ByteArray :=
  let outcome :=
    Png.Decoder.Decode.decode Png.Ffi.Zlib.inflate Png.Spec.Quirks.libpng input.toList
  (Png.Decoder.Outcome.encode outcome).toByteArray

/-- The canonical bytes of the oracle's outcome on the datastream `input`: the progressive reader
given the whole input in one call, and the reference application, with the real zlib. -/
def oracle (input : ByteArray) : ByteArray :=
  (Png.Oracle.Outcome.encode (Png.Oracle.App.decodeAll Png.Ffi.Zlib.real input)).toByteArray

/-- `decoder`, for `fuzz/unit/decoder_diff.c`. -/
@[export png_decoder_lean_decoder]
def exportDecoder (input : ByteArray) : ByteArray :=
  decoder input

/-- `oracle`, for `fuzz/unit/decoder_diff.c`. -/
@[export png_decoder_lean_oracle]
def exportOracle (input : ByteArray) : ByteArray :=
  oracle input

end Png.Ffi.Unit.Decoder
