import Png.Oracle.Vm
import Png.Ffi.Zlib

/-!
# `push_vm_diff`: the oracle's half of the stateful harness

The Lean module of `fuzz/unit/push_vm_diff.c` (`docs/PLAN.md`, "The VM"). The harness runs a
byte-coded program on a datastream twice: through libpng's progressive reader (`vm_run`,
`fuzz/vm/vm.c`) and through the oracle's VM (`Png.Oracle.Vm.run`, which mirrors
`png_process_data`, `pngpread.c:49-62`, and what the application's callbacks, error function and
warning function saw). Each side writes its trace as bytes, in the format of the PLAN, and the
harness compares them. This module is what the C harness calls for the oracle's trace.

## What it computes

`trace prog input` is, in order:

* `decodeProgram prog`: the instructions in the bytes `prog`. It stops at `END`, at a byte that
  is no opcode and at an operand that is cut short, and never fails, so every byte string is a
  program;
* `Png.Oracle.Vm.run` of them on `input`, with real zlib (`Png.Ffi.Zlib.real`, the zlib libpng
  links): the events of the whole run;
* `filterWarnings` drops a warning when its text starts with the name of a chunk the oracle
  skips followed by `: `, as every warning the oracle raises about such a chunk does. The C side
  drops what libpng warns about while it processes one of them, whatever the text, since some of
  libpng's handlers warn without the name (`pngrutil.c:1635`);
* `encodeTrace`: the events as bytes.

Errors are all in the trace. The oracle does not check the content of the skipped chunks, so
libpng can raise an error the oracle does not, and the oracle a `duplicate` for a chunk libpng has
not counted (`Png.Oracle.Dispatch`, "The handlers that are `handleSkipped`"). libpng can also raise
`iCCP: duplicate` where the oracle does not: it counts an iCCP with a good profile and a CRC error
that only warns (`pngrutil.c:1466`). The harness ends the comparison without a finding at such an
error (`vm_unmodelled`, `fuzz/vm/vm.h`).

## Choices

* The program and the datastream are two arguments, as the harness splits its input (one byte
  `n`, `n` bytes of program, the datastream): the length of the program is decided by the
  harness, and `decodeProgram` reads what the `n` bytes hold.
* The one export is named after the module (`png_push_vm_lean_...`): the exports of all the
  harnesses share one namespace of C symbols. Its arguments are `ByteArray`s, owned, and so is
  its result, as described in `fuzz/README.md` under "Unit harnesses".
-/

namespace Png.Ffi.Unit.PushVm

open Png.Oracle.Vm

/-- The encoded oracle trace of `prog` on `input` with real zlib and the skipped-chunk
warning prefix filter. -/
def trace (prog input : ByteArray) : ByteArray :=
  encodeTrace (filterWarnings (run Png.Ffi.Zlib.real (decodeProgram prog) input))

/-- `trace`, for the C harness. -/
@[export png_push_vm_lean_trace]
def exportTrace (prog input : ByteArray) : ByteArray :=
  trace prog input

end Png.Ffi.Unit.PushVm
