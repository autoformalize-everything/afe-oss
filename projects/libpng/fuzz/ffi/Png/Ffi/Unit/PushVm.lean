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
* `filterWarnings`: the normalisation both sides apply, which drops the warnings whose text
  starts with the name and `: ` of a chunk the oracle does not interpret (the C side drops them
  as it writes, and with them the warnings libpng raises while it handles one of those chunks
  in words that do not start with its name: the sPLT handler's, `fuzz/vm/vm.c`);
* `encodeTrace`: the events as bytes.

## Choices

* The program and the datastream are two arguments, as the harness splits its input (one byte
  `n`, `n` bytes of program, the datastream): the length of the program is decided by the
  harness, and `decodeProgram` reads what the `n` bytes hold.
* The one export is named after the module (`png_push_vm_lean_...`): the exports of all the
  harnesses share one namespace of C symbols. Its arguments are `ByteArray`s, owned, and so is
  its result, as `fuzz/ffi/Png/Ffi/Unit/Bytes.lean` says of every export.
-/

namespace Png.Ffi.Unit.PushVm

open Png.Oracle.Vm

/-- The oracle's trace of the program whose bytes are `prog`, run on the datastream `input`: the
events of the run on real zlib, without the warnings of the chunks the oracle does not
interpret, as bytes. -/
def trace (prog input : ByteArray) : ByteArray :=
  encodeTrace (filterWarnings (run Png.Ffi.Zlib.real (decodeProgram prog) input))

/-- `trace`, for the C harness. -/
@[export png_push_vm_lean_trace]
def exportTrace (prog input : ByteArray) : ByteArray :=
  trace prog input

end Png.Ffi.Unit.PushVm
