import Png.Oracle.State
import Png.Oracle.Push

/-!
# The VM: the stateful driver of the progressive reader

The oracle's half of the stateful harness (`docs/PLAN.md`, section 7, "The VM"; the C half is
`fuzz/push-vm`). A *program* is a byte string of instructions that drive `png_process_data`
(`Png.Oracle.Push.processData`, `pngpread.c:49-62`) with a chosen chunking and a few calls that
configure the read struct; running it on a datastream gives the events of the whole run, which
`encodeTrace` writes as bytes for comparison with the trace libpng's harness writes. This module
has:

* `Op`, `encodeProgram` and `decodeProgram`: the instructions and their byte format;
* `run`: the program executed against an input, from `PngStruct.init` on;
* the settings, each one mirroring the libpng function the application calls:
  `setCrcAction` is `png_set_crc_action` (`pngrtran.c:41-106`), `setBenignErrors` is
  `png_set_benign_errors` (`pngset.c:1926-1943`), `setUserLimits` is `png_set_user_limits`
  (`pngset.c:1869-1883`), `setChunkCacheMax` is `png_set_chunk_cache_max` (`pngset.c:1887-1893`)
  and `setChunkMallocMax` is `png_set_chunk_malloc_max` (`pngset.c:1897-1920`);
* `encodeTrace` and `filterWarnings`: the trace format and the normalisation both sides apply;
* `chunked`: the program that feeds an input of a given size in pieces of one size.

The progressive reader of the default `pnglibconf.h` configuration is what runs; the VM is not C
code of libpng's but of the harness, so there are no C lines for `run`, `encodeProgram` and
`encodeTrace`: their specification is the PLAN's tables.

## Choices

* The operands of `Op` have the types of the byte format: `feed` has 16 bits, `setCrc` has one
  byte for each action (the `int` of `png_set_crc_action`, so 0 to 255, where 0 to 5 are the
  `PNG_CRC_*` of `png.h:1501-1506` and any other value acts as `PNG_CRC_DEFAULT`, the `default:`
  of `pngrtran.c:72` and `pngrtran.c:102`), the limits and the two chunk limits have 32 bits.
  The three flags are `Bool`: any non-zero byte is `true`, as in C (`allowed != 0`,
  `pngset.c:1936`), and `encodeProgram` writes 1.
* `chunked n total` clamps `n` to the operand range (1 to 65535), so that the program always
  feeds the whole input: its length is `ceil(total / n)` for such an `n`.
* `png_set_chunk_malloc_max` with 0 stores `PNG_SIZE_MAX` (`pngset.c:1909-1914`), the largest
  `UInt64` here; any other `n` is stored as it is.
* The settings take effect between two `processData` calls, on the same struct, so they change
  the fields of `PngStruct` (flags and limits) and not `Config`, which `PngStruct.init` reads
  once. A setting may raise an event, as the C function may call `png_warning`: `setCrcAction`
  with `PNG_CRC_WARN_DISCARD` for critical chunks (`pngrtran.c:65-67`) says "Can't discard
  critical data on CRC error", which `run` puts in the log where the call is.
* `setInterlace on` is the application's `png_set_interlace_handling` in its info callback
  (`pngtrans.c:127-138`), which the progressive reader calls at the first IDAT, after the IHDR
  has been read and before `png_start_read_image`. `pushHaveInfo` (`Png.Oracle.Rows`) cannot run
  it, so, as `Png.Oracle.Rows` says, the setting sets `PNG_INTERLACE` in `transformations`
  itself, which for an image that is not interlaced does nothing, as the C function does
  (`pngtrans.c:131`, `png_ptr->interlaced != 0`). The callback has run once the info event is in
  the log, and a later setting has no effect: the reference application calls
  `png_set_interlace_handling` and `png_start_read_image` in its first callback only.
* `resume` is a flag of the run, not of the struct. After an error `png_process_data` has left
  its struct as the `longjmp` found it; with `resume` the next instruction feeds the same
  struct, and the piece of input that failed is spent.
* `checks/oracle/vm.lean` writes the palette of a finish event as triples (`#[(1, 2, 3)]`), where
  `Event.finish` has `Color`s (`State.lean`): the instance `Coe (Nat × Nat × Nat) Color`
  below reads a triple as the colour, each sample modulo 256.
* The trace writes a message one byte per character (`Char` of the messages the oracle builds
  is below 256: `State.formatBuffer`), with a 2-byte length.
-/

namespace Png.Oracle.Vm

open Png.Oracle.State Png.Oracle.Push

/-- One instruction of a program (`docs/PLAN.md`, "The VM", the table of the program format). -/
inductive Op where
  /-- `FEED n`: `png_process_data` with the next `min n left` bytes of the input, also none. -/
  | feed (n : UInt16)
  /-- `FEEDALL`: `png_process_data` with all that is left of the input. -/
  | feedAll
  /-- `SETINTERLACE on`: the info callback calls `png_set_interlace_handling`. -/
  | setInterlace (on : Bool)
  /-- `SETCRC critical ancillary`: `png_set_crc_action`. -/
  | setCrc (critical ancillary : UInt8)
  /-- `SETBENIGN on`: `png_set_benign_errors`. -/
  | setBenign (on : Bool)
  /-- `SETLIMITS width height`: `png_set_user_limits`. -/
  | setLimits (width height : UInt32)
  /-- `SETCHUNKCACHE n`: `png_set_chunk_cache_max`. -/
  | setChunkCache (n : UInt32)
  /-- `SETCHUNKMALLOC n`: `png_set_chunk_malloc_max`, where 0 is unlimited. -/
  | setChunkMalloc (n : UInt32)
  /-- `RESUME on`: after an error, go on feeding the same struct instead of stopping. -/
  | resume (on : Bool)
  deriving BEq, Repr

/-! ## The program format -/

/-- The bytes of `n` in `k` bytes, little-endian, appended to `b`. -/
def pushLE (b : ByteArray) (n : Nat) (k : Nat) : ByteArray :=
  (List.range k).foldl (fun b j => b.push ((n >>> (8 * j)) % 256).toUInt8) b

/-- The byte of a flag operand. -/
def flagByte (on : Bool) : UInt8 := if on then 1 else 0

/-- The bytes of one instruction: its opcode and operands, little-endian. -/
def encodeOp (b : ByteArray) : Op → ByteArray
  | .feed n => pushLE (b.push 0x01) n.toNat 2
  | .feedAll => b.push 0x02
  | .setInterlace on => (b.push 0x03).push (flagByte on)
  | .setCrc c a => ((b.push 0x04).push c).push a
  | .setBenign on => (b.push 0x05).push (flagByte on)
  | .setLimits w h => pushLE (pushLE (b.push 0x06) w.toNat 4) h.toNat 4
  | .setChunkCache n => pushLE (b.push 0x07) n.toNat 4
  | .setChunkMalloc n => pushLE (b.push 0x08) n.toNat 4
  | .resume on => (b.push 0x09).push (flagByte on)

/-- A program as bytes: the instructions back to back, then `END` (`0x00`). -/
def encodeProgram (prog : List Op) : ByteArray :=
  (prog.foldl encodeOp ByteArray.empty).push 0x00

/-- The `k` bytes of `b` from `pos` as a little-endian number; `none` if `b` is too short. -/
def readLE (b : ByteArray) (pos k : Nat) : Option Nat :=
  if pos + k ≤ b.size then
    some ((List.range k).foldl (fun acc j => acc ||| (b.get! (pos + j)).toNat <<< (8 * j)) 0)
  else none

/-- The instruction at `pos` and the position after it; `none` at `END`, at a byte that is no
opcode and at an operand that is cut short. -/
def decodeOp (b : ByteArray) (pos : Nat) : Option (Op × Nat) :=
  match b[pos]? with
  | none => none
  | some op =>
    if op == 0x01 then (readLE b (pos + 1) 2).map fun n => (Op.feed n.toUInt16, pos + 3)
    else if op == 0x02 then some (Op.feedAll, pos + 1)
    else if op == 0x03 then (readLE b (pos + 1) 1).map fun n => (Op.setInterlace (n != 0), pos + 2)
    else if op == 0x04 then
      (readLE b (pos + 1) 1).bind fun c => (readLE b (pos + 2) 1).map fun a =>
        (Op.setCrc c.toUInt8 a.toUInt8, pos + 3)
    else if op == 0x05 then (readLE b (pos + 1) 1).map fun n => (Op.setBenign (n != 0), pos + 2)
    else if op == 0x06 then
      (readLE b (pos + 1) 4).bind fun w => (readLE b (pos + 5) 4).map fun h =>
        (Op.setLimits w.toUInt32 h.toUInt32, pos + 9)
    else if op == 0x07 then
      (readLE b (pos + 1) 4).map fun n => (Op.setChunkCache n.toUInt32, pos + 5)
    else if op == 0x08 then
      (readLE b (pos + 1) 4).map fun n => (Op.setChunkMalloc n.toUInt32, pos + 5)
    else if op == 0x09 then (readLE b (pos + 1) 1).map fun n => (Op.resume (n != 0), pos + 2)
    else none

/-- `decodeProgram` from `pos`; `fuel` bounds the number of instructions (each is a byte at
least), and `acc` holds the instructions read, last first. -/
def decodeFrom (b : ByteArray) : Nat → Nat → List Op → List Op
  | 0, _, acc => acc.reverse
  | fuel + 1, pos, acc =>
    match decodeOp b pos with
    | none => acc.reverse
    | some (op, pos') => decodeFrom b fuel pos' (op :: acc)

/-- A program from its bytes: it stops at `END`, at a byte that is no opcode and at an operand cut
short, and never fails. -/
def decodeProgram (b : ByteArray) : List Op :=
  decodeFrom b (b.size + 1) 0 []

/-- The program that feeds an input of `total` bytes in pieces of `n` bytes: `ceil(total / n)`
instructions `feed n`, none for an empty input. `n` is taken in the range of the operand, 1 to
65535 (`n = 0` is `1`). -/
def chunked (n total : Nat) : List Op :=
  let n := min (max n 1) 65535
  List.replicate ((total + n - 1) / n) (Op.feed n.toUInt16)

/-! ## The settings -/

/-- `png_set_crc_action` (`pngrtran.c:41-106`): what to do about a bad CRC in a critical chunk
(`pngrtran.c:49-75`) and in an ancillary chunk (`pngrtran.c:78-105`). The actions are the
`PNG_CRC_*` of `png.h:1501-1506`: 5, `PNG_CRC_NO_CHANGE`, leaves the setting, and a value that is
no action is `PNG_CRC_DEFAULT`. For critical chunks discarding is not valid and gives a warning
(`pngrtran.c:65-67`). -/
def setCrcAction {I : Zlib.Impl} (critAction ancilAction : UInt8) : M I Unit := do
  if critAction == 5 then
    pure ()
  else if critAction == 3 then
    modify fun s => { s with
      flags := (s.flags &&& ~~~Flag.crcCriticalMask) ||| Flag.crcCriticalUse }
  else if critAction == 4 then
    modify fun s => { s with
      flags := (s.flags &&& ~~~Flag.crcCriticalMask) ||| Flag.crcCriticalUse |||
        Flag.crcCriticalIgnore }
  else
    if critAction == 2 then
      warning "Can't discard critical data on CRC error"
    modify fun s => { s with flags := s.flags &&& ~~~Flag.crcCriticalMask }
  if ancilAction == 5 then
    pure ()
  else if ancilAction == 3 then
    modify fun s => { s with
      flags := (s.flags &&& ~~~Flag.crcAncillaryMask) ||| Flag.crcAncillaryUse }
  else if ancilAction == 4 then
    modify fun s => { s with
      flags := (s.flags &&& ~~~Flag.crcAncillaryMask) ||| Flag.crcAncillaryUse |||
        Flag.crcAncillaryNowarn }
  else if ancilAction == 1 then
    modify fun s => { s with
      flags := (s.flags &&& ~~~Flag.crcAncillaryMask) ||| Flag.crcAncillaryNowarn }
  else
    modify fun s => { s with flags := s.flags &&& ~~~Flag.crcAncillaryMask }

/-- `png_set_benign_errors` (`pngset.c:1926-1943`): benign errors, application warnings and
application errors are warnings (`allowed != 0`) or errors (`pngset.c:1936-1942`). -/
def setBenignErrors {I : Zlib.Impl} (allowed : Bool) : M I Unit :=
  let bits := Flag.benignErrorsWarn ||| Flag.appWarningsWarn ||| Flag.appErrorsWarn
  modify fun s => { s with flags := if allowed then s.flags ||| bits else s.flags &&& ~~~bits }

/-- `png_set_user_limits` (`pngset.c:1869-1883`): the largest width and height `png_set_IHDR`
accepts (`pngset.c:1881-1882`). -/
def setUserLimits {I : Zlib.Impl} (userWidthMax userHeightMax : UInt32) : M I Unit :=
  modify fun s => { s with userWidthMax := userWidthMax, userHeightMax := userHeightMax }

/-- `png_set_chunk_cache_max` (`pngset.c:1887-1893`): the number of text and sPLT chunks kept. -/
def setChunkCacheMax {I : Zlib.Impl} (userChunkCacheMax : UInt32) : M I Unit :=
  modify fun s => { s with userChunkCacheMax := userChunkCacheMax }

/-- `png_set_chunk_malloc_max` (`pngset.c:1897-1920`): the memory limit of a chunk; 0 is
unlimited, which is stored as `PNG_SIZE_MAX` (`pngset.c:1909-1914`) so that nothing else checks
for 0. -/
def setChunkMallocMax {I : Zlib.Impl} (userChunkMallocMax : UInt64) : M I Unit :=
  modify fun s => { s with
    userChunkMallocMax := if userChunkMallocMax == 0 then 0xFFFFFFFFFFFFFFFF
      else userChunkMallocMax }

/-- Whether the info callback has run: its event is in the log. -/
def infoCallbackRan {I : Zlib.Impl} (s : PngStruct I) : Bool :=
  s.events.any fun | Event.info .. => true | _ => false

/-- The application's `png_set_interlace_handling` call (`pngtrans.c:127-138`) of the info
callback, as the module doc says: `PNG_INTERLACE` is set or cleared in `transformations` until the
callback has run. -/
def setInterlaceHandling {I : Zlib.Impl} (on : Bool) : M I Unit :=
  modify fun s =>
    if infoCallbackRan s then s
    else if on then { s with transformations := s.transformations ||| Transformation.interlace }
    else { s with transformations := s.transformations &&& ~~~Transformation.interlace }

/-! ## Running a program -/

/-- The instructions run in order on `s`; `pos` is how much of `input` was fed and `resume` is
the flag of `RESUME`. An error of `processData` is caught (the `setjmp`): its event is in the
log, and the run stops unless `resume` is set. -/
def exec {I : Zlib.Impl} (input : ByteArray) :
    List Op → PngStruct I → Nat → Bool → PngStruct I
  | [], s, _, _ => s
  | op :: ops, s, pos, resume =>
    let feedTo := fun (k : Nat) =>
      let (r, s') := Png.Oracle.State.run (processData (input.extract pos (pos + k))) s
      match r with
      | .ok _ => exec input ops s' (pos + k) resume
      | .error _ => if resume then exec input ops s' (pos + k) resume else s'
    let setting := fun (m : M I Unit) => exec input ops (Png.Oracle.State.run m s).2 pos resume
    match op with
    | .feed n => feedTo (min n.toNat (input.size - pos))
    | .feedAll => feedTo (input.size - pos)
    | .setInterlace on => setting (setInterlaceHandling on)
    | .setCrc c a => setting (setCrcAction c a)
    | .setBenign on => setting (setBenignErrors on)
    | .setLimits w h => setting (setUserLimits w h)
    | .setChunkCache n => setting (setChunkCacheMax n)
    | .setChunkMalloc n => setting (setChunkMallocMax n.toUInt64)
    | .resume on => exec input ops s pos on

/-- A program run on an input, from a new read struct on the zlib `I`: the events of the whole
run, what the application's callbacks and its warning and error functions saw. -/
def run (I : Zlib.Impl) (prog : List Op) (input : ByteArray) : List Event :=
  (exec input prog (PngStruct.init I {}) 0 false).events.toList

/-! ## The trace -/

/-- A triple of numbers as a palette entry (red, green, blue), so that a palette can be written
as `#[(1, 2, 3)]`; a sample is taken modulo 256. -/
instance : Coe (Nat × Nat × Nat) Color where
  coe c := ⟨c.1.toUInt8, c.2.1.toUInt8, c.2.2.toUInt8⟩

/-- `n` in 4 bytes, big-endian, appended to `b`. -/
def pushBE32 (b : ByteArray) (n : UInt32) : ByteArray :=
  (((b.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push (n >>> 8).toUInt8).push n.toUInt8

/-- A message: its length in 2 bytes, big-endian, then one byte for each character. -/
def pushText (b : ByteArray) (msg : String) : ByteArray :=
  let n := msg.length
  msg.foldl (fun b c => b.push c.toNat.toUInt8)
    ((b.push (n >>> 8).toUInt8).push n.toUInt8)

/-- The bytes of one event (`docs/PLAN.md`, "The VM", the table of the trace format). -/
def encodeEvent (b : ByteArray) : Event → ByteArray
  | .info w h bitDepth colorType interlaced =>
    ((((pushBE32 (pushBE32 (b.push 1) w) h).push bitDepth).push colorType).push interlaced)
  | .row r pass none => ((pushBE32 (b.push 2) r).push pass).push 0
  | .row r pass (some data) =>
    (pushBE32 (((pushBE32 (b.push 2) r).push pass).push 1) data.size.toUInt32).append ⟨data⟩
  | .finish palette trns =>
    let b := palette.foldl (fun b c => ((b.push c.red).push c.green).push c.blue)
      (pushBE32 (b.push 3) palette.size.toUInt32)
    match trns with
    | none => b.push 0
    | some t => (pushBE32 (b.push 1) t.size.toUInt32).append ⟨t⟩
  | .warning msg => pushText (b.push 4) msg
  | .error msg => pushText (b.push 5) msg

/-- The events as bytes: the encoding of each, back to back. -/
def encodeTrace (events : List Event) : ByteArray :=
  events.foldl encodeEvent ByteArray.empty

/-! ## The normalisation -/

/-- The chunks with a handler that the oracle does not interpret (`docs/PLAN.md`, "The VM",
"Normalisation"): `handleSkipped` reads, checks and drops them (`Png.Oracle.Dispatch`). -/
def skippedChunks : List String :=
  ["cHRM", "cICP", "cLLI", "eXIf", "gAMA", "hIST", "iCCP", "iTXt", "mDCV", "oFFs", "pCAL", "pHYs",
   "sBIT", "sCAL", "sPLT", "sRGB", "tEXt", "tIME", "zTXt"]

/-- Whether the event is a warning that begins with the name of a skipped chunk and `: `. -/
def isSkippedWarning : Event → Bool
  | .warning msg => skippedChunks.any fun name => msg.startsWith (name ++ ": ")
  | _ => false

/-- The normalisation both sides apply before comparing traces: the warnings that begin with the
name and `: ` of a chunk the oracle does not interpret are dropped; every other event stays. -/
def filterWarnings (events : List Event) : List Event :=
  events.filter fun e => !isSkippedWarning e

end Png.Oracle.Vm
