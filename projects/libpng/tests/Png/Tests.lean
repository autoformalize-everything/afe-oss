import Png.Oracle.App
import Png.Oracle.Outcome
import Png.Oracle.Vm
import Png.Oracle.Zlib
import Png.Decoder.Decode
import Png.Decoder.Outcome
import Png.Decoder.Zlib
import Png.Spec.Quirks

/-!
# `lake test`: the golden vectors

`libpng_tests [DIR]` runs every vector of `DIR` (default `tests/vectors`, relative to the project,
where `lake test` runs) and prints one line per failing vector, then a summary line; it exits 1 if
anything failed: a vector that fails, a recording without its input, or a directory with no vector
at all. The subdirectory `pending/` is not entered (`tests/vectors/README.md`, "Pending");
`libpng_tests tests/vectors/pending` runs it, to see which of its vectors a fix has made pass.

The vectors hold libpng's recorded behaviour; the Lean side is run on the input, with the
stored-block zlib that needs no C (`Png.Oracle.Zlib.stored`, `Png.Decoder.Zlib.stored`), and what
it gives is compared with the recording byte for byte.

* `NAME.png` with `NAME.out`: the outcome of libpng's reference application on the whole input
  (`fuzz/ffi/libpng_app.h`), as the canonical bytes of `Png.Oracle.Outcome.encode`. It is checked
  twice: against the oracle, `Png.Oracle.App.decodeAll` (libpng's progressive reader on the whole
  input in one `png_process_data` call, `pngpread.c:49-62`), and against the decoder,
  `Png.Decoder.Decode.decode` under `Png.Spec.Quirks.libpng`, the decoder written from the
  standard with libpng's departures switched on. The two encodings are the same bytes by
  construction (`Png.Decoder.Outcome`).
* `NAME.vm` with `NAME.trace`: a harness input of `fuzz/unit/push_vm_diff.c`, a length byte `n`,
  `n` bytes of program and the datastream, split as the harness splits it
  (`LLVMFuzzerTestOneInput` there), and libpng's trace. It is checked against the oracle's VM: the
  events of `Png.Oracle.Vm.run` on the program that `Png.Oracle.Vm.decodeProgram` reads, with the
  warnings of `Png.Oracle.Vm.filterWarnings` dropped, as bytes (`Png.Oracle.Vm.encodeTrace`),
  which is what `Png.Ffi.Unit.PushVm.trace` computes with real zlib. The decoder has no chunking
  and is not run.

The vectors are files, so nothing lists them: the runner reads the directory. The runner imports
the oracle's and the decoder's modules and `Png.Spec.Quirks`, which imports nothing, so it does not
load Mathlib. It is one module: the lakefile's executable has the root `Png.Tests` and no glob,
so a module `Png.Tests.X` would be built only if this module imported it.

Choices: the recordings are hex text on one line (`Hex.parse` takes either case, ignores white
space and rejects anything else and an odd number of digits); a message shows at most 16 bytes of
each side from the first difference on (`Hex.show`), so that a failure of an image of megabytes
stays a line.
-/

namespace Png.Tests.Hex

/-- The value of a hexadecimal digit, `none` for any other character. -/
def digit (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

/-- The bytes that the hex text `s` writes, `none` if it is not hex or has an odd number of
digits. White space is ignored. -/
def parse (s : String) : Option ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut high : Option UInt8 := none
  for c in s.toList do
    if c.isWhitespace then
      continue
    match digit c, high with
    | none, _ => return none
    | some d, none => high := some d
    | some d, some h =>
      out := out.push (h * 16 + d)
      high := none
  if high.isSome then none else some out

/-- The lower-case hex digit of a number below 16. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- The bytes of `b` as hex text, at most `limit` of them, followed by `...` and the number of
bytes left out when there are more. -/
def «show» (b : ByteArray) (limit : Nat := 48) : String := Id.run do
  let mut s := ""
  for i in [0:min b.size limit] do
    let v := (b.get! i).toNat
    s := s.push (hexDigit (v / 16)) |>.push (hexDigit (v % 16))
  if b.size > limit then
    s := s ++ s!"... (+{b.size - limit} bytes)"
  if b.isEmpty then
    s := "(none)"
  return s

end Png.Tests.Hex

namespace Png.Tests.Vectors

/-- What a failed check says: which part of the Lean formalization, and how it differs. -/
abbrev Failure := String

/-- Where `a` and `b` first differ: the index of the first byte that differs, or the length of
the shorter if one is a prefix of the other; `none` if they are equal. -/
def firstDifference (a b : ByteArray) : Option Nat :=
  if a == b then none
  else
    let n := min a.size b.size
    some ((List.range n).find? (fun i => a.get! i != b.get! i) |>.getD n)

/-- How `got` differs from `expected` (libpng's recording), for a message; `none` if it does not.
For an outcome (`isOutcome`) the message also says whether each side accepts or rejects: an error
is `[0]`, an image starts with 1 (`Png.Oracle.Outcome.encode`), and that is the difference that
matters most. -/
def describe (what : String) (isOutcome : Bool) (got expected : ByteArray) : Option Failure :=
  match firstDifference got expected with
  | none => none
  | some i =>
    let verdict (b : ByteArray) : String :=
      if !isOutcome then ""
      else if b.size == 1 && b.get! 0 == 0 then " (rejects)" else " (accepts)"
    some s!"{what} differs from libpng at byte {i}: libpng{verdict expected} has \
      {expected.size} bytes, {what}{verdict got} has {got.size}; from there libpng \
      {Hex.show (expected.extract i expected.size) 16}, \
      {what} {Hex.show (got.extract i got.size) 16}"

/-- The canonical bytes of the oracle's outcome on `input`: libpng's progressive reader fed the
whole input at once, on the stored-block zlib. -/
def oracleOutcome (input : ByteArray) : ByteArray :=
  ⟨(Png.Oracle.Outcome.encode
    (Png.Oracle.App.decodeAll Png.Oracle.Zlib.stored input)).toArray⟩

/-- The canonical bytes of the decoder's outcome on `input` under `Quirks.libpng`, on the
stored-block inflate. -/
def decoderOutcome (input : ByteArray) : ByteArray :=
  ⟨(Png.Decoder.Outcome.encode
    (Png.Decoder.Decode.decode Png.Decoder.Zlib.stored Png.Spec.Quirks.libpng
      input.toList)).toArray⟩

/-- What the failing checks of a whole-input vector say, empty if it passes: `input` is the
datastream and `expected` libpng's outcome. -/
def checkPng (input expected : ByteArray) : List Failure :=
  (describe "oracle" true (oracleOutcome input) expected).toList ++
    (describe "decoder" true (decoderOutcome input) expected).toList

/-- The trace of the oracle's VM on the harness input `input` (one byte `n`, `n` bytes of
program, the datastream); `none` if `input` is shorter than `1 + n`, which the harness skips. -/
def oracleTrace (input : ByteArray) : Option ByteArray :=
  if input.size == 0 then none
  else
    let n := (input.get! 0).toNat
    if input.size < 1 + n then none
    else
      let prog := input.extract 1 (1 + n)
      let stream := input.extract (1 + n) input.size
      some (Png.Oracle.Vm.encodeTrace
        (Png.Oracle.Vm.filterWarnings
          (Png.Oracle.Vm.run Png.Oracle.Zlib.stored (Png.Oracle.Vm.decodeProgram prog) stream)))

/-- What the failing check of a stateful vector says, empty if it passes: `input` is the harness
input and `expected` libpng's trace. -/
def checkVm (input expected : ByteArray) : List Failure :=
  match oracleTrace input with
  | none => ["the input is shorter than its length byte says (the harness skips it)"]
  | some trace => (describe "oracle" false trace expected).toList

/-- The outcome of one vector: its name (the path without the extension, relative to the
directory) and what failed. -/
structure Result where
  /-- The path of the vector's input without its extension, relative to the directory. -/
  name : String
  /-- Whether the vector is a `.vm` (else a `.png`). -/
  isVm : Bool
  /-- The failing checks, empty for a vector that passes. -/
  failures : List Failure

/-- The recording `path` holds as bytes, or the reason it cannot be one. -/
def readRecording (path : System.FilePath) : IO (Except Failure ByteArray) := do
  if !(← path.pathExists) then
    return .error s!"no {path.fileName.getD ""}"
  match Hex.parse (← IO.FS.readFile path) with
  | some b => return .ok b
  | none => return .error s!"{path.fileName.getD ""} is not hex text"

/-- Runs the vector `dir/name.png` or `dir/name.vm` (`isVm`) against its recording. -/
def runVector (dir : System.FilePath) (name : String) (isVm : Bool) : IO Result := do
  let input ← IO.FS.readBinFile (dir / (name ++ if isVm then ".vm" else ".png"))
  let recording ← readRecording (dir / (name ++ if isVm then ".trace" else ".out"))
  let failures :=
    match recording with
    | .error e => [e]
    | .ok expected => if isVm then checkVm input expected else checkPng input expected
  return { name, isVm, failures }

end Png.Tests.Vectors

open Png.Tests.Vectors

/-- The names (path without extension) of the files of `dir` whose extension is `ext`, in order. -/
def vectorNames (dir : System.FilePath) (ext : String) : IO (Array String) := do
  let mut names := #[]
  for entry in ← dir.readDir do
    if entry.path.extension == some ext && !(← entry.path.isDir) then
      names := names.push (entry.path.fileStem.getD "")
  return names.qsort (· < ·)

/-- The recordings (`NAME.out`, `NAME.trace`) of `dir` whose input (`NAME.png`, `NAME.vm`) is
missing. -/
def orphans (dir : System.FilePath) : IO (Array String) := do
  let mut out := #[]
  for (rec, input) in [("out", "png"), ("trace", "vm")] do
    for name in ← vectorNames dir rec do
      if !(← (dir / (name ++ "." ++ input)).pathExists) then
        out := out.push s!"{name}.{rec}: no {name}.{input}"
  return out

/-- Runs the vectors of the directory given as the argument (default `tests/vectors`). -/
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "tests/vectors"
  if !(← dir.isDir) then
    IO.println s!"libpng_tests: {dir} is not a directory"
    return 1
  let pngs ← vectorNames dir "png"
  let vms ← vectorNames dir "vm"
  let mut failed := 0
  for name in pngs do
    let r ← runVector dir name false
    for f in r.failures do
      IO.println s!"FAIL {r.name}.png: {f}"
    if !r.failures.isEmpty then failed := failed + 1
  for name in vms do
    let r ← runVector dir name true
    for f in r.failures do
      IO.println s!"FAIL {r.name}.vm: {f}"
    if !r.failures.isEmpty then failed := failed + 1
  let lost ← orphans dir
  for o in lost do
    IO.println s!"FAIL {o}"
  let total := pngs.size + vms.size
  if total == 0 then
    IO.println s!"libpng_tests: FAILED: no vector in {dir}"
    return 1
  let summary := s!"{total} vectors ({pngs.size} png, {vms.size} vm): \
    {total - failed} passed, {failed} failed, {lost.size} recordings without input"
  if failed == 0 && lost.isEmpty then
    IO.println s!"libpng_tests: ok: {summary}"
    return 0
  else
    IO.println s!"libpng_tests: FAILED: {summary}"
    return 1
