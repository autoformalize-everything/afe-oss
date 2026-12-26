import Bzip2.Oracle.Stream
import Bzip2.Oracle.Stream.Compress
import Bzip2.Oracle.Stream.Decompress

/-!
# Oracle: the stdio layer, one file at a time

libbz2's `FILE*` interface (`bzlib.c:886-1241`, `bzlib.c:1375-1570`) over the streaming oracle:
`Bzip2.Oracle.Stream.Compress` for the compressor, `Bzip2.Oracle.Stream.Decompress` for the
decompressor. A `Handle` is a `bzFile` (`bzlib.c:892-902`), and every function listed below
but `File.atEof` answers a `Reply`: the code the C stores in `*bzerror`, the result, the
handle after the call, the file as the call leaves it, and the live allocations.

* `myfeof`: `File.atEof`.
* `BZ2_bzReadOpen`, `BZ2_bzRead`, `BZ2_bzReadGetUnused`, `BZ2_bzReadClose`: `readOpen`, `read`,
  `readGetUnused`, `readClose`.
* `BZ2_bzWriteOpen`, `BZ2_bzWrite`, `BZ2_bzWriteClose64`, `BZ2_bzWriteClose`: `writeOpen`,
  `write`, `writeClose64`, `writeClose`.
* `bzopen_or_bzdopen`, `BZ2_bzopen`, `BZ2_bzdopen`: `openMode`, `bzopen`, `bzdopen`.
* `BZ2_bzread`, `BZ2_bzwrite`, `BZ2_bzflush`, `BZ2_bzclose`, `BZ2_bzerror`: `bzread`, `bzwrite`,
  `bzflush`, `bzclose`, `bzerror`.

## The model of I/O

It is local and deterministic. A `File` is a value and each C library call the layer makes is a
function on it: `ferror`, `fgetc`, `ungetc`, `fread`, `fwrite`, `fflush` and `fclose`. `fopen`
and `fdopen` are what the `Host` says they return. There is no filesystem, no table of open
files, no other process and no time. Why each assumption about C's stdio (C11 7.21) is allowed:

* **A stream is its own bytes.** The input does not grow or change while it is read, and the
  layer never seeks. What the outside world does is chosen when the `File` is made: the input,
  `failAt` and `script`. A statement about all `File`s covers all of those choices.
* **No end-of-file indicator.** With fixed input, "at the end" is a function of the position.
  The layer calls neither `feof` nor `clearerr`.
* **The error indicator is sticky.** A failing call sets it (C11 7.21.5.2, 7.21.7.1, 7.21.8.1,
  7.21.8.2) and only `clearerr`, `rewind` or a successful `freopen` clears it (7.21.10.1, 7.21.9.5,
  7.21.5.4), none of which the layer calls.
* **`ungetc`** gets back only the byte `fgetc` has just returned (`bzlib.c:908-910`). C11
  7.21.7.10 guarantees one byte of pushback, and on a binary stream the position is then what it
  was before the read.
* **Short counts.** `fread` is short only at the end of the input or on an error
  (C11 7.21.8.1), `fwrite` only on an error (7.21.8.2). The layer never asks either for zero
  bytes.
* **A read failure is at a fixed offset and stays.** Reading the byte at `failAt` fails, every
  time. A stream whose read succeeds when tried again after a failure is not modelled: there
  the second `myfeof` of `BZ2_bzRead` (`bzlib.c:1207`) could find a byte and the call end in
  `BZ_IO_ERROR` instead of `BZ_UNEXPECTED_EOF`. After a read error C leaves the position
  indeterminate; here it stays where the failure was met.
* **Buffering.** A successful output call says nothing about what has reached the file (C11
  7.21.3), so a failure may show at a later call: `script` has `Outcome.ok` for the earlier
  calls and `Outcome.fail` for the later one. `written` is what `fwrite` took; once a call has
  failed, no claim is made about how much of it is in the file. `fclose` also flushes, but the
  layer ignores its result (`bzlib.c:1450`, `bzlib.c:1533`), so it only marks the file closed.
* **Binary mode** changes nothing where `SET_BINARY_MODE` is empty, outside Windows, OS/2 and
  MS-DOS (`bzlib.c:1378-1384`), and the model is of that build.
* **`stdin` and `stdout`** are told apart from other files by `File.std`, since the layer
  compares pointers (`bzlib.c:1450`, `bzlib.c:1532`). `openMode` sets it on the files it takes
  from the `Host`; a caller that hands `stdin` to `readOpen` itself gives a `File` with it set.

Each `Handle` holds its own `File` value: two users of one `FILE` at the same time (two handles
on it, or the caller reading it while a handle is open) are not modelled. One thread.

## Also not modelled

* What `verbosity` makes the library print on `stderr`.
* `bzdopen` in a `BZ_STRICT_ANSI` build, where it always fails (`bzlib.c:1431-1435`); upstream's
  `Makefile` does not define it. The descriptor passed to `bzdopen` is not an argument: what
  `fdopen` returns for it is `Host.opened`.
* The bytes a failing `BZ2_bzRead` leaves in the caller's buffer: it returns 0, and `read`
  reports no bytes.

## What C leaves undefined, outside the model

* A null handle where the C reads through it: `BZ2_bzread` (`bzlib.c:1484`) and `BZ2_bzerror`
  (`bzlib.c:1564`) take a `Handle`, the other functions on a handle an `Option Handle`. A null
  `errnum`.
* A handle used after it was closed. `Reply.handle = none` means it is gone; passing `none`
  to a later call means passing `NULL`, not the old pointer.
* A buffer shorter than the length passed with it: `buf` of `write` and `bzwrite` holds at
  least `len` bytes, `unused` of `readOpen` at least `nUnused`, the buffer of `read` and
  `bzread` has room for `len`.
* A read after a decoding error (`BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` from
  the decompressor), which calls `BZ2_bzDecompress` again (as in `trial/oracle-map.tsv`'s row
  for it). The oracle answers something there; nothing is claimed about it.

The C types are the caller's to respect: `int` arguments are `Int`s in the range of `int`.
-/

namespace Bzip2.Oracle.Stdio

open Bzip2.Oracle.Stream

/-- `BZ_MAX_UNUSED` (`bzlib.h:138`): the size of `bzf->buf`. -/
def maxUnused : Nat := 5000

/-- A libbz2 code as the stdio layer stores it in `*bzerror` and `lastErr` (`bzlib.h:42-55`). -/
inductive Code where
  /-- A code the streaming calls also return. -/
  | stream (status : Status)
  /-- `BZ_IO_ERROR` (-6). -/
  | ioError
  /-- `BZ_UNEXPECTED_EOF` (-7). -/
  | unexpectedEof
  deriving Repr, BEq, DecidableEq, Inhabited

/-- `BZ_OK` (0). -/
@[match_pattern] def Code.ok : Code := .stream .ok

/-- `BZ_STREAM_END` (4). -/
@[match_pattern] def Code.streamEnd : Code := .stream .streamEnd

/-- `BZ_SEQUENCE_ERROR` (-1). -/
@[match_pattern] def Code.sequenceError : Code := .stream .sequenceError

/-- `BZ_PARAM_ERROR` (-2). -/
@[match_pattern] def Code.paramError : Code := .stream .paramError

/-- `BZ_MEM_ERROR` (-3). -/
@[match_pattern] def Code.memError : Code := .stream .memError

/-- `BZ_DATA_ERROR` (-4). -/
@[match_pattern] def Code.dataError : Code := .stream .dataError

/-- `BZ_DATA_ERROR_MAGIC` (-5). -/
@[match_pattern] def Code.dataErrorMagic : Code := .stream .dataErrorMagic

/-- The code's value in `bzlib.h:42-55`. -/
def Code.value : Code → Int
  | .stream status => status.code
  | .ioError => -6
  | .unexpectedEof => -7

/-- What one output call, `fwrite` or `fflush`, does. -/
inductive Outcome where
  /-- It succeeds: `fwrite` takes every byte it is given. -/
  | ok
  /-- It fails and sets the error indicator; an `fwrite` first takes `accepted` of its bytes, or
  all of them if there are not that many. -/
  | fail (accepted : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `FILE`: the input still to be read, the output taken so far, and what will go wrong. -/
structure File where
  /-- The bytes of the input. -/
  data : ByteArray := .empty
  /-- How many of them have been read. -/
  pos : Nat := 0
  /-- The offset at which reading fails, if it does. -/
  failAt : Option Nat := none
  /-- The bytes `fwrite` has taken. -/
  written : ByteArray := .empty
  /-- What the coming output calls do, one entry each; when used up, they succeed. -/
  script : List Outcome := []
  /-- The error indicator. -/
  error : Bool := false
  /-- Whether this is `stdin` or `stdout`, which the library never closes. -/
  std : Bool := false
  /-- Whether `fclose` has been called. -/
  closed : Bool := false
  deriving BEq, Inhabited

/-- `ferror`: whether the error indicator is set. -/
def File.ferror (f : File) : Bool := f.error

/-- The offset at which reading stops: the end of the input, or `failAt` if that is earlier. -/
def File.readLimit (f : File) : Nat :=
  match f.failAt with
  | some k => min k f.data.size
  | none => f.data.size

/-- Whether reading stops at `readLimit` with an error and not at the end of the input. -/
def File.readFails (f : File) : Bool := f.failAt.any (· ≤ f.data.size)

/-- `fgetc`: the next byte, or `none` (`EOF`) at the end of the input or on an error. -/
def File.fgetc (f : File) : Option UInt8 × File :=
  if f.pos < f.readLimit then (some (f.data.get! f.pos), { f with pos := f.pos + 1 })
  else (none, { f with error := f.error || f.readFails })

/-- `ungetc` of the byte just read: the position goes back over it. Any other push back is not
modelled and changes nothing. -/
def File.ungetc (f : File) (c : UInt8) : File :=
  if 0 < f.pos && f.data.get! (f.pos - 1) == c then { f with pos := f.pos - 1 } else f

/-- `myfeof` (`bzlib.c:905-912`): whether `fgetc` gives no byte. A failed read counts as the end
of the file, and sets the error indicator. -/
def File.atEof (f : File) : Bool × File :=
  match f.fgetc with
  | (none, f) => (true, f)
  | (some c, f) => (false, f.ungetc c)

/-- `fread(buf, 1, n, f)`: up to `n` bytes, fewer only at the end of the input or on an error. -/
def File.fread (f : File) (n : Nat) : ByteArray × File :=
  let take := min n (f.readLimit - f.pos)
  let got := f.data.extract f.pos (f.pos + take)
  (got, { f with pos := f.pos + got.size, error := f.error || (decide (take < n) && f.readFails) })

/-- `fwrite(bytes, 1, bytes.size, f)`: the number of bytes taken. An empty write does nothing. -/
def File.fwrite (f : File) (bytes : ByteArray) : Nat × File :=
  if bytes.isEmpty then (0, f)
  else
    match f.script with
    | [] => (bytes.size, { f with written := f.written ++ bytes })
    | .ok :: script => (bytes.size, { f with written := f.written ++ bytes, script })
    | .fail accepted :: script =>
      let taken := bytes.extract 0 accepted
      (taken.size, { f with written := f.written ++ taken, script, error := true })

/-- `fflush`, whose result the library ignores: it looks at the error indicator. -/
def File.fflush (f : File) : File :=
  match f.script with
  | [] => f
  | .ok :: script => { f with script }
  | .fail _ :: script => { f with script, error := true }

/-- `fclose`, whose result the library ignores. -/
def File.fclose (f : File) : File := { f with closed := true }

/-- What `bzopen_or_bzdopen` can reach: the standard files and the one file it may open. -/
structure Host where
  /-- What `stdin` names. -/
  stdin : File := {}
  /-- What `stdout` names. -/
  stdout : File := {}
  /-- What the one `fopen` or `fdopen` returns: a file, or `none` if it fails. -/
  opened : Option File := none
  deriving Inhabited

/-- The compressor of a write handle: its state and the totals of `bz_stream`. -/
structure Writer where
  /-- The `EState`. -/
  state : Stream.Compress.State
  /-- `strm.total_in`: the input bytes compressed. -/
  totalIn : Nat := 0
  /-- `strm.total_out`: the bytes the compressor has put out, written or not. -/
  totalOut : Nat := 0

/-- The `bz_stream` of a handle: which way it goes and where it is. -/
inductive Strm where
  /-- A read handle's decompressor. -/
  | decompress (state : Stream.Decompress.State)
  /-- A write handle's compressor. -/
  | compress (writer : Writer)

/-- A `bzFile` (`bzlib.c:892-902`). `initialisedOk` is true of every handle a caller gets
(`bzlib.c:957`, `bzlib.c:1140`), and `bufN` only counts the bytes put into `buf` on the way to
`avail_in`. -/
structure Handle where
  /-- `handle`: the file. -/
  file : File
  /-- `strm`: the stream. -/
  strm : Strm
  /-- The `avail_in` bytes at `next_in`: input not yet used. In a read handle, what was read
  from the file or given to `readOpen`; in a write handle, what a failed call left. -/
  unused : ByteArray := .empty
  /-- `lastErr`: the code the last call stored. -/
  lastErr : Code := .ok

/-- `writing`: whether the handle was opened for writing. -/
def Handle.writing (h : Handle) : Bool :=
  match h.strm with
  | .compress _ => true
  | .decompress _ => false

/-- What one call of the layer shows its caller. -/
structure Reply (α : Type) where
  /-- The code stored in `*bzerror` (`*errnum` for `BZ2_bzerror`); `none` if the function
  stores none. -/
  code : Option Code
  /-- The result. -/
  value : α
  /-- The handle after the call: `none` once closed, if it was not opened, and if the call was
  given `NULL`. -/
  handle : Option Handle
  /-- The `FILE` the call worked on, as the call leaves it; `none` if it had none. -/
  file : Option File
  /-- The live allocations after the call. -/
  alloc : Alloc

/-- The reply with another result. -/
def Reply.map {α β : Type} (f : α → β) (r : Reply α) : Reply β :=
  { code := r.code, value := f r.value, handle := r.handle, file := r.file, alloc := r.alloc }

/-- `BZ_SETERR` (`bzlib.c:886-890`) and the return after it: the code goes to `*bzerror` and,
if there is a handle, to its `lastErr`. -/
def setErr {α : Type} (h : Option Handle) (code : Code) (value : α) (alloc : Alloc) : Reply α :=
  { code := some code, value, handle := h.map ({ · with lastErr := code }),
    file := h.map Handle.file, alloc }

/-- An open function that fails with `code`: no handle, and the file as it was. -/
private def refuse (f : Option File) (code : Code) (alloc : Alloc) : Reply Unit :=
  { code := some code, value := (), handle := none, file := f, alloc }

/-- `BZ2_bzWriteOpen` (`bzlib.c:915-959`): checks the arguments and the error indicator,
allocates the `bzFile` and initialises the compressor, with a work factor of 30 for 0. -/
def writeOpen (f : Option File) (blockSize100k verbosity workFactor : Int) (alloc : Alloc) :
    Reply Unit :=
  match f with
  | none => refuse none .paramError alloc
  | some f =>
    if blockSize100k < 1 || 9 < blockSize100k || workFactor < 0 || 250 < workFactor
        || verbosity < 0 || 4 < verbosity then refuse (some f) .paramError alloc
    else if f.ferror then refuse (some f) .ioError alloc
    else
      match alloc.take with
      | none => refuse (some f) .memError alloc.afterFailure
      | some alloc =>
        let workFactor := if workFactor == 0 then 30 else workFactor
        match Stream.Compress.init blockSize100k.toNat workFactor.toNat alloc with
        | (_, some state, alloc) =>
          setErr (some { file := f, strm := .compress { state } }) .ok () alloc
        | (status, none, alloc) => refuse (some f) (.stream status) alloc.give

/-- Passes enough for any loop over the compressor's output: a pass that does not end the loop
puts out `maxUnused` bytes, and an `int` of input, with what is pending, is nowhere near this
many buffers. -/
def outputFuel : Nat := 2 ^ 32

/-- The `while (True)` of `BZ2_bzWrite` (`bzlib.c:987-1004`): compress into the buffer and write
it out until the input is used. Returns the code, the compressor, the input left and the file.
The code after `fuel` passes is never reached. -/
def writeLoop : Nat → Writer → ByteArray → File → Alloc → Code × Writer × ByteArray × File
  | 0, w, input, file, _ => (.sequenceError, w, input, file)
  | fuel + 1, w, input, file, alloc =>
    let (r, state, _) := Stream.Compress.step w.state .run input maxUnused alloc
    let w : Writer :=
      { state, totalIn := w.totalIn + r.consumed, totalOut := w.totalOut + r.produced.size }
    let input := input.extract r.consumed input.size
    if r.status != .runOk then (.stream r.status, w, input, file)
    else
      let (n, file) := file.fwrite r.produced
      if n != r.produced.size || file.ferror then (.ioError, w, input, file)
      else if input.isEmpty then (.ok, w, input, file)
      else writeLoop fuel w input file alloc

/-- `BZ2_bzWrite(bzerror, b, buf, len)` (`bzlib.c:963-1005`); `buf = none` is `NULL`. -/
def write (h : Option Handle) (buf : Option ByteArray) (len : Int) (alloc : Alloc) : Reply Unit :=
  match h, buf with
  | none, _ => setErr none .paramError () alloc
  | some h, none => setErr (some h) .paramError () alloc
  | some h, some buf =>
    if len < 0 then setErr (some h) .paramError () alloc
    else
      match h.strm with
      | .decompress _ => setErr (some h) .sequenceError () alloc
      | .compress w =>
        if h.file.ferror then setErr (some h) .ioError () alloc
        else if len == 0 then setErr (some h) .ok () alloc
        else
          let (code, w, unused, file) :=
            writeLoop outputFuel w (buf.extract 0 len.toNat) h.file alloc
          setErr (some { h with file, strm := .compress w, unused }) code () alloc

/-- The `while (True)` of `BZ2_bzWriteClose64` (`bzlib.c:1049-1065`): finish the stream and write
it out. Returns the code, `BZ_OK` when the stream is finished and written, the compressor, the
input left and the file. The code after `fuel` passes is never reached. -/
def finishLoop : Nat → Writer → ByteArray → File → Alloc → Code × Writer × ByteArray × File
  | 0, w, input, file, _ => (.sequenceError, w, input, file)
  | fuel + 1, w, input, file, alloc =>
    let (r, state, _) := Stream.Compress.step w.state .finish input maxUnused alloc
    let w : Writer :=
      { state, totalIn := w.totalIn + r.consumed, totalOut := w.totalOut + r.produced.size }
    let input := input.extract r.consumed input.size
    if r.status != .finishOk && r.status != .streamEnd then (.stream r.status, w, input, file)
    else
      let (n, file) := file.fwrite r.produced
      if n != r.produced.size || file.ferror then (.ioError, w, input, file)
      else if r.status == .streamEnd then (.ok, w, input, file)
      else finishLoop fuel w input file alloc

/-- The four counters `BZ2_bzWriteClose64` stores through its pointers. -/
structure Counts where
  /-- `*nbytes_in_lo32`. -/
  inLo : UInt32 := 0
  /-- `*nbytes_in_hi32`. -/
  inHi : UInt32 := 0
  /-- `*nbytes_out_lo32`. -/
  outLo : UInt32 := 0
  /-- `*nbytes_out_hi32`. -/
  outHi : UInt32 := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The totals as the two 32-bit halves `bz_stream` keeps them in. -/
def Writer.counts (w : Writer) : Counts :=
  { inLo := w.totalIn.toUInt32, inHi := (w.totalIn >>> 32).toUInt32,
    outLo := w.totalOut.toUInt32, outHi := (w.totalOut >>> 32).toUInt32 }

/-- `BZ2_bzWriteClose64` (`bzlib.c:1021-1086`). The result is what the counters hold afterwards:
`none` if the call did not touch them, zeros if it failed after clearing them.

Without `abandon` the stream is finished only if `lastErr` is `BZ_OK` (`bzlib.c:1048`);
otherwise the file is flushed, the handle freed and the answer is `BZ_OK` all the same. A call
that fails keeps the handle. With `abandon` it always frees it. -/
def writeClose64 (h : Option Handle) (abandon : Bool) (alloc : Alloc) : Reply (Option Counts) :=
  match h with
  | none => setErr none .ok none alloc
  | some h =>
    match h.strm with
    | .decompress _ => setErr (some h) .sequenceError none alloc
    | .compress w =>
      if !abandon && h.file.ferror then setErr (some h) .ioError none alloc
      else
        let (code, w, unused, file) :=
          if !abandon && h.lastErr == .ok then finishLoop outputFuel w h.unused h.file alloc
          else (.ok, w, h.unused, h.file)
        let kept : Handle := { h with file, strm := .compress w, unused }
        if code != .ok then setErr (some kept) code (some {}) alloc
        else
          let file := if !abandon && !file.ferror then file.fflush else file
          if !abandon && file.ferror then
            setErr (some { kept with file }) .ioError (some {}) alloc
          else
            { code := some .ok, value := some w.counts, handle := none, file := some file,
              alloc := (Stream.Compress.close w.state alloc).give }

/-- `BZ2_bzWriteClose` (`bzlib.c:1009-1018`): `writeClose64` with only the low halves of the
totals, `(nbytes_in, nbytes_out)`. -/
def writeClose (h : Option Handle) (abandon : Bool) (alloc : Alloc) :
    Reply (Option (UInt32 × UInt32)) :=
  (writeClose64 h abandon alloc).map (·.map fun c => (c.inLo, c.outLo))

/-- `BZ2_bzReadOpen` (`bzlib.c:1090-1142`): checks the arguments and the error indicator,
allocates the `bzFile`, copies the `nUnused` bytes of `unused` (`none` is `NULL`) into its buffer
and initialises the decompressor. -/
def readOpen (f : Option File) (verbosity small : Int) (unused : Option ByteArray)
    (nUnused : Int) (alloc : Alloc) : Reply Unit :=
  match f with
  | none => refuse none .paramError alloc
  | some f =>
    if (small != 0 && small != 1) || verbosity < 0 || 4 < verbosity
        || (unused.isNone && nUnused != 0)
        || (unused.isSome && (nUnused < 0 || (maxUnused : Int) < nUnused)) then
      refuse (some f) .paramError alloc
    else if f.ferror then refuse (some f) .ioError alloc
    else
      match alloc.take with
      | none => refuse (some f) .memError alloc.afterFailure
      | some alloc =>
        match Stream.Decompress.init (small == 1) alloc with
        | (_, some state, alloc) =>
          let unused := (unused.getD .empty).extract 0 nUnused.toNat
          setErr (some { file := f, strm := .decompress state, unused }) .ok () alloc
        | (status, none, alloc) => refuse (some f) (.stream status) alloc.give

/-- `BZ2_bzReadClose` (`bzlib.c:1146-1160`): frees a read handle; the file stays open. -/
def readClose (h : Option Handle) (alloc : Alloc) : Reply Unit :=
  match h with
  | none => setErr none .ok () alloc
  | some h =>
    match h.strm with
    | .compress _ => setErr (some h) .sequenceError () alloc
    | .decompress state =>
      { code := some .ok, value := (), handle := none, file := some h.file,
        alloc := (Stream.Decompress.close state alloc).give }

/-- The refill of `BZ2_bzRead` (`bzlib.c:1192-1200`): when no input is left and `myfeof` says
there is more, read up to a buffer of it. The first component is the input for the
decompressor, `none` if `fread` failed. -/
def refill (unused : ByteArray) (file : File) : Option ByteArray × File :=
  if !unused.isEmpty then (some unused, file)
  else
    let (eof, file) := file.atEof
    if eof then (some unused, file)
    else
      let (got, file) := file.fread maxUnused
      (if file.ferror then none else some got, file)

/-- What the loop of `BZ2_bzRead` leaves behind. -/
structure ReadState where
  /-- The code of the call. -/
  code : Code
  /-- The decompressor. -/
  state : Stream.Decompress.State
  /-- The input not yet used. -/
  unused : ByteArray
  /-- The file. -/
  file : File
  /-- The bytes written to the caller's buffer. -/
  out : ByteArray
  /-- The allocator. -/
  alloc : Alloc

/-- The `while (True)` of `BZ2_bzRead` (`bzlib.c:1187-1217`), for a buffer of `len` bytes of
which `out` is filled. The code after `fuel` passes is never reached. -/
def readLoop (len : Nat) : Nat → ReadState → ReadState
  | 0, s => { s with code := .sequenceError }
  | fuel + 1, s =>
    if s.file.ferror then { s with code := .ioError }
    else
      match refill s.unused s.file with
      | (none, file) => { s with code := .ioError, file }
      | (some input, file) =>
        let (r, state, alloc) :=
          Stream.Decompress.step s.state input (len - s.out.size) s.alloc
        let unused := input.extract r.consumed input.size
        let out := s.out ++ r.produced
        let s : ReadState := { code := .stream r.status, state, unused, file, out, alloc }
        if r.status != .ok && r.status != .streamEnd then s
        else
          -- `myfeof` is called after every `BZ_OK`, whatever is left of the input
          let (eof, file) := if r.status == .ok then file.atEof else (false, file)
          let s := { s with file }
          if eof && unused.isEmpty && out.size < len then { s with code := .unexpectedEof }
          else if r.status == .streamEnd then s
          else if out.size == len then s
          else readLoop len fuel s

/-- `BZ2_bzRead(bzerror, b, buf, len)` (`bzlib.c:1164-1220`); `hasBuf = false` is a null `buf`.
The result is the bytes read, as many as the return value: with `BZ_OK` or `BZ_STREAM_END` the
bytes put in the buffer, else none.

`myfeof` takes a failed read for the end of the file, so a read error can come out as
`BZ_UNEXPECTED_EOF` (`bzlib.c:1192`, `bzlib.c:1207-1209`). -/
def read (h : Option Handle) (hasBuf : Bool) (len : Int) (alloc : Alloc) : Reply ByteArray :=
  match h with
  | none => setErr none .paramError .empty alloc
  | some h =>
    if !hasBuf || len < 0 then setErr (some h) .paramError .empty alloc
    else
      match h.strm with
      | .compress _ => setErr (some h) .sequenceError .empty alloc
      | .decompress state =>
        if len == 0 then setErr (some h) .ok .empty alloc
        else
          -- every pass after the first reads at least a byte of the file
          let s := readLoop len.toNat (h.file.data.size - h.file.pos + 2)
            { code := .ok, state, unused := h.unused, file := h.file, out := .empty, alloc }
          let value := if s.code == .ok || s.code == .streamEnd then s.out else .empty
          setErr (some { h with file := s.file, strm := .decompress s.state, unused := s.unused })
            s.code value s.alloc

/-- `BZ2_bzReadGetUnused` (`bzlib.c:1224-1241`); `hasPtrs = false` is a null `unused` or
`nUnused`. The result is the unused bytes, if the call stores them. It stores `BZ_OK` in
`lastErr`, so a second call answers `BZ_SEQUENCE_ERROR`. -/
def readGetUnused (h : Option Handle) (hasPtrs : Bool) (alloc : Alloc) :
    Reply (Option ByteArray) :=
  match h with
  | none => setErr none .paramError none alloc
  | some h =>
    if h.lastErr != .streamEnd then setErr (some h) .sequenceError none alloc
    else if !hasPtrs then setErr (some h) .paramError none alloc
    else setErr (some h) .ok (some h.unused) alloc

/-- What the mode string of `bzopen` and `bzdopen` asks for. -/
structure Mode where
  /-- `writing`: the last of `r` and `w` was `w`. -/
  writing : Bool := false
  /-- `smallMode`: there is an `s`. -/
  small : Bool := false
  /-- `blockSize100k`: the last digit, before it is brought into range. -/
  blockSize100k : Nat := 9
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The loop over the mode string (`bzlib.c:1405-1419`), which is a C string: it ends at the
first NUL. Other characters are ignored. -/
def parseMode (mode : String) : Mode :=
  (mode.toList.takeWhile (· != '\x00')).foldl (init := {}) fun m c =>
    if c == 'r' then { m with writing := false }
    else if c == 'w' then { m with writing := true }
    else if c == 's' then { m with small := true }
    else if c.isDigit then { m with blockSize100k := c.toNat - '0'.toNat }
    else m

/-- Whether `path` is `NULL` or the empty C string (`bzlib.c:1424`). -/
def emptyPath (path : Option String) : Bool :=
  path.all fun p => p.toList.head?.all (· == '\x00')

/-- `bzopen_or_bzdopen` (`bzlib.c:1385-1454`), `fromFd` being `open_mode == 1`; `mode = none` is
`NULL`. An empty path means `stdin` or `stdout`, and a file opened here is closed again if the
handle cannot be made. The level is brought into 1..9 and the work factor is 30. -/
def openMode (host : Host) (path mode : Option String) (fromFd : Bool) (alloc : Alloc) :
    Reply Unit :=
  let nothing : Reply Unit := { code := none, value := (), handle := none, file := none, alloc }
  match mode with
  | none => nothing
  | some mode =>
    let m := parseMode mode
    let fp : Option File :=
      if !fromFd && emptyPath path then
        some { (if m.writing then host.stdout else host.stdin) with std := true }
      else host.opened.map ({ · with std := false })
    match fp with
    | none => nothing
    | some fp =>
      let r :=
        if m.writing then
          writeOpen (some fp) (min (max m.blockSize100k 1) 9 : Nat) 0 30 alloc
        else readOpen (some fp) 0 (if m.small then 1 else 0) (some .empty) 0 alloc
      let file := if r.handle.isNone && !fp.std then fp.fclose else fp
      { code := none, value := (), handle := r.handle, file := some file, alloc := r.alloc }

/-- `BZ2_bzopen` (`bzlib.c:1463-1468`). -/
def bzopen (host : Host) (path mode : Option String) (alloc : Alloc) : Reply Unit :=
  openMode host path mode false alloc

/-- `BZ2_bzdopen` (`bzlib.c:1472-1477`): `host.opened` is what `fdopen` returns for the
descriptor. -/
def bzdopen (host : Host) (mode : Option String) (alloc : Alloc) : Reply Unit :=
  openMode host none mode true alloc

/-- `BZ2_bzread` (`bzlib.c:1481-1491`): the return value and the bytes read. After
`BZ_STREAM_END` it is 0 without a call to `BZ2_bzRead`; on an error it is -1. -/
def bzread (h : Handle) (hasBuf : Bool) (len : Int) (alloc : Alloc) : Reply (Int × ByteArray) :=
  if h.lastErr == .streamEnd then
    { code := none, value := (0, .empty), handle := some h, file := some h.file, alloc }
  else
    let r := read (some h) hasBuf len alloc
    let value : Int × ByteArray :=
      if r.code == some .ok || r.code == some .streamEnd then (r.value.size, r.value)
      else (-1, .empty)
    { code := none, value, handle := r.handle, file := r.file, alloc := r.alloc }

/-- `BZ2_bzwrite` (`bzlib.c:1495-1505`): `len` if `BZ2_bzWrite` answers `BZ_OK`, else -1. -/
def bzwrite (h : Option Handle) (buf : Option ByteArray) (len : Int) (alloc : Alloc) : Reply Int :=
  let r := write h buf len alloc
  let value := if r.code == some .ok then len else -1
  { code := none, value, handle := r.handle, file := r.file, alloc := r.alloc }

/-- `BZ2_bzflush` (`bzlib.c:1509-1513`): does nothing and returns 0. -/
def bzflush (h : Option Handle) (alloc : Alloc) : Reply Int :=
  { code := none, value := 0, handle := h, file := h.map Handle.file, alloc }

/-- `BZ2_bzclose` (`bzlib.c:1517-1535`): closes the handle and then the file, unless it is
`stdin` or `stdout`. A write handle whose close fails is closed again with `abandon`
(`bzlib.c:1526-1527`). -/
def bzclose (h : Option Handle) (alloc : Alloc) : Reply Unit :=
  match h with
  | none => { code := none, value := (), handle := none, file := none, alloc }
  | some h =>
    let r : Reply Unit :=
      if h.writing then
        let r := writeClose (some h) false alloc
        if r.code == some .ok then r.map fun _ => ()
        else (writeClose r.handle true r.alloc).map fun _ => ()
      else readClose (some h) alloc
    { code := none, value := (), handle := r.handle,
      file := r.file.map fun f => if f.std then f else f.fclose, alloc := r.alloc }

/-- `bzerrorstrings` (`bzlib.c:1542-1559`). -/
def errorStrings : Array String :=
  #["OK", "SEQUENCE_ERROR", "PARAM_ERROR", "MEM_ERROR", "DATA_ERROR", "DATA_ERROR_MAGIC",
    "IO_ERROR", "UNEXPECTED_EOF", "OUTBUFF_FULL", "CONFIG_ERROR", "???", "???", "???", "???",
    "???", "???"]

/-- `BZ2_bzerror` (`bzlib.c:1562-1569`): the string for `lastErr`, and `lastErr` in `*errnum`,
a positive code counting as `BZ_OK`. The handle is not changed. -/
def bzerror (h : Handle) (alloc : Alloc) : Reply String :=
  let code := if 0 < h.lastErr.value then .ok else h.lastErr
  { code := some code, value := errorStrings[(-code.value).toNat]!, handle := some h,
    file := some h.file, alloc }

end Bzip2.Oracle.Stdio
