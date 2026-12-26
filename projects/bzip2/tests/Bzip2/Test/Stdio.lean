import Bzip2.Oracle.Compress.Stream
import Bzip2.Oracle.Stdio

/-!
# Stdio layer tests

Tests for `Bzip2.Oracle.Stdio`, every one a `#guard`, so building this module runs them. The
compressed streams are the model's own, with `Bzip2.Oracle.Compress.Stream.compress` as the one
to compare with.

The inputs are small, because the guards run in the interpreter. `noise` does not compress, so
6000 bytes of it make a stream of more than one `BZ_MAX_UNUSED` buffer. Only the guard on a
failing `fwrite` inside `BZ2_bzWrite` needs a full block, of just over 100 000 bytes, since the
compressor puts nothing out before that.
-/

open Bzip2.Oracle.Stream
open Bzip2.Oracle.Stdio

namespace Bzip2.Test.Stdio

/-- `n` pseudo-random bytes (a linear congruential generator). -/
def noise (n : Nat) : ByteArray := Id.run do
  let mut x := 1
  let mut bytes := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    x := (x * 1103515245 + 12345) % 2147483648
    bytes := bytes.push (x >>> 16).toUInt8
  return bytes

/-- A short text with runs in it. -/
def text : ByteArray :=
  "hello, hello, helloooooooooooooooooooooo world\n".toUTF8

/-- Enough bytes that the stream of them takes two buffers. -/
def big : ByteArray := noise 6000

/-- The stream of `text`. -/
def textBz : ByteArray := Bzip2.Oracle.Compress.Stream.compress 9 text

/-- The stream of `big`. -/
def bigBz : ByteArray := Bzip2.Oracle.Compress.Stream.compress 9 big

#guard 5000 < bigBz.size

/- ## Writing -/

/-- One `write` of the next `chunk` bytes of `data` after another, until all are given or one
does not answer `BZ_OK`. -/
def writeFrom (data : ByteArray) (chunk : Nat) : Nat → Nat → Reply Unit → Reply Unit
  | 0, _, r => r
  | fuel + 1, pos, r =>
    if data.size ≤ pos || r.code != some .ok then r
    else
      let piece := data.extract pos (pos + chunk)
      writeFrom data chunk fuel (pos + piece.size)
        (write r.handle (some piece) piece.size r.alloc)

/-- `writeOpen` on a file with the output script `script`, then `data` written in chunks. -/
def writeAll (data : ByteArray) (chunk : Nat) (script : List Outcome := []) : Reply Unit :=
  writeFrom data chunk (data.size + 1) 0 (writeOpen (some { script }) 9 0 0 {})

/-- `writeAll` and then `writeClose64` without `abandon`. -/
def writeClosed (data : ByteArray) (chunk : Nat) (script : List Outcome := []) :
    Reply (Option Counts) :=
  let r := writeAll data chunk script
  writeClose64 r.handle false r.alloc

/-- The bytes `fwrite` has taken. -/
def writtenBy {α : Type} (r : Reply α) : ByteArray := (r.file.map File.written).getD .empty

/-- The stored code, whether a handle is left, and the live allocations. -/
def shows {α : Type} (r : Reply α) : Option Code × Bool × Nat :=
  (r.code, r.handle.isSome, r.alloc.live)

/- ## Reading -/

/-- A read handle on `file`. -/
def openFile (file : File) : Reply Unit := readOpen (some file) 0 0 none 0 {}

/-- A read handle on a file holding `data`. -/
def openRead (data : ByteArray) : Reply Unit := openFile { data }

/-- `read` calls of `chunk` bytes, until one does not answer `BZ_OK`: the bytes of all of them
and the last reply. -/
def readFrom (chunk : Nat) : Nat → Option Handle → Alloc → ByteArray → ByteArray × Reply ByteArray
  | 0, h, alloc, out => (out, read h true chunk alloc)
  | fuel + 1, h, alloc, out =>
    let r := read h true chunk alloc
    let out := out ++ r.value
    if r.code == some .ok then readFrom chunk fuel r.handle r.alloc out else (out, r)

/-- `readFrom` on a handle just opened. -/
def readAll (chunk : Nat) (r : Reply Unit) : ByteArray × Reply ByteArray :=
  readFrom chunk 20000 r.handle r.alloc .empty

/- ## Round trips -/

/- The stream written does not depend on how the input is cut, and is `compress`'s. -/
#guard [1, 7, 16, 1000].all fun chunk => writtenBy (writeClosed text chunk) == textBz
#guard [1000, 5999, 6000].all fun chunk => writtenBy (writeClosed big chunk) == bigBz

#guard shows (writeAll text 7) == (some .ok, true, 5)
#guard shows (writeClosed text 7) == (some .ok, false, 0)
#guard (writeClosed text 7).value
  == some { inLo := text.size.toUInt32, outLo := textBz.size.toUInt32 }
#guard (writeClosed big 1000).value == some { inLo := 6000, outLo := bigBz.size.toUInt32 }
/- `writeClose` reports the low halves. -/
#guard let r := writeAll text 7
  (writeClose r.handle false r.alloc).value == some (text.size.toUInt32, textBz.size.toUInt32)
#guard ({ state := { level := 9, workFactor := 30 }, totalIn := 2 ^ 32 + 5,
          totalOut := 3 * 2 ^ 32 + 7 } : Writer).counts
  == { inLo := 5, inHi := 1, outLo := 7, outHi := 3 }

/- Read back with various buffer sizes; the last reply is `BZ_STREAM_END`. -/
#guard [1, 13, 47, 5000].all fun chunk =>
  let (out, r) := readAll chunk (openRead textBz)
  out == text && r.code == some .streamEnd
#guard [999, 3000, 6000, 10000].all fun chunk =>
  let (out, r) := readAll chunk (openRead bigBz)
  out == big && r.code == some .streamEnd && r.file.map File.pos == some bigBz.size

/- A closed read handle leaves nothing allocated and the file open. -/
#guard let r := (readAll 100 (openRead textBz)).2
  let c := readClose r.handle r.alloc
  shows c == (some .ok, false, 0) && c.file.map File.closed == some false

/- `len = 0` reads nothing, not even from the file. -/
#guard let r := openRead textBz
  let r0 := read r.handle true 0 r.alloc
  r0.code == some .ok && r0.value.isEmpty && r0.file.map File.pos == some 0

/- After the end the decompressor is idle: another call is `BZ_SEQUENCE_ERROR`. -/
#guard let r := (readAll 100 (openRead textBz)).2
  (read r.handle true 1 r.alloc).code == some .sequenceError

/- ## Bytes after the stream -/

/-- `text`'s stream with bytes after it. -/
def withTail : ByteArray := textBz ++ "trailing".toUTF8

#guard let (out, r) := readAll 100 (openRead withTail)
  out == text && (readGetUnused r.handle true r.alloc).value == some "trailing".toUTF8

/- `unused` given to `readOpen` is read before the file: here the whole stream is. -/
#guard let r := readOpen (some {}) 0 0 (some withTail) withTail.size {}
  let (out, r) := readAll 100 r
  out == text && (readGetUnused r.handle true r.alloc).value == some "trailing".toUTF8

/- Two streams in one file, the second read with the first one's unused bytes and the file. -/
#guard
  let (out1, r) := readAll 6000 (openRead (bigBz ++ textBz))
  let u := readGetUnused r.handle true r.alloc
  let unused := u.value.getD .empty
  let c := readClose u.handle u.alloc
  let (out2, r2) := readAll 100 (readOpen c.file 0 0 (some unused) unused.size c.alloc)
  out1 == big && out2 == text && r2.code == some .streamEnd

/- `readGetUnused` stores `BZ_OK`, so only the first call after the end succeeds. -/
#guard let r := (readAll 100 (openRead withTail)).2
  let u := readGetUnused r.handle true r.alloc
  u.code == some .ok && (readGetUnused u.handle true u.alloc).code == some .sequenceError

/- Before the end it is `BZ_SEQUENCE_ERROR`; with a null pointer, `BZ_PARAM_ERROR`, and the
next call finds that in `lastErr`. -/
#guard (readGetUnused (openRead textBz).handle true {}).code == some .sequenceError
#guard (readGetUnused none true {}).code == some .paramError
#guard let r := (readAll 100 (openRead withTail)).2
  let u := readGetUnused r.handle false r.alloc
  u.code == some .paramError && (readGetUnused u.handle true u.alloc).code == some .sequenceError

/- ## A truncated file -/

/- `BZ_UNEXPECTED_EOF`, with no bytes reported. -/
#guard let (out, r) := readAll 100 (openRead (textBz.extract 0 (textBz.size - 1)))
  out.isEmpty && r.code == some .unexpectedEof && r.handle.isSome
#guard (readAll 100 (openRead .empty)).2.code == some .unexpectedEof
#guard (readAll 1000 (openRead (bigBz.extract 0 5500))).2.code == some .unexpectedEof

/- ## A read error -/

/- Inside what `fread` asks for: `BZ_IO_ERROR`, and every later call says so too. -/
#guard let (out, r) := readAll 1000 (openFile { data := bigBz, failAt := some 5500 })
  out.isEmpty && r.code == some .ioError && r.file.map File.error == some true
#guard let r := (readAll 100 (openFile { data := textBz, failAt := some 20 })).2
  (read r.handle true 100 r.alloc).code == some .ioError

/- Where a buffer ends, `myfeof` meets it and takes it for the end of the file:
`BZ_UNEXPECTED_EOF`, with the error indicator set. -/
#guard let r := (readAll 1000 (openFile { data := bigBz, failAt := some 5000 })).2
  r.code == some .unexpectedEof && r.file.map File.error == some true
#guard (readAll 100 (openFile { data := textBz, failAt := some 0 })).2.code
  == some .unexpectedEof

/- The `myfeof` after a `BZ_OK` sets the indicator also when input is left over and the call
succeeds; the next call finds it. -/
#guard
  let r := openFile { data := textBz ++ noise 5000, failAt := some 5000 }
  let r1 := read r.handle true 1 r.alloc
  r1.code == some .ok && r1.value.size == 1 && r1.file.map File.error == some true
    && (read r1.handle true 1 r1.alloc).code == some .ioError

/- A file whose indicator is already set is not opened. -/
#guard shows (openFile { error := true }) == (some .ioError, false, 0)
#guard shows (writeOpen (some { error := true }) 9 0 0 {}) == (some .ioError, false, 0)

/- ## A failing write -/

/- A short `fwrite` while finishing: `BZ_IO_ERROR`, and the handle stays. -/
#guard let r := writeClosed text 100 [.fail 10]
  shows r == (some .ioError, true, 5) && writtenBy r == textBz.extract 0 10
    && r.value == some {}

/- A whole count with the indicator set is an error too. -/
#guard let r := writeClosed text 100 [.fail 1000]
  r.code == some .ioError && writtenBy r == textBz

/- The second of two buffers fails. -/
#guard let r := writeClosed big 6000 [.ok, .fail 3]
  r.code == some .ioError && writtenBy r == bigBz.extract 0 5003

/- An error that shows only at `fflush`, after every `fwrite` took everything. -/
#guard let r := writeClosed text 100 [.ok, .fail 0]
  shows r == (some .ioError, true, 5) && writtenBy r == textBz && r.value == some {}

/- With the indicator set, `write` and `writeClose64` refuse, and only `abandon` frees. -/
#guard let r := writeClosed text 100 [.fail 0]
  let w := write r.handle (some text) text.size r.alloc
  let c := writeClose64 w.handle false w.alloc
  let a := writeClose64 c.handle true c.alloc
  w.code == some .ioError && c.code == some .ioError && c.value == none
    && shows a == (some .ok, false, 0)

/- `abandon` neither finishes nor flushes. -/
#guard let r := writeAll text 100 [.fail 0]
  let a := writeClose64 r.handle true r.alloc
  shows a == (some .ok, false, 0) && (writtenBy a).isEmpty
    && a.file.map File.script == some [.fail 0]
    && a.value == some { inLo := text.size.toUInt32 }

/- When `lastErr` is not `BZ_OK`, the close does not finish the stream and still answers
`BZ_OK`. -/
#guard let r := writeAll text 100
  let bad := read r.handle true 10 r.alloc
  let c := writeClose64 bad.handle false bad.alloc
  bad.code == some .sequenceError && shows c == (some .ok, false, 0) && (writtenBy c).isEmpty

/- ... but it does flush, which can fail. -/
#guard let r := writeAll text 100 [.fail 0]
  let bad := read r.handle true 10 r.alloc
  (writeClose64 bad.handle false bad.alloc).code == some .ioError

/- ## A failing write inside `BZ2_bzWrite` -/

/-- A full block at level 1 and a little more. -/
def block : ByteArray := noise 100100

/- The block is written out in buffers of 5000 bytes during the call. Its second `fwrite`
fails: `BZ_IO_ERROR`, the rest of the input stays with the handle, and `bzclose` still frees
everything. -/
#guard
  let o := writeOpen (some { script := [.ok, .fail 1] }) 1 0 0 {}
  let w := write o.handle (some block) block.size o.alloc
  let c := bzclose w.handle w.alloc
  w.code == some .ioError && (writtenBy w).size == 5001
    && (w.handle.map fun h => !h.unused.isEmpty) == some true
    && shows c == (none, false, 0) && c.file.map File.closed == some true

/- ## Parameter, sequence and memory errors -/

#guard (writeOpen none 9 0 0 {}).code == some .paramError
#guard [(0, 0, 0), (10, 0, 0), (9, -1, 0), (9, 5, 0), (9, 0, -1), (9, 0, 251)].all
  fun (level, verbosity, workFactor) =>
    shows (writeOpen (some {}) level verbosity workFactor {}) == (some .paramError, false, 0)
#guard shows (writeOpen (some {}) 1 4 250 {}) == (some .ok, true, 5)

#guard (readOpen none 0 0 none 0 {}).code == some .paramError
#guard [(-1, 0), (5, 0), (0, -1), (0, 2)].all fun (verbosity, small) =>
  (readOpen (some {}) verbosity small none 0 {}).code == some .paramError
#guard (readOpen (some {}) 0 0 none 1 {}).code == some .paramError
#guard (readOpen (some {}) 0 0 (some text) (-1) {}).code == some .paramError
#guard (readOpen (some {}) 0 0 (some (noise 5001)) 5001 {}).code == some .paramError
#guard shows (readOpen (some {}) 4 1 (some (noise 5000)) 5000 {}) == (some .ok, true, 2)

/- Null handles and buffers, and negative lengths. -/
#guard (write none (some text) 1 {}).code == some .paramError
#guard (write (writeAll text 100).handle none 1 {}).code == some .paramError
#guard (write (writeAll text 100).handle (some text) (-1) {}).code == some .paramError
#guard (read none true 1 {}).code == some .paramError
#guard (read (openRead textBz).handle false 1 {}).code == some .paramError
#guard (read (openRead textBz).handle true (-1) {}).code == some .paramError
#guard shows (readClose none {}) == (some .ok, false, 0)
#guard shows (writeClose64 none false {}) == (some .ok, false, 0)

/- The wrong direction: `BZ_SEQUENCE_ERROR`, and the handle stays. -/
#guard let r := write (openRead textBz).handle (some text) 1 {}
  r.code == some .sequenceError && r.handle.isSome
#guard (read (writeAll text 100).handle true 1 {}).code == some .sequenceError
#guard let r := writeAll text 100
  shows (readClose r.handle r.alloc) == (some .sequenceError, true, 5)
#guard let r := openRead textBz
  shows (writeClose64 r.handle false r.alloc) == (some .sequenceError, true, 2)

/- A failed allocation: of the `bzFile`, then of each thing the stream allocates. -/
#guard [0, 1].all fun n =>
  shows (readOpen (some {}) 0 0 none 0 { failIn := some n }) == (some .memError, false, 0)
#guard [0, 1, 2, 3, 4].all fun n =>
  shows (writeOpen (some {}) 9 0 0 { failIn := some n }) == (some .memError, false, 0)
/- The block array is allocated by the first `read`; its failure leaves the handle. -/
#guard let r := readOpen (some { data := textBz }) 0 0 none 0 { failIn := some 2 }
  let r1 := read r.handle true 100 r.alloc
  let c := readClose r1.handle r1.alloc
  shows r1 == (some .memError, true, 2) && shows c == (some .ok, false, 0)

/- ## Corrupt data -/

#guard (readAll 100 (openRead "not a bzip2 stream".toUTF8)).2.code == some .dataErrorMagic

/- A changed block CRC. -/
#guard (readAll 100 (openRead (textBz.set! 10 (textBz.get! 10 ^^^ 1)))).2.code
  == some .dataError

/- ## Mode strings -/

#guard parseMode "" == {}
#guard parseMode "r" == {}
#guard parseMode "rb" == {}
#guard parseMode "w" == { writing := true }
#guard parseMode "wb1" == { writing := true, blockSize100k := 1 }
#guard parseMode "rs" == { small := true }
#guard parseMode "w0" == { writing := true, blockSize100k := 0 }
/- The last `r` or `w` and the last digit count; the rest is ignored. -/
#guard parseMode "5rx+3w" == { writing := true, blockSize100k := 3 }
#guard parseMode "w9r" == {}
/- A C string ends at its first NUL. -/
#guard parseMode "r\x00w1s" == {}

/-- The level of a write handle. -/
def levelOf (r : Reply Unit) : Option Nat :=
  r.handle.bind fun h =>
    match h.strm with
    | .compress w => some w.state.level
    | .decompress _ => none

/- ## `bzopen`, `bzdopen`, `bzclose` -/

/-- A host whose `stdin` holds `text`'s stream and whose `fopen` gives `file`. -/
def host (file : Option File := some {}) : Host := { stdin := { data := textBz }, opened := file }

/- The level is brought into 1..9. -/
#guard levelOf (bzopen host (some "f") (some "w0") {}) == some 1
#guard levelOf (bzopen host (some "f") (some "w") {}) == some 9
#guard levelOf (bzopen host (some "f") (some "w3") {}) == some 3
#guard levelOf (bzdopen host (some "w5") {}) == some 5

#guard shows (bzopen host (some "f") (some "r") {}) == (none, true, 2)
#guard shows (bzopen host (some "f") none {}) == (none, false, 0)
#guard shows (bzopen (host none) (some "f") (some "r") {}) == (none, false, 0)
#guard shows (bzdopen (host none) (some "r") {}) == (none, false, 0)

/- A file opened here is closed when the handle cannot be made; `stdin` is not. -/
#guard let r := bzopen host (some "f") (some "r") { failIn := some 0 }
  r.handle.isNone && r.file.map File.closed == some true
#guard let r := bzopen host (some "") (some "r") { failIn := some 0 }
  r.handle.isNone && r.file.map File.closed == some false

/- A null or empty path is `stdin` or `stdout`, which `bzclose` leaves open. -/
#guard [none, some "", some "\x00f"].all fun path =>
  let r := bzopen (host none) path (some "r") {}
  r.handle.isSome && r.file.map File.std == some true
#guard let r := bzopen host none (some "r") {}
  let n := r.handle.map (bzread · true 100 r.alloc)
  n.any fun n =>
    let c := bzclose n.handle n.alloc
    n.value == ((text.size : Int), text) && shows c == (none, false, 0)
      && c.file.map File.closed == some false
#guard let r := bzopen host (some "") (some "w") {}
  let w := bzwrite r.handle (some text) text.size r.alloc
  let c := bzclose w.handle w.alloc
  w.value == (text.size : Int) && writtenBy c == textBz && c.file.map File.closed == some false

/- `bzdopen` does not take `stdin` for an empty path, and `bzclose` closes its file. -/
#guard let r := bzdopen host (some "w") {}
  let c := bzclose r.handle r.alloc
  c.file.map File.std == some false && c.file.map File.closed == some true

/- A failing `BZ2_bzclose` closes again with `abandon`: all is freed, the file closed. -/
#guard [[.fail 0], [.ok, .fail 0]].all fun script =>
  let r := bzopen (host (some { script })) (some "f") (some "w") {}
  let w := bzwrite r.handle (some text) text.size r.alloc
  let c := bzclose w.handle w.alloc
  shows c == (none, false, 0) && c.file.map File.closed == some true
#guard shows (bzclose none {}) == (none, false, 0)

/- ## `bzread`, `bzwrite`, `bzflush`, `bzerror` -/

/-- `check` of the handle a call left, `false` if it left none. -/
def withHandle {α : Type} (r : Reply α) (check : Handle → Bool) : Bool := r.handle.any check

/- `bzread` gives the count, 0 once the end has been met, and -1 on an error. -/
#guard withHandle (openRead textBz) fun h =>
  let r := bzread h true 1000 {}
  r.value == ((text.size : Int), text) && withHandle r fun h =>
    (bzread h true 1000 {}).value == (0, .empty) && (bzerror h {}).code == some .ok
#guard withHandle (openRead textBz) fun h => (bzread h true 10 {}).value == (10, text.extract 0 10)
#guard withHandle (openRead (textBz.extract 0 20)) fun h =>
  let r := bzread h true 1000 {}
  r.value == (-1, .empty) && withHandle r fun h => (bzerror h {}).value == "UNEXPECTED_EOF"

#guard (bzwrite none (some text) 3 {}).value == -1
#guard (bzwrite (openRead textBz).handle (some text) 3 {}).value == -1
#guard (bzwrite (writeAll text 100).handle (some text) 3 {}).value == 3
#guard (bzwrite (writeAll text 100).handle (some text) 0 {}).value == 0

#guard (bzflush none {}).value == 0
#guard shows (bzflush (writeAll text 100).handle { live := 5 }) == (none, true, 5)

/-- What `bzerror` answers for a handle whose last call stored `code`. -/
def errorOf (code : Code) : Bool × Option Code × String :=
  match (openRead textBz).handle with
  | none => (false, none, "")
  | some h =>
    let r := bzerror { h with lastErr := code } {}
    (r.handle.any (·.lastErr == code), r.code, r.value)

/- Every code the layer stores; a positive one reads as `BZ_OK`. -/
#guard [(Code.ok, "OK"), (.sequenceError, "SEQUENCE_ERROR"), (.paramError, "PARAM_ERROR"),
    (.memError, "MEM_ERROR"), (.dataError, "DATA_ERROR"), (.dataErrorMagic, "DATA_ERROR_MAGIC"),
    (.ioError, "IO_ERROR"), (.unexpectedEof, "UNEXPECTED_EOF")].all
  fun (code, name) => errorOf code == (true, some code, name)
#guard errorOf .streamEnd == (true, some .ok, "OK")
#guard [Code.ok, .streamEnd, .sequenceError, .paramError, .memError, .dataError,
  .dataErrorMagic, .ioError, .unexpectedEof].map Code.value == [0, 4, -1, -2, -3, -4, -5, -6, -7]

end Bzip2.Test.Stdio
