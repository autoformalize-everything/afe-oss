import Bzip2.Oracle.Stdio
import Bzip2.Ffi.Unit.Bytes

/-!
The stdio layer of the oracle (`Bzip2.Oracle.Stdio`), for `fuzz/unit/stdio_diff.c`, which
compares it with libbz2's functions on a `FILE` (`bzlib.c:915-1241`, `bzlib.c:1463-1569`).

One export, `run`, replays a list of calls. The harness makes the calls on libbz2 first and hands
over those it made, so this module chooses none: it has no rule about which calls the model
covers. It keeps what a C program would hold between calls, namely three `FILE`s (the one that
`fopen` returns, `stdin` and `stdout`), at most one handle and the allocator, and after each call
it appends to a trace everything a caller can see. The harness builds the same trace from libbz2
and compares the two field by field.

A call is eight words: the function (`Op`), whether `bzerror` is `NULL`, four arguments, and the
offset and length of its buffer in `blob` (length `2^32 - 1` for `NULL`). A trace entry is a tag
byte, the length as a word and that many bytes; `record` gives the order.
-/

namespace Bzip2.Ffi.Unit.Stdio

open Bzip2.Ffi.Unit
open Bzip2.Oracle.Stdio
open Bzip2.Oracle.Stream (Alloc)

/-- The word that stands for "none": a `NULL` buffer, no failure. -/
def absent : Nat := 0xFFFFFFFF

/-- What `*bzerror` and `*errnum` hold when the call stored nothing. -/
def noCode : Int := 99

/-- What an output argument holds when the call left it alone: the word `0xA5A5A5A5`, as the
`int` it stands for (an `Int` outside 32 bits would be a GMP number, held for good). -/
def untouched : Int := -0x5A5A5A5B

/-- The functions, numbered as in the harness. -/
inductive Op where
  /-- `BZ2_bzReadOpen`. -/
  | readOpen
  /-- `BZ2_bzWriteOpen`. -/
  | writeOpen
  /-- `BZ2_bzRead`. -/
  | read
  /-- `BZ2_bzWrite`. -/
  | write
  /-- `BZ2_bzReadGetUnused`. -/
  | readGetUnused
  /-- `BZ2_bzReadClose`. -/
  | readClose
  /-- `BZ2_bzWriteClose64`. -/
  | writeClose64
  /-- `BZ2_bzWriteClose`. -/
  | writeClose
  /-- `BZ2_bzopen`. -/
  | bzopen
  /-- `BZ2_bzdopen`. -/
  | bzdopen
  /-- `BZ2_bzread`. -/
  | bzread
  /-- `BZ2_bzwrite`. -/
  | bzwrite
  /-- `BZ2_bzflush`. -/
  | bzflush
  /-- `BZ2_bzclose`. -/
  | bzclose
  /-- The caller's own `fread` on the file, between handles. -/
  | callerRead
  /-- The caller reads what is left of a file, at the end of the program. -/
  | drain

/-- The `Op` numbered `n`; `drain` for any other number. -/
def Op.ofNat : Nat → Op
  | 0 => .readOpen
  | 1 => .writeOpen
  | 2 => .read
  | 3 => .write
  | 4 => .readGetUnused
  | 5 => .readClose
  | 6 => .writeClose64
  | 7 => .writeClose
  | 8 => .bzopen
  | 9 => .bzdopen
  | 10 => .bzread
  | 11 => .bzwrite
  | 12 => .bzflush
  | 13 => .bzclose
  | 14 => .callerRead
  | _ => .drain

/-- One call of the program. -/
structure Call where
  /-- The number of the function. -/
  op : Nat
  /-- Whether `bzerror` is `NULL`. -/
  bzNull : Bool
  /-- The first argument: a file, or whether the handle is passed. -/
  a : Nat
  /-- The second argument. -/
  b : Nat
  /-- The third argument. -/
  c : Nat
  /-- The fourth argument. -/
  d : Nat
  /-- The buffer passed to the call; `none` is `NULL`. -/
  buf : Option ByteArray

/-- The `int` whose two's complement is the word `w`. -/
def signed (w : Nat) : Int := w.toUInt32.toInt32.toInt

/-- What stays the same through a program. -/
structure Env where
  /-- Whether the harness runs on the C library's own `FILE`s. -/
  real : Bool
  /-- The bytes of the input file and of `stdin`. -/
  data : ByteArray
  /-- The offset at which reading them fails. -/
  failAt : Option Nat
  /-- What the output calls do: `stdin`'s, `stdout`'s, then one list for each `FILE` that
  `fopen` or the program makes, in the order they are made. -/
  scripts : Array (List Outcome)

/-- The script numbered `i`; empty past the last. -/
def Env.script (env : Env) (i : Nat) : List Outcome := env.scripts[i]?.getD []

/-- What the program holds between calls. -/
structure World where
  /-- The file `fopen` returns, `stdin` and `stdout`, as the last call on each left it. -/
  files : Array File
  /-- How much of each file's `written` is in the trace. -/
  reported : Array Nat
  /-- The open handle. -/
  handle : Option Handle := none
  /-- The index in `files` of the handle's file. -/
  slot : Nat := 0
  /-- The allocator. -/
  alloc : Alloc
  /-- The index of the script of the next new file. -/
  next : Nat := 3

/-- What one call showed, apart from the handle, the files and the allocator. -/
structure Obs where
  /-- `*bzerror`; `none` if the call stores none. -/
  code : Option Code := none
  /-- The return value, or the count `BZ2_bzReadGetUnused` stores. -/
  ret : Int := 0
  /-- The bytes delivered to the caller. -/
  data : ByteArray := .empty
  /-- The four counters of `BZ2_bzWriteClose64`, or the two of `BZ2_bzWriteClose`. -/
  counts : Array Int := Array.replicate 4 untouched

/-- A new file over the input, with the next script. -/
def World.renew (w : World) (env : Env) : World :=
  { w with
    files := w.files.set! 0
      { data := env.data, failAt := env.failAt, script := env.script w.next },
    reported := w.reported.set! 0 0,
    next := w.next + 1 }

/-- Before the caller uses the file of slot `slot`: a file that has been closed is replaced by a
new one. -/
def World.reopen (w : World) (env : Env) (slot : Nat) : World :=
  if slot == 0 && (w.files[0]!).closed then w.renew env else w

/-- Stores the file a reply returns in slot `slot`. -/
def World.store (w : World) (slot : Nat) (file : Option File) : World :=
  match file with
  | some f => { w with files := w.files.set! slot f }
  | none => w

/-- After an open call on the file of slot `slot`. -/
def World.opened {α : Type} (w : World) (slot : Nat) (r : Reply α) : World :=
  let w := { w.store slot r.file with alloc := r.alloc }
  match r.handle with
  | some h => { w with handle := some h, slot }
  | none => w

/-- After a call that was passed the handle `passed`. -/
def World.called {α : Type} (w : World) (passed : Option Handle) (r : Reply α) : World :=
  let w := { w.store w.slot r.file with alloc := r.alloc }
  match passed with
  | some _ => { w with handle := r.handle }
  | none => w

/-- The bytes of `b` as the characters with those numbers, as C sees a mode string. -/
def chars (b : ByteArray) : String := String.ofList (b.toList.map fun c => Char.ofNat c.toNat)

/-- `BZ2_bzopen` or, with `fromFd`, `BZ2_bzdopen`. The call's `a` chooses the path (`NULL`, empty
or a name), its `b` says whether `fopen` or `fdopen` fails, and its buffer is the mode. -/
def openByMode (env : Env) (w : World) (c : Call) (fromFd : Bool) : World × Obs :=
  let path : Option String :=
    match c.a with
    | 0 => none
    | 1 => some ""
    | _ => some "f"
  let mode := c.buf.map chars
  let std := !fromFd && emptyPath path
  let writing := mode.any fun m => (parseMode m).writing
  let fails := c.b != 0
  -- `fopen` or `fdopen` is called and succeeds: the program has a new file
  let w := if mode.isSome && !std && !fails then w.renew env else w
  let host : Host :=
    { stdin := w.files[1]!, stdout := w.files[2]!,
      opened := if fails then none else some (w.files[0]!) }
  let slot := if std then (if writing then 2 else 1) else 0
  let r := if fromFd then bzdopen host mode w.alloc else bzopen host path mode w.alloc
  (w.opened slot r, { ret := if r.handle.isSome then 1 else 0 })

/-- The counters selected by the bits of `mask`, the others untouched. -/
def select (mask : Nat) (values : Array UInt32) : Array Int :=
  Array.ofFn (n := 4) fun i =>
    match values[i.val]? with
    | some v => if mask.testBit i.val then (v.toNat : Int) else untouched
    | none => untouched

/-- Makes one call. -/
def exec (env : Env) (w : World) (c : Call) : World × Obs :=
  let passed : Option Handle := if c.a == 0 then none else w.handle
  match Op.ofNat c.op with
  | .readOpen =>
    let w := if c.a == 0 then w else w.reopen env (c.a - 1)
    let f := if c.a == 0 then none else w.files[c.a - 1]?
    let r := readOpen f (signed c.b) (signed c.c) c.buf (signed c.d) w.alloc
    (w.opened (c.a - 1) r, { code := r.code, ret := if r.handle.isSome then 1 else 0 })
  | .writeOpen =>
    let w := if c.a == 0 then w else w.reopen env (c.a - 1)
    let f := if c.a == 0 then none else w.files[c.a - 1]?
    let r := writeOpen f (signed c.b) (signed c.c) (signed c.d) w.alloc
    (w.opened (c.a - 1) r, { code := r.code, ret := if r.handle.isSome then 1 else 0 })
  | .read =>
    let r := read passed c.buf.isSome (signed c.b) w.alloc
    (w.called passed r, { code := r.code, ret := r.value.size, data := r.value })
  | .write =>
    let r := write passed c.buf (signed c.b) w.alloc
    (w.called passed r, { code := r.code })
  | .readGetUnused =>
    let r := readGetUnused passed (c.b == 0) w.alloc
    let obs : Obs :=
      match r.value with
      | some u => { code := r.code, ret := u.size, data := u }
      | none => { code := r.code, ret := untouched }
    (w.called passed r, obs)
  | .readClose =>
    let r := readClose passed w.alloc
    (w.called passed r, { code := r.code })
  | .writeClose64 =>
    let r := writeClose64 passed (c.b != 0) w.alloc
    let values :=
      match r.value with
      | some n => #[n.inLo, n.inHi, n.outLo, n.outHi]
      | none => #[]
    (w.called passed r, { code := r.code, counts := select c.c values })
  | .writeClose =>
    let r := writeClose passed (c.b != 0) w.alloc
    let values :=
      match r.value with
      | some (nIn, nOut) => #[nIn, nOut]
      | none => #[]
    (w.called passed r, { code := r.code, counts := select c.c values })
  | .bzopen => openByMode env w c false
  | .bzdopen => openByMode env w c true
  | .bzread =>
    -- the harness passes no null handle here (`bzlib.c:1484` reads through it)
    match w.handle with
    | none => (w, {})
    | some h =>
      let r := bzread h c.buf.isSome (signed c.b) w.alloc
      (w.called (some h) r, { code := r.code, ret := r.value.1, data := r.value.2 })
  | .bzwrite =>
    let r := bzwrite passed c.buf (signed c.b) w.alloc
    (w.called passed r, { code := r.code, ret := r.value })
  | .bzflush =>
    let r := bzflush passed w.alloc
    (w.called passed r, { code := r.code, ret := r.value })
  | .bzclose =>
    let r := bzclose passed w.alloc
    (w.called passed r, { code := r.code })
  | .callerRead =>
    let w := w.reopen env 0
    let (got, f) := (w.files[0]!).fread c.b
    (w.store 0 (some f), { ret := got.size, data := got })
  | .drain =>
    let f := w.files[c.a]!
    let (got, f) := f.fread (f.data.size + 1)
    (w.store c.a (some f), { ret := got.size, data := got })

/-- Appends one entry of the trace. -/
def field (out : ByteArray) (tag : UInt8) (bytes : ByteArray) : ByteArray :=
  Bytes.pushWord (out.push tag) bytes.size ++ bytes

/-- Appends an entry of one word, `v` in two's complement. -/
def intField (out : ByteArray) (tag : UInt8) (v : Int) : ByteArray :=
  field out tag (Bytes.ofInts #[v])

/-- Appends what a caller can see of the file in slot `slot`: the position (not on a real `FILE`,
where the harness cannot ask for it), the error indicator, whether it is closed, how much has
been written and the part of that not in the trace yet. -/
def recordFile (env : Env) (w : World) (slot : Nat) (out : ByteArray) : ByteArray × World :=
  let f := w.files[slot]!
  let from_ := w.reported[slot]!
  let out := intField out 9 (if env.real then -1 else f.pos)
  let out := intField out 10 (if f.error then 1 else 0)
  let out := intField out 11 (if f.closed then 1 else 0)
  let out := intField out 12 f.written.size
  let out := field out 13 (f.written.extract from_ f.written.size)
  (out, { w with reported := w.reported.set! slot f.written.size })

/-- Appends everything a caller can see after the call `c`: the function, `*bzerror`, the result,
the bytes delivered, whether there is a handle, the number and string of `BZ2_bzerror` on it,
the counters, the live allocations and the three files. -/
def record (env : Env) (w : World) (c : Call) (obs : Obs) (out : ByteArray) :
    ByteArray × World :=
  let code : Int :=
    match obs.code with
    | some code => if c.bzNull then noCode else code.value
    | none => noCode
  let (errnum, errstr) : Int × String :=
    match w.handle with
    | some h =>
      let r := bzerror h w.alloc
      (r.code.elim noCode Code.value, r.value)
    | none => (noCode, "")
  let out := intField out 0 c.op
  let out := intField out 1 code
  let out := intField out 2 obs.ret
  let out := field out 3 obs.data
  let out := intField out 4 (if w.handle.isSome then 1 else 0)
  let out := intField out 5 errnum
  let out := field out 6 errstr.toUTF8
  let out := field out 7 (Bytes.ofInts obs.counts)
  let out := intField out 8 w.alloc.live
  let (out, w) := recordFile env w 0 out
  let (out, w) := recordFile env w 1 out
  recordFile env w 2 out

/-- The calls in `words`, eight words each, with their buffers in `blob`. -/
def calls (words : Array Nat) (blob : ByteArray) : Array Call :=
  Array.ofFn (n := words.size / 8) fun i =>
    let j := 8 * i.val
    let off := words[j + 6]!
    let len := words[j + 7]!
    { op := words[j]!, bzNull := words[j + 1]! != 0, a := words[j + 2]!, b := words[j + 3]!,
      c := words[j + 4]!, d := words[j + 5]!,
      buf := if len == absent then none else some (blob.extract off (off + len)) }

/-- The scripts in `words`: their number, then each as its length and its outcomes, 0 for a
success and `k + 1` for a failure that takes `k` bytes. -/
def scripts (words : Array Nat) : Array (List Outcome) :=
  let step : Array (List Outcome) × Nat → Nat → Array (List Outcome) × Nat := fun (acc, i) _ =>
    let n := words[i]!
    let entry := (words.extract (i + 1) (i + 1 + n)).toList.map fun v =>
      if v == 0 then Outcome.ok else .fail (v - 1)
    (acc.push entry, i + 1 + n)
  (List.range words[0]!).foldl step (#[], 1) |>.1

/-- Replays the program and returns the trace. `setup` is three words: whether the files are the C
library's, how many allocations succeed before one fails and the offset at which reading fails
(`absent` for none). -/
@[export bzip2_unit_lean_stdio_run]
def run (setup words blob data scriptWords : ByteArray) : ByteArray :=
  let s := Bytes.words setup
  let option (v : Nat) : Option Nat := if v == absent then none else some v
  let env : Env :=
    { real := s[0]! != 0, data, failAt := option s[2]!,
      scripts := scripts (Bytes.words scriptWords) }
  let start : World :=
    { files := #[
        { data, failAt := env.failAt, script := env.script 2 },
        { data, failAt := env.failAt, script := env.script 0, std := true },
        { script := env.script 1, std := true }],
      reported := #[0, 0, 0],
      alloc := { failIn := option s[1]! } }
  let step : ByteArray × World → Call → ByteArray × World := fun (out, w) c =>
    let (w, obs) := exec env w c
    record env w c obs out
  (calls (Bytes.words words) blob).foldl step (ByteArray.empty, start) |>.1

end Bzip2.Ffi.Unit.Stdio
