import fn.BZ2_bzWrite.Spec
import fn.BZ2_bzWrite.Stack
import fn.BZ2_bzWriteOpen.Example
import Bzip2.Bridge.Lifted.Library

/-!
# `BZ2_bzWrite`, run on handles that `BZ2_bzWriteOpen` made, and its stack bound is tight

The lifted function on the lifted library (`Library.link`), with the C library of `Stdio/Model.lean`
and `Libc`'s `malloc` and `free`. The lifted `BZ2_bzWriteOpen` opens a handle of level 1 on
`stdout`; the calls of `BZ2_bzWrite` follow each other in one memory. `call` compares each with the
Oracle's `write`: `*bzerror`, the handle's `lastErr`, `avail_in` and `next_in`, the compressor's
fields, the file, and that no object that the call made is live.

* bytes in several calls, no bytes, null `bzerror`;
* a null handle, a null buffer, a negative length: `BZ_PARAM_ERROR`;
* a handle opened for reading, and one whose compressor is finishing: `BZ_SEQUENCE_ERROR`;
* a file in error: `BZ_IO_ERROR`, before the loop and from `fwrite`.

**The stack.** The 5312 bytes are used when a block closes. At level 1 that is after 99981 bytes,
too many to sort here. So `small` lowers the field `s->nblockMAX` of the new handle to 1: writing
`AB` closes a block that holds `A`, and `closes` compares what is written with the Oracle's closing
of that block. With 5312 bytes free the call returns `BZ_OK`; with 16 fewer it stops with
`Stop.stack`. (`WriteRep` fixes `nblockMAX`, so this memory is outside `Pre`; the bound of
`BZ2_bzWrite_stack` is for every memory.)
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWrite.Example

open Bzip2.Bridge
open Bzip2.Bridge.Stdio
open Bzip2.Oracle.Stdio (File Code Handle Reply Writer maxUnused)
open Bzip2.Oracle.Stream.Compress (State)

/-! ## The environment and the memory -/

/-- The C library, with `stack` bytes of stack. -/
def base (stack : Nat) : Env := { BZ2_bzWriteOpen.Example.base [] with stack := stack }

/-- It meets the contract that `BZ2_bzWrite_refines` assumes. -/
theorem contract (stack : Nat) : Contract (base stack) Model.lib :=
  (BZ2_bzWriteOpen.Example.contract_and_heap []).1.congr rfl fun _ _ _ => rfl

/-- The lifted functions, tied to each other. -/
def env (stack : Nat) : Env := Library.link (base stack) (10 ^ 9)

/-- `stdout` with the file `out`, then the caller's `int` for `bzerror`, and its bytes. -/
def mem (out : File) (text : ByteArray) : Mem :=
  Meets.start { stdout := out } |>.push { bytes := Array.replicate 4 .undef, kind := .heap }
    |>.push { bytes := text.data.map fun b => .val b.toBitVec, kind := .heap }

/-- `&bzerror`, and the bytes from number `i` on. -/
def slot : Ptr := .mem (Model.base + 5) 0
def bytesAt (i : Nat) : Ptr := .mem (Model.base + 6) i

/-- The int at `o` of object `b`. -/
def word (m : Mem) (b o : Nat) : Option (BitVec 32) :=
  m[b]?.bind fun x => decode 32 (readBytes x.bytes o 4)

/-- The pointer at `o` of object `b`. -/
def ptr (m : Mem) (b o : Nat) : Option Ptr :=
  m[b]?.bind fun x => decodePtr (readBytes x.bytes o 8)

/-- The number of the object that a pointer at `o` of object `b` points to. -/
def target (m : Mem) (b o : Nat) : Nat :=
  match ptr m b o with
  | some (.mem d 0) => d
  | _ => m.size

/-! ## The calls -/

/-- Between two calls: the memory, the object of the `bzFile`, and the Oracle's handle. -/
structure Now where
  m : Mem
  hb : Nat
  h : Handle

/-- `BZ2_bzWriteOpen(NULL, stdout, 1, 0, 0)`. -/
def start (out : File) (text : ByteArray) : Option Now :=
  match ((env 0).call "BZ2_bzWriteOpen" [.ptr .null, .ptr (Model.stream 1),
      .int 32 (1 : BitVec 32), .int 32 (0 : BitVec 32), .int 32 (0 : BitVec 32)]).run
      (mem out text),
    (Bzip2.Oracle.Stdio.writeOpen (some { out with std := true }) 1 0 0 {}).handle with
  | .ok (.ptr (.mem hb 0), m), some h => some ⟨m, hb, h⟩
  | _, _ => none

/-- The file that `stdout` holds. -/
def file (m : Mem) : Option File := (Model.find m (Model.stream 1)).map fun r => r.2.2.2

/-- The fields of the state in object `d` are those of `s`. -/
def stateIs (m : Mem) (d : Nat) (s : State) : Bool :=
  word m d 8 == some (BitVec.ofNat 32 (BZ2_compressBlock.modeCode s.mode)) &&
    word m d 92 == some (BitVec.ofNat 32 (BZ2_compressBlock.charCode s.rl.ch)) &&
    word m d 96 == some (BitVec.ofNat 32 s.rl.len) &&
    word m d 108 == some (BitVec.ofNat 32 s.rl.block.size) &&
    word m d 660 == some (BitVec.ofNat 32 s.blockNo)

/-- The arguments: `bzerror`, `b`, `buf` and `len`. -/
def args (err b buf : Ptr) (len : Int) : List Val :=
  [.ptr err, .ptr b, .ptr buf, .int 32 (BitVec.ofInt 32 len)]

/-- One call with `stack` bytes of stack, for `len` bytes of `text` from number `i` on. The result
is `none` if the run stops or does not leave what the Oracle's call does with the code `c`. -/
def call (text : ByteArray) (err : Ptr) (i : Nat) (len : Int) (c : Code) (n : Now) : Option Now :=
  let r := Bzip2.Oracle.Stdio.write (some n.h) (some (text.extract i text.size)) len {}
  match (entry (env 5312) fuelBound (args err (.mem n.hb 0) (bytesAt i) len)).run n.m, r.handle with
  | .ok (_, m), some h =>
    let code := some (BitVec.ofInt 32 c.value)
    let good := r.code == some c && h.lastErr == c && word m n.hb 5096 == code &&
      word m (Model.base + 5) 0 == (if err == .null then word n.m (Model.base + 5) 0 else code) &&
      word m n.hb 5024 == some (BitVec.ofNat 32 h.unused.size) &&
      (match h.strm with
        | .compress w => stateIs m (target m n.hb 5064) w.state
        | .decompress _ => true) &&
      file m == some h.file && r.file == some h.file &&
      (List.range (m.size - n.m.size)).all fun k => !m[n.m.size + k]!.live
    if good then some ⟨m, n.hb, h⟩ else none
  | _, _ => none

/-- `ABRACADABRA`. -/
def text : ByteArray := "ABRACADABRA".toUTF8

-- `BZ_OK`: in three calls, one of them with no bytes and one with a null `bzerror`.
#guard ((start {} text).bind fun n => (call text slot 0 4 .ok n).bind fun n =>
  (call text slot 4 0 .ok n).bind (call text .null 4 7 .ok)).isSome
-- `BZ_PARAM_ERROR`: a negative length. The next call goes on.
#guard ((start {} text).bind fun n =>
  (call text slot 0 (-1) .paramError n).bind (call text slot 0 11 .ok)).isSome
-- `BZ_IO_ERROR` from the first `ferror` (`bzlib.c:978-979`): the file fails after the open.
#guard ((start {} text).bind fun n => call text slot 0 4 .ioError
  { n with
    m := match Model.find n.m (Model.stream 1) with
      | some (S, k, d, F) => Model.store n.m S k d { F with error := true }
      | none => n.m
    h := { n.h with file := { n.h.file with error := true } } }).isSome

/-- Bytes `bs` at `o` of object `b`. -/
def poke (m : Mem) (b o : Nat) (bs : List Byte) : Mem :=
  m.modify b fun x => { x with bytes := writeBytes x.bytes o bs }

-- `BZ_SEQUENCE_ERROR` from `BZ2_bzCompress` (`bzlib.c:452-453`): the compressor is finishing, as a
-- `BZ2_bzWriteClose64` that failed leaves it. The input stays in `avail_in`.
#guard ((start {} text).bind fun n => call text slot 0 4 .sequenceError
  { n with
    m := poke n.m (target n.m n.hb 5064) 8 (encode 32 (4 : BitVec 32))
    h := { n.h with strm := match n.h.strm with
      | .compress w => .compress { w with state := { w.state with mode := .finishing } }
      | s => s } }).isSome
-- `BZ_SEQUENCE_ERROR` from the function (`bzlib.c:976-977`): a handle opened for reading.
#guard ((start {} text).bind fun n =>
  (Bzip2.Oracle.Stdio.readOpen (some n.h.file) 0 0 none 0 {}).handle.bind fun h =>
    call text slot 0 4 .sequenceError
      { n with m := poke n.m n.hb 5012 (encode 8 (0 : BitVec 8)), h := h }).isSome

/-- `BZ_PARAM_ERROR` for a null `b` or `buf`: `*bzerror` has the Oracle's code, and `lastErr`, if
there is a handle. -/
def refused (nullHandle : Bool) (n : Now) : Bool :=
  let b : Ptr := if nullHandle then .null else .mem n.hb 0
  let r := Bzip2.Oracle.Stdio.write (if nullHandle then none else some n.h)
    (if nullHandle then some text else none) 4 {}
  let c := some (BitVec.ofInt 32 Code.paramError.value)
  match (entry (env 0) fuelBound (args slot b (if nullHandle then bytesAt 0 else .null) 4)).run n.m
  with
  | .ok (_, m) => r.code == some .paramError && word m (Model.base + 5) 0 == c &&
      word m n.hb 5096 == (if nullHandle then some 0 else c) && m.size == n.m.size
  | .error _ => false

#guard (start {} text).any (refused true)
#guard (start {} text).any (refused false)

/-! ## A block closes, and the stack bound is tight -/

/-- The handle with `s->nblockMAX = 1`. -/
def small (n : Now) : Now :=
  { n with m := poke n.m (target n.m n.hb 5064) 112 (encode 32 (1 : BitVec 32)) }

/-- `BZ2_bzWrite(&bzerror, b, "AB", 2)` on that handle. -/
def writeAB (stack : Nat) (n : Now) : Except Stop Mem :=
  ((entry (env stack) fuelBound (args slot (.mem n.hb 0) (bytesAt 0) 2)).run (small n).m).map (·.2)

/-- The Oracle's state with the block `A` closed and `B` pending. -/
def closed (n : Now) : Option State :=
  (Bzip2.Oracle.Stdio.write (some n.h) (some "AB".toUTF8) 2 {}).handle.bind fun h =>
    match h.strm with
    | .compress w => some (w.state.compressBlock false)
    | .decompress _ => none

/-- With exactly 5312 bytes free: the code is `c`, the file is `f` of the closed block's bytes and
of the file before, the next block is open with `B` pending, and the input is used up. -/
def closes (c : Code) (f : ByteArray → File → File) (n : Now) : Bool :=
  match writeAB 5312 n, closed n with
  | .ok m, some s =>
    let code := some (BitVec.ofInt 32 c.value)
    0 < s.zbits.size && word m (Model.base + 5) 0 == code && word m n.hb 5096 == code &&
      word m n.hb 5024 == some 0 && file m == some (f s.zbits n.h.file) &&
      stateIs m (target m n.hb 5064) s.prepareNewBlock &&
      (List.range (m.size - n.m.size)).all fun k => !m[n.m.size + k]!.live
  | _, _ => false

-- `BZ_OK`: all the bytes of the block are in the file.
#guard (start {} "AB".toUTF8).any (closes .ok fun z F => { F with written := z })
-- `BZ_IO_ERROR`: `fwrite` takes 3 bytes and fails (`bzlib.c:998-999`).
#guard (start { script := [.fail 3] } "AB".toUTF8).any (closes .ioError fun z F =>
  { F with written := z.extract 0 3, script := [], error := true })

/-- There is no stack object before the call, so `env 5312` has exactly the room that
`BZ2_bzWrite_stack` asks. -/
def noStack (n : Now) : Bool := Mem.stackUse (small n).m == 0 && (env 5312).stack == 5312

/-- The run stops for want of stack. -/
def overflows (stack : Nat) (n : Now) : Bool :=
  match writeAB stack n with
  | .error .stack => true
  | _ => false

#guard (start {} "AB".toUTF8).any noStack
#guard (start {} "AB".toUTF8).any (overflows 5296)
#guard !(start {} "AB".toUTF8).any (overflows 5312)

end Bzip2.Bridge.Fn.BZ2_bzWrite.Example
